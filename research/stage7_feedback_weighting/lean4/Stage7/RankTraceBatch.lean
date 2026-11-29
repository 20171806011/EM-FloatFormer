import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-!
# Stage 7: Rank-Trace-Batch Theory (`Stage7.RankTraceBatch`)

Milestone M1 — Core Definitions & Spectral Helpers:
- Scalar response `f (s : ℝ) : ℝ := s / (1 + s)` and monotonicity/boundedness properties.
- Symmetrization `symPart`, sorted eigenvalues `eigs` (non-increasing via `eigenvalues₀`),
  and column-sorted orthogonal eigenbasis `sortedU`.
- Feasibility and realizability predicates `feasibleGram`, `realizableGram` and accessors.
- Rank-truncated water-filling definitions `prefixSqrtSum`, `candidateSqrtNu`, `sqrtNu`,
  `waterAlloc`, `waterValue` and boundary/nonnegativity lemmas.
- Matrix gain `matGain`, invertibility of `1 + G`, and rank subadditivity `rank_add_le`,
  `rank_sum_le`.
-/

namespace Stage7.RankTraceBatch

open Matrix
open scoped ComplexOrder

/-! ## Section 1: Scalar Response `f` -/

/-- Scalar Bayesian risk-reduction response `f(s) = s / (1 + s)`. -/
noncomputable def f (s : ℝ) : ℝ := s / (1 + s)

@[simp]
theorem f_zero : f 0 = 0 := by
  simp [f]

theorem f_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f s :=
  div_nonneg hs (by linarith)

theorem f_pos {s : ℝ} (hs : 0 < s) : 0 < f s :=
  div_pos hs (by linarith)

theorem f_lt_one {s : ℝ} (hs : 0 ≤ s) : f s < 1 := by
  unfold f
  rw [div_lt_one (by linarith)]
  linarith

theorem f_le_one {s : ℝ} (hs : 0 ≤ s) : f s ≤ 1 :=
  (f_lt_one hs).le

theorem f_one_sub {s : ℝ} (hs : -1 < s) : 1 - f s = 1 / (1 + s) := by
  unfold f
  have h : 1 + s ≠ 0 := by linarith
  field_simp
  ring

theorem f_mono_nonneg {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : f s ≤ f t := by
  unfold f
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem f_strictMonoOn : StrictMonoOn f (Set.Ici 0) := by
  intro s hs t ht hst
  unfold f
  have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
  have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem f_strictMono_nonneg {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : f s < f t :=
  f_strictMonoOn hs (hs.trans hst.le) hst

/-! ## Section 2: Symmetric Part, Sorted Eigenvalues, and Spectral Helpers -/

/-- Symmetrized part `(1/2) • (H + Hᵀ)` of a real square matrix. -/
noncomputable def symPart {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (H + Hᵀ)

theorem isHermitian_symPart {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (symPart H).IsHermitian := by
  unfold symPart
  exact (Matrix.isHermitian_add_transpose_self H).smul (IsSelfAdjoint.all (1 / 2 : ℝ))

theorem symPart_eq_self_of_isHermitian {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsHermitian) : symPart H = H := by
  unfold symPart
  rw [hH.isSymm.eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem symPart_trace {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (symPart H).trace = H.trace := by
  unfold symPart
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]
  ring

/-- Canonical permutation aligning `Matrix.IsHermitian.eigenvalues` with `Fin.cast`-indexed
`eigenvalues₀`. -/
noncomputable def eigPerm (m : ℕ) : Equiv.Perm (Fin m) :=
  (finCongr (Fintype.card_fin m)).symm.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))

/-- Non-increasing eigenvalues of `symPart H` (which equals `H` when `H` is Hermitian). -/
noncomputable def eigs {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) : Fin m → ℝ :=
  fun i => (isHermitian_symPart H).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)

theorem eigs_antitone {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) : Antitone (eigs H) := by
  intro i j hij
  exact (isHermitian_symPart H).eigenvalues₀_antitone hij

theorem eigs_eq_eigenvalues₀ {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    eigs H i = (isHermitian_symPart H).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) :=
  rfl

private theorem eigenvalues₀_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst hAB
  rfl

theorem eigs_eq_eigenvalues₀_of_isHermitian {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsHermitian) (i : Fin m) :
    eigs H i = hH.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i) := by
  unfold eigs
  rw [eigenvalues₀_congr (isHermitian_symPart H) hH (symPart_eq_self_of_isHermitian hH)]

theorem eigs_eq_hH_eigenvalues {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsHermitian) (i : Fin m) :
    eigs H i = hH.eigenvalues (eigPerm m i) := by
  rw [eigs_eq_eigenvalues₀_of_isHermitian hH i]
  unfold Matrix.IsHermitian.eigenvalues eigPerm
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem eigs_nonneg {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosSemidef) (i : Fin m) :
    0 ≤ eigs H i := by
  rw [eigs_eq_hH_eigenvalues hH.isHermitian i]
  exact hH.eigenvalues_nonneg _

/-- Orthogonal eigenbasis matrix whose columns correspond to the non-increasing order `eigs H`. -/
noncomputable def sortedU {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun r c => (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) r (eigPerm m c)

theorem sortedU_transpose_mul_self {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) :
    (sortedU H hH)ᵀ * sortedU H hH = 1 := by
  have hunit :
      (star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) *
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  ext i j
  have h_entry := congr_fun (congr_fun hunit (eigPerm m i)) (eigPerm m j)
  simpa [sortedU, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, (eigPerm m).injective.eq_iff] using h_entry

theorem sortedU_mul_transpose_self {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) :
    sortedU H hH * (sortedU H hH)ᵀ = 1 := by
  have hunit :
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
        (star (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) = 1 :=
    Unitary.coe_mul_star_self hH.eigenvectorUnitary
  ext i j
  have h_entry := congr_fun (congr_fun hunit i) j
  rw [Matrix.mul_apply] at h_entry ⊢
  simp only [sortedU, Matrix.transpose_apply]
  have hsum :
      ∑ k : Fin m,
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i (eigPerm m k) *
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) j (eigPerm m k) =
      ∑ k : Fin m,
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i k *
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) j k :=
    Equiv.sum_comp (eigPerm m) (fun k =>
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i k *
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) j k)
  rw [hsum]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h_entry

theorem sortedU_spectral {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) :
    H = sortedU H hH * Matrix.diagonal (eigs H) * (sortedU H hH)ᵀ := by
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  ext i j
  have h_entry := congr_fun (congr_fun hspec i) j
  rw [h_entry]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, sortedU,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  have hinner :
      ∀ c : Fin m,
        (∑ x : Fin m,
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i x *
            if x = c then hH.eigenvalues x else 0) =
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i c * hH.eigenvalues c := by
    intro c
    simp [Finset.sum_ite_eq']
  have hinner2 :
      ∀ c : Fin m,
        (∑ x : Fin m,
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i (eigPerm m x) *
            if x = c then eigs H x else 0) =
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i (eigPerm m c) *
            eigs H c := by
    intro c
    simp [Finset.sum_ite_eq']
  simp_rw [hinner, hinner2]
  have hsum :
      ∑ x : Fin m,
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i (eigPerm m x) * eigs H x *
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) j (eigPerm m x) =
      ∑ x : Fin m,
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i x * hH.eigenvalues x *
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) j x := by
    have hrew :
        (fun x : Fin m =>
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i (eigPerm m x) * eigs H x *
            (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) j (eigPerm m x)) =
        (fun x : Fin m =>
          (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i (eigPerm m x) *
            hH.eigenvalues (eigPerm m x) *
            (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) j (eigPerm m x)) := by
      funext x
      rw [eigs_eq_hH_eigenvalues hH x]
    rw [hrew]
    exact Equiv.sum_comp (eigPerm m) (fun x =>
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) i x * hH.eigenvalues x *
        (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) j x)
  exact hsum.symm

theorem trace_eq_sum_eigs {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    H.trace = ∑ i : Fin m, eigs H i := by
  rw [← symPart_trace H, (isHermitian_symPart H).trace_eq_sum_eigenvalues]
  have hrew :
      (fun i : Fin m => eigs H i) =
        (fun i : Fin m => (isHermitian_symPart H).eigenvalues (eigPerm m i)) := by
    funext i
    rw [eigs_eq_eigenvalues₀ H i]
    unfold Matrix.IsHermitian.eigenvalues eigPerm
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [hrew]
  exact (Equiv.sum_comp (eigPerm m) (isHermitian_symPart H).eigenvalues).symm

theorem rank_eq_card_eigs_ne_zero {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsHermitian) :
    H.rank = Fintype.card {i : Fin m // eigs H i ≠ 0} := by
  rw [hH.rank_eq_card_non_zero_eigs]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨i, hi⟩ => ⟨(eigPerm m).symm i, by
        rwa [eigs_eq_hH_eigenvalues hH, Equiv.apply_symm_apply]⟩
      invFun := fun ⟨i, hi⟩ => ⟨eigPerm m i, by
        rwa [← eigs_eq_hH_eigenvalues hH]⟩
      left_inv := fun ⟨i, _⟩ => by simp
      right_inv := fun ⟨i, _⟩ => by simp }

/-! ## Section 3: Feasibility and Realizability Predicates -/

/-- Spectral/rank-constrained Gram feasibility predicate (R2.1). -/
def feasibleGram (m K : ℕ) (σ : ℝ) (G : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  G.PosSemidef ∧ G.trace ≤ (K : ℝ) / σ ^ 2 ∧ G.rank ≤ min K m

/-- Realizability via a `m × K` column-norm-bounded action matrix `A` (R2.1). -/
def realizableGram (m K : ℕ) (σ : ℝ) (G : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ A : Matrix (Fin m) (Fin K) ℝ,
    (∀ t : Fin K, ∑ i : Fin m, (A i t) ^ 2 ≤ 1) ∧ G = (1 / σ ^ 2) • (A * Aᵀ)

theorem feasibleGram_posSemidef {m K : ℕ} {σ : ℝ} {G : Matrix (Fin m) (Fin m) ℝ}
    (h : feasibleGram m K σ G) : G.PosSemidef :=
  h.1

theorem feasibleGram_trace_le {m K : ℕ} {σ : ℝ} {G : Matrix (Fin m) (Fin m) ℝ}
    (h : feasibleGram m K σ G) : G.trace ≤ (K : ℝ) / σ ^ 2 :=
  h.2.1

theorem feasibleGram_rank_le {m K : ℕ} {σ : ℝ} {G : Matrix (Fin m) (Fin m) ℝ}
    (h : feasibleGram m K σ G) : G.rank ≤ min K m :=
  h.2.2

theorem feasibleGram_isHermitian {m K : ℕ} {σ : ℝ} {G : Matrix (Fin m) (Fin m) ℝ}
    (h : feasibleGram m K σ G) : G.IsHermitian :=
  h.1.isHermitian

theorem feasibleGram_isSymm {m K : ℕ} {σ : ℝ} {G : Matrix (Fin m) (Fin m) ℝ}
    (h : feasibleGram m K σ G) : G.IsSymm :=
  h.1.isHermitian.isSymm

/-! ## Section 4: Rank-Truncated Water-Filling Definitions & Boundary Lemmas -/

/-- Prefix sum `∑_{i < k} √(d_i)` over `i : Fin m`. -/
noncomputable def prefixSqrtSum {m : ℕ} (d : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin m, if (i : ℕ) < k then Real.sqrt (d i) else 0

/-- Candidate water-level threshold `√ν_k = (∑_{i < k} √d_i) / (λ + k)`. -/
noncomputable def candidateSqrtNu {m : ℕ} (lam : ℝ) (d : Fin m → ℝ) (k : ℕ) : ℝ :=
  prefixSqrtSum d k / (lam + (k : ℝ))

/-- Optimal water-level square root `√ν = max_{1 ≤ k ≤ q} (candidateSqrtNu lam d k ⊔ 0)`. -/
noncomputable def sqrtNu {m : ℕ} (q : ℕ) (lam : ℝ) (d : Fin m → ℝ) : ℝ :=
  (Finset.Icc 1 q).fold max (0 : ℝ) (candidateSqrtNu lam d)

/-- Rank-truncated optimal water-filling precision vector `s_i` (R2.2). -/
noncomputable def waterAlloc {m : ℕ} (q : ℕ) (lam : ℝ) (d : Fin m → ℝ) (i : Fin m) : ℝ :=
  if (i : ℕ) < q then max (Real.sqrt (d i) / sqrtNu q lam d - 1) 0 else 0

/-- Rank-truncated water-filling objective value `∑_i d_i * f(s_i)` (R2.2). -/
noncomputable def waterValue {m : ℕ} (q : ℕ) (lam : ℝ) (d : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, d i * f (waterAlloc q lam d i)

@[simp]
theorem prefixSqrtSum_zero {m : ℕ} (d : Fin m → ℝ) : prefixSqrtSum d 0 = 0 := by
  simp [prefixSqrtSum]

theorem prefixSqrtSum_nonneg {m : ℕ} (d : Fin m → ℝ) (k : ℕ) : 0 ≤ prefixSqrtSum d k := by
  unfold prefixSqrtSum
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

theorem prefixSqrtSum_one {m : ℕ} (hm : 1 ≤ m) (d : Fin m → ℝ) :
    prefixSqrtSum d 1 = Real.sqrt (d ⟨0, hm⟩) := by
  unfold prefixSqrtSum
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hi
    have hne : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
    have hnot : ¬((i : ℕ) < 1) := by omega
    simp [hnot]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

@[simp]
theorem candidateSqrtNu_zero {m : ℕ} (lam : ℝ) (d : Fin m → ℝ) :
    candidateSqrtNu lam d 0 = 0 := by
  simp [candidateSqrtNu]

theorem candidateSqrtNu_nonneg {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (d : Fin m → ℝ) (k : ℕ) :
    0 ≤ candidateSqrtNu lam d k :=
  div_nonneg (prefixSqrtSum_nonneg d k) (by positivity)

theorem sqrtNu_nonneg {m : ℕ} (q : ℕ) (lam : ℝ) (d : Fin m → ℝ) :
    0 ≤ sqrtNu q lam d :=
  (Finset.le_fold_max (0 : ℝ)).2 (Or.inl le_rfl)

theorem le_sqrtNu {m q k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ q) (lam : ℝ) (d : Fin m → ℝ) :
    candidateSqrtNu lam d k ≤ sqrtNu q lam d :=
  (Finset.le_fold_max _).2 (Or.inr ⟨k, Finset.mem_Icc.2 ⟨hk1, hkq⟩, le_rfl⟩)

theorem sqrtNu_le_iff {m q : ℕ} {lam c : ℝ} (hc : 0 ≤ c) (d : Fin m → ℝ) :
    sqrtNu q lam d ≤ c ↔ ∀ k, 1 ≤ k → k ≤ q → candidateSqrtNu lam d k ≤ c := by
  unfold sqrtNu
  rw [Finset.fold_max_le]
  simp [hc, Finset.mem_Icc]

@[simp]
theorem sqrtNu_eq_zero_of_q_zero {m : ℕ} (lam : ℝ) (d : Fin m → ℝ) :
    sqrtNu 0 lam d = 0 := by
  simp [sqrtNu]

private theorem exists_eq_fold_max_of_pos {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) (hpos : 0 < s.fold max 0 g) :
    ∃ k ∈ s, g k = s.fold max 0 g := by
  induction s using Finset.induction_on with
  | empty => simp at hpos
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha] at hpos ⊢
    rcases le_total (g a) (s.fold max 0 g) with hle | hle
    · rw [max_eq_right hle] at hpos ⊢
      obtain ⟨k, hk, hgk⟩ := ih hpos
      exact ⟨k, Finset.mem_insert_of_mem hk, hgk⟩
    · rw [max_eq_left hle]
      exact ⟨a, Finset.mem_insert_self a s, rfl⟩

theorem exists_eq_sqrtNu_of_pos {m q : ℕ} {lam : ℝ} {d : Fin m → ℝ}
    (hpos : 0 < sqrtNu q lam d) :
    ∃ k, 1 ≤ k ∧ k ≤ q ∧ candidateSqrtNu lam d k = sqrtNu q lam d := by
  obtain ⟨k, hk, hEq⟩ := exists_eq_fold_max_of_pos (Finset.Icc 1 q) (candidateSqrtNu lam d) hpos
  rw [Finset.mem_Icc] at hk
  exact ⟨k, hk.1, hk.2, hEq⟩

theorem waterAlloc_nonneg {m : ℕ} (q : ℕ) (lam : ℝ) (d : Fin m → ℝ) (i : Fin m) :
    0 ≤ waterAlloc q lam d i := by
  unfold waterAlloc
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem waterAlloc_eq_zero_of_ge {m q : ℕ} {lam : ℝ} {d : Fin m → ℝ} {i : Fin m}
    (hi : q ≤ (i : ℕ)) :
    waterAlloc q lam d i = 0 := by
  unfold waterAlloc
  simp [Nat.not_lt.2 hi]

theorem waterValue_zero_lam {m : ℕ} (q : ℕ) {d : Fin m → ℝ} (hd : Antitone d) :
    waterValue q 0 d = 0 := by
  unfold waterValue
  by_cases hm : m = 0
  · subst hm
    simp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    by_cases hq : q = 0
    · subst hq
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [waterAlloc_eq_zero_of_ge (Nat.zero_le _), f_zero, mul_zero]
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
      by_cases hd0 : d ⟨0, hm1⟩ ≤ 0
      · have hle0 : ∀ i : Fin m, d i ≤ 0 := fun i =>
          le_trans (hd (Fin.mk_le_mk.mpr (Nat.zero_le _))) hd0
        have hsqrt0 : ∀ i : Fin m, Real.sqrt (d i) = 0 := fun i =>
          Real.sqrt_eq_zero_of_nonpos (hle0 i)
        have hnu0 : sqrtNu q 0 d = 0 := by
          apply le_antisymm _ (sqrtNu_nonneg q 0 d)
          rw [sqrtNu_le_iff le_rfl]
          intro k _ _
          have hp0 : prefixSqrtSum d k = 0 := by
            unfold prefixSqrtSum
            exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hsqrt0 i]
          simp [candidateSqrtNu, hp0]
        refine Finset.sum_eq_zero fun i _ => ?_
        have ha0 : waterAlloc q 0 d i = 0 := by
          unfold waterAlloc
          split_ifs
          · simp [hsqrt0 i, hnu0]
          · rfl
        rw [ha0, f_zero, mul_zero]
      · have hd0_pos : 0 < d ⟨0, hm1⟩ := lt_of_not_ge hd0
        have hcand1 : candidateSqrtNu 0 d 1 = Real.sqrt (d ⟨0, hm1⟩) := by
          unfold candidateSqrtNu
          rw [prefixSqrtSum_one hm1 d]
          norm_num
        have hnu_ge : Real.sqrt (d ⟨0, hm1⟩) ≤ sqrtNu q 0 d := by
          rw [← hcand1]
          exact le_sqrtNu le_rfl hq1 0 d
        have hnu_pos : 0 < sqrtNu q 0 d := lt_of_lt_of_le (Real.sqrt_pos.mpr hd0_pos) hnu_ge
        refine Finset.sum_eq_zero fun i _ => ?_
        have hle_top : Real.sqrt (d i) ≤ sqrtNu q 0 d := by
          have hdi_le : d i ≤ d ⟨0, hm1⟩ := hd (Fin.mk_le_mk.mpr (Nat.zero_le _))
          exact le_trans (Real.sqrt_le_sqrt hdi_le) hnu_ge
        have hdiv_le : Real.sqrt (d i) / sqrtNu q 0 d ≤ 1 := (div_le_one hnu_pos).2 hle_top
        have ha0 : waterAlloc q 0 d i = 0 := by
          unfold waterAlloc
          split_ifs
          · exact max_eq_right (by linarith)
          · rfl
        rw [ha0, f_zero, mul_zero]

theorem waterValue_zero_eig0 {m : ℕ} (hm : 1 ≤ m) (q : ℕ) (lam : ℝ) {d : Fin m → ℝ}
    (hd : Antitone d) (hd0 : d ⟨0, hm⟩ = 0) :
    waterValue q lam d = 0 := by
  have hle0 : ∀ i : Fin m, d i ≤ 0 := fun i => by
    have h := hd (show (⟨0, hm⟩ : Fin m) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le (i : ℕ)))
    linarith
  have hsqrt0 : ∀ i : Fin m, Real.sqrt (d i) = 0 := fun i =>
    Real.sqrt_eq_zero_of_nonpos (hle0 i)
  have hnu0 : sqrtNu q lam d = 0 := by
    apply le_antisymm _ (sqrtNu_nonneg q lam d)
    rw [sqrtNu_le_iff le_rfl]
    intro k _ _
    have hp0 : prefixSqrtSum d k = 0 := by
      unfold prefixSqrtSum
      exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hsqrt0 i]
    simp [candidateSqrtNu, hp0]
  unfold waterValue
  refine Finset.sum_eq_zero fun i _ => ?_
  have ha0 : waterAlloc q lam d i = 0 := by
    unfold waterAlloc
    split_ifs
    · simp [hsqrt0 i, hnu0]
    · rfl
  rw [ha0, f_zero, mul_zero]

/-! ## Section 5: Matrix Gain and Invertibility of `1 + G` -/

theorem one_add_posDef {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosSemidef) :
    (1 + G).PosDef :=
  Matrix.PosDef.one.add_posSemidef hG

theorem one_add_isUnit {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosSemidef) :
    IsUnit (1 + G) :=
  (one_add_posDef hG).isUnit

/-- Matrix Bayesian gain `tr(H (I - (I + G)⁻¹))` (R2.3). -/
noncomputable def matGain {m : ℕ} (H G : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (H * (1 - (1 + G)⁻¹)).trace

/-! ## Section 6: Rank Subadditivity Helpers -/

theorem rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have hrange :
      LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact Submodule.mem_sup.mpr ⟨A.mulVecLin x, ⟨x, rfl⟩, B.mulVecLin x, ⟨x, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono hrange).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sum_le {ι : Type*} {m n : ℕ} (s : Finset ι) (M : ι → Matrix (Fin m) (Fin n) ℝ) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le (M a) (∑ i ∈ s, M i)).trans (Nat.add_le_add_left ih _)

/-! ## Section 7: Constructive Equal-Diagonalization (`eqDiag`) -/

/-- Deterministic, proof-free first index selector over `Fin (k + 1)`. -/
def firstIdx {k : ℕ} (p : Fin (k + 1) → Bool) : Fin (k + 1) :=
  match k with
  | 0 => 0
  | _ + 1 => if p 0 then 0 else (firstIdx (fun i => p i.succ)).succ

theorem firstIdx_spec {k : ℕ} {p : Fin (k + 1) → Bool} (h : ∃ i, p i = true) :
    p (firstIdx p) = true := by
  induction k with
  | zero =>
    obtain ⟨i, hi⟩ := h
    simpa [firstIdx, Fin.eq_zero i] using hi
  | succ k ih =>
    unfold firstIdx
    by_cases h0 : p 0 = true
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      apply ih (p := fun i => p i.succ)
      obtain ⟨i, hi⟩ := h
      cases i using Fin.cases with
      | zero => exact False.elim (h0 hi)
      | succ i' => exact ⟨i', hi⟩

theorem exists_diag_le_mean {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    ∃ i : Fin (k + 1), M i i ≤ M.trace / ((k : ℝ) + 1) := by
  by_contra h
  push Not at h
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
  have hsum :
      ∑ i : Fin (k + 1), (M.trace / ((k : ℝ) + 1)) < ∑ i : Fin (k + 1), M i i :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ => h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hmul : ((k : ℝ) + 1) * (M.trace / ((k : ℝ) + 1)) = M.trace := by field_simp
  rw [hmul] at hsum
  exact lt_irrefl M.trace (by simp [Matrix.trace, Matrix.diag] at hsum)

theorem exists_mean_le_diag {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    ∃ j : Fin (k + 1), M.trace / ((k : ℝ) + 1) ≤ M j j := by
  by_contra h
  push Not at h
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
  have hsum :
      ∑ j : Fin (k + 1), M j j < ∑ j : Fin (k + 1), (M.trace / ((k : ℝ) + 1)) :=
    Finset.sum_lt_sum_of_nonempty hne fun j _ => h j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hmul : ((k : ℝ) + 1) * (M.trace / ((k : ℝ) + 1)) = M.trace := by field_simp
  rw [hmul] at hsum
  exact lt_irrefl M.trace (by simp [Matrix.trace, Matrix.diag] at hsum)

/-- Direct `1 ⊕ Q` block-diagonal embedding from `Fin k` to `Fin (k + 1)`. -/
def blockDiag1 {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => Q i' j') j) i

theorem blockDiag1_one {k : ℕ} :
    blockDiag1 (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockDiag1, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

theorem blockDiag1_transpose {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) :
    (blockDiag1 Q)ᵀ = blockDiag1 Qᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockDiag1, Matrix.transpose_apply]

theorem blockDiag1_mul {k : ℕ} (P Q : Matrix (Fin k) (Fin k) ℝ) :
    blockDiag1 P * blockDiag1 Q = blockDiag1 (P * Q) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockDiag1, Matrix.mul_apply, Fin.sum_univ_succ]

theorem blockDiag1_conj_zero {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    ((blockDiag1 Q)ᵀ * M * blockDiag1 Q) 0 0 = M 0 0 := by
  simp [Matrix.mul_apply, blockDiag1, Matrix.of_apply, Function.swap, Fin.sum_univ_succ]

theorem blockDiag1_conj_submatrix {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    ((blockDiag1 Q)ᵀ * M * blockDiag1 Q).submatrix Fin.succ Fin.succ =
      Qᵀ * (M.submatrix Fin.succ Fin.succ) * Q := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, blockDiag1, Matrix.of_apply, Function.swap,
    Fin.sum_univ_succ]

/-- Permutation matrix swapping coordinates `i` and `j`. -/
def swapMat {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => if r = Equiv.swap i j c then 1 else 0

theorem swapMat_transpose {n : ℕ} (i j : Fin n) :
    (swapMat i j)ᵀ = swapMat i j := by
  ext r c
  simp only [Matrix.transpose_apply, swapMat, Matrix.of_apply]
  have hiff : c = Equiv.swap i j r ↔ r = Equiv.swap i j c :=
    ⟨fun h => by rw [h, Equiv.swap_apply_self], fun h => by rw [h, Equiv.swap_apply_self]⟩
  simp [hiff]

theorem swapMat_transpose_mul_self {n : ℕ} (i j : Fin n) :
    (swapMat i j)ᵀ * swapMat i j = 1 := by
  ext r c
  rw [Matrix.mul_apply, swapMat_transpose, Matrix.one_apply]
  simp only [swapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap i j r)]
  · simp only [Equiv.swap_apply_self, ↓reduceIte, one_mul]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : Equiv.swap i j r ≠ Equiv.swap i j c := (Equiv.swap i j).injective.ne hrc
      simp [hrc, hne]
  · intro x _ hx
    have : r ≠ Equiv.swap i j x := fun h => hx (by rw [h, Equiv.swap_apply_self])
    simp [this]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

theorem swapMat_conj_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin n) :
    ((swapMat i j)ᵀ * M * swapMat i j) r c = M (Equiv.swap i j r) (Equiv.swap i j c) := by
  rw [Matrix.mul_apply, swapMat_transpose]
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap i j c)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (Equiv.swap i j r)]
    · simp
    · intro x _ hx
      have : r ≠ Equiv.swap i j x := fun h => hx (by rw [h, Equiv.swap_apply_self])
      simp [this]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · intro y _ hy
    simp [hy]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private theorem sum_pair_support {n : ℕ} {i j : Fin n} (hij : i ≠ j) (g : Fin n → ℝ)
    (hg : ∀ r : Fin n, r ≠ i → r ≠ j → g r = 0) :
    ∑ r : Fin n, g r = g i + g j := by
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ i)]
  congr 1
  rw [Finset.sum_eq_single j]
  · intro r hr hrj
    have hri : r ≠ i := (Finset.mem_erase.mp hr).1
    exact hg r hri hrj
  · intro hjmem
    exfalso
    exact hjmem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

/-- 2×2 Givens-type rotation on coordinates `(i, j)`. Returns `1` when `i = j`. -/
def rot2 {n : ℕ} (i j : Fin n) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if i = j then 1 else
  Matrix.of fun r c =>
    if c = i then (if r = i then a else if r = j then b else 0)
    else if c = j then (if r = i then -b else if r = j then a else 0)
    else (if r = c then 1 else 0)

theorem rot2_transpose_mul_self {n : ℕ} (i j : Fin n) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (rot2 i j a b)ᵀ * rot2 i j a b = 1 := by
  by_cases hij : i = j
  · simp [rot2, hij]
  · ext c₁ c₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [rot2, hij, ↓reduceIte, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hc₁i : c₁ = i
    · rw [sum_pair_support hij]
      · by_cases hc₂i : c₂ = i
        · simp only [hc₁i, hc₂i, ↓reduceIte, Ne.symm hij]
          linarith [hab]
        · by_cases hc₂j : c₂ = j
          · simp only [hc₁i, hc₂j, ↓reduceIte, hij, Ne.symm hij]
            ring
          · simp [hc₁i, hc₂i, Ne.symm hc₂i, hc₂j, Ne.symm hc₂j, Ne.symm hij]
      · intro r hri hrj
        simp [hc₁i, hri, hrj]
    · by_cases hc₁j : c₁ = j
      · rw [sum_pair_support hij]
        · by_cases hc₂i : c₂ = i
          · simp only [hc₁j, hc₂i, Ne.symm hij, ↓reduceIte]
            ring
          · by_cases hc₂j : c₂ = j
            · simp only [hc₁j, hc₂j, Ne.symm hij, ↓reduceIte]
              linarith [hab]
            · simp [hc₁j, hc₂i, Ne.symm hc₂i, hc₂j, Ne.symm hc₂j, Ne.symm hij]
        · intro r hri hrj
          simp [hc₁j, Ne.symm hij, hri, hrj]
      · rw [Finset.sum_eq_single c₁]
        · simp only [hc₁i, hc₁j, ↓reduceIte, one_mul]
          by_cases hc₂i : c₂ = i
          · simp [hc₁i, hc₂i]
          · by_cases hc₂j : c₂ = j
            · simp [hc₁j, hc₂j]
            · by_cases hcc : c₁ = c₂
              · subst hcc; simp [hc₁i, hc₁j]
              · simp [hc₂i, hc₂j, hcc]
        · intro r _ hrc₁
          simp [hc₁i, hc₁j, hrc₁]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))

theorem rot2_mul_swapMat_col0 {n : ℕ} [NeZero n] {i j : Fin n} (hij : i ≠ j)
    (a b : ℝ) (r : Fin n) :
    (rot2 i j a b * swapMat 0 i) r 0 =
      if r = i then a else if r = j then b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [rot2, hij, swapMat]
  · intro x _ hx
    simp [swapMat, hx]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- One-step orthogonal matrix transforming entry `(0, 0)` of `M` to `M.trace / (k + 1)`. -/
noncomputable def stepR {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let dbar := M.trace / ((k : ℝ) + 1)
  let i := firstIdx (fun p => decide (M p p ≤ dbar))
  let j := firstIdx (fun p => decide (dbar ≤ M p p))
  if M i i = dbar then swapMat 0 i
  else if M j j = dbar then swapMat 0 j
  else
    let Δ := (M i j) ^ 2 - (M j j - dbar) * (M i i - dbar)
    let s := (-M i j + Real.sqrt Δ) / (M j j - dbar)
    let r := Real.sqrt (1 + s ^ 2)
    rot2 i j (1 / r) (s / r) * swapMat 0 i

theorem stepR_orthogonal {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    (stepR M)ᵀ * stepR M = 1 := by
  unfold stepR
  dsimp only
  split_ifs with h1 h2
  · exact swapMat_transpose_mul_self 0 _
  · exact swapMat_transpose_mul_self 0 _
  · set dbar := M.trace / ((k : ℝ) + 1)
    set i := firstIdx (fun p => decide (M p p ≤ dbar))
    set j := firstIdx (fun p => decide (dbar ≤ M p p))
    set Δ := (M i j) ^ 2 - (M j j - dbar) * (M i i - dbar)
    set s := (-M i j + Real.sqrt Δ) / (M j j - dbar)
    set r := Real.sqrt (1 + s ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hab : (1 / r) ^ 2 + (s / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, one_pow, ← add_div, Real.sq_sqrt (by positivity),
        div_self (by positivity)]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rot2 i j (1 / r) (s / r))ᵀ,
      rot2_transpose_mul_self i j hab, Matrix.one_mul, swapMat_transpose_mul_self 0 i]

theorem stepR_diag_zero {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hM : M.IsHermitian) :
    ((stepR M)ᵀ * M * stepR M) 0 0 = M.trace / ((k : ℝ) + 1) := by
  unfold stepR
  dsimp only
  set dbar := M.trace / ((k : ℝ) + 1)
  set i := firstIdx (fun p => decide (M p p ≤ dbar))
  set j := firstIdx (fun p => decide (dbar ≤ M p p))
  have hi_le : M i i ≤ dbar := by
    have hspec : decide (M i i ≤ dbar) = true := firstIdx_spec (by
      obtain ⟨p, hp⟩ := exists_diag_le_mean M
      exact ⟨p, decide_eq_true hp⟩)
    exact of_decide_eq_true hspec
  have hj_ge : dbar ≤ M j j := by
    have hspec : decide (dbar ≤ M j j) = true := firstIdx_spec (by
      obtain ⟨p, hp⟩ := exists_mean_le_diag M
      exact ⟨p, decide_eq_true hp⟩)
    exact of_decide_eq_true hspec
  split_ifs with h1 h2
  · rw [swapMat_conj_apply, Equiv.swap_apply_left]
    exact h1
  · rw [swapMat_conj_apply, Equiv.swap_apply_left]
    exact h2
  · have hi_lt : M i i < dbar := lt_of_le_of_ne hi_le h1
    have hj_gt : dbar < M j j := lt_of_le_of_ne hj_ge (Ne.symm h2)
    have hij : i ≠ j := by
      intro heq
      rw [heq] at hi_lt
      linarith
    set Δ := (M i j) ^ 2 - (M j j - dbar) * (M i i - dbar)
    set s := (-M i j + Real.sqrt Δ) / (M j j - dbar)
    set r := Real.sqrt (1 + s ^ 2)
    set R := rot2 i j (1 / r) (s / r) * swapMat 0 i
    have hΔ_nonneg : 0 ≤ Δ := by
      have hprod : (M j j - dbar) * (M i i - dbar) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hj_gt) (sub_neg.mpr hi_lt)
      dsimp only [Δ]
      nlinarith [sq_nonneg (M i j)]
    have hcol : ∀ x : Fin (k + 1),
        R x 0 = if x = i then 1 / r else if x = j then s / r else 0 :=
      fun x => rot2_mul_swapMat_col0 hij (1 / r) (s / r) x
    have hquad :
        (Rᵀ * M * R) 0 0 =
          (1 / r) ^ 2 * M i i + 2 * (1 / r) * (s / r) * M i j + (s / r) ^ 2 * M j j := by
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, hcol]
      rw [sum_pair_support hij]
      · have hinner : ∀ y : Fin (k + 1),
            (∑ x : Fin (k + 1),
              (if x = i then 1 / r else if x = j then s / r else 0) * M x y) =
              (1 / r) * M i y + (s / r) * M j y := by
          intro y
          rw [sum_pair_support hij]
          · simp [Ne.symm hij]
          · intro x hxi hxj
            simp [hxi, hxj]
        simp_rw [hinner]
        simp only [Ne.symm hij, ↓reduceIte]
        have hsym : M j i = M i j := (hM.isSymm.apply j i).symm
        rw [hsym]
        ring
      · intro y hyi hyj
        simp [hyi, hyj]
    rw [hquad]
    have hr_ne : r ≠ 0 := by
      dsimp only [r]
      positivity
    have hr_sq : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hden_ne : M j j - dbar ≠ 0 := sub_ne_zero.mpr (ne_of_gt hj_gt)
    have hs_eq : (M j j - dbar) * s + M i j = Real.sqrt Δ := by
      dsimp only [s]
      field_simp
      ring
    have hquad_eq : (M j j - dbar) * s ^ 2 + 2 * M i j * s + (M i i - dbar) = 0 := by
      have hsq : ((M j j - dbar) * s + M i j) ^ 2 = Δ := by
        rw [hs_eq, Real.sq_sqrt hΔ_nonneg]
      have hmul_eq : (M j j - dbar) * ((M j j - dbar) * s ^ 2 + 2 * M i j * s + (M i i - dbar)) = 0 := by
        dsimp only [Δ] at hsq
        linarith
      exact (mul_eq_zero.mp hmul_eq).resolve_left hden_ne
    have h1s_ne : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp
    rw [hr_sq]
    nlinarith

/-- Constructive recursive orthogonal matrix equalizing all diagonal entries of `M`. -/
noncomputable def eqDiag : ∀ {k : ℕ}, Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ
  | 0, _ => 1
  | _ + 1, M =>
    let R := stepR M
    let M₁ := Rᵀ * M * R
    R * blockDiag1 (eqDiag (M₁.submatrix Fin.succ Fin.succ))

theorem eqDiag_orthogonal :
    ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ), (eqDiag M)ᵀ * eqDiag M = 1
  | 0, _ => by simp [eqDiag]
  | k + 1, M => by
    unfold eqDiag
    dsimp only
    set R := stepR M
    set M₁ := Rᵀ * M * R
    set Q' := eqDiag (M₁.submatrix Fin.succ Fin.succ)
    have hQ' : Q'ᵀ * Q' = 1 := eqDiag_orthogonal (M₁.submatrix Fin.succ Fin.succ)
    have hR : Rᵀ * R = 1 := stepR_orthogonal M
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R (blockDiag1 Q'),
      hR, Matrix.one_mul, blockDiag1_transpose, blockDiag1_mul, hQ', blockDiag1_one]

theorem eqDiag_mul_transpose {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    eqDiag M * (eqDiag M)ᵀ = 1 :=
  _root_.mul_eq_one_comm.mpr (eqDiag_orthogonal M)

theorem eqDiag_diag :
    ∀ {k : ℕ} (_hk : 1 ≤ k) (M : Matrix (Fin k) (Fin k) ℝ),
      M.IsHermitian → ∀ t : Fin k, ((eqDiag M)ᵀ * M * eqDiag M) t t = M.trace / (k : ℝ)
  | 0, hk, _, _, _ => absurd hk (by omega)
  | k + 1, _, M, hM, t => by
    unfold eqDiag
    dsimp only
    set R := stepR M
    set M₁ := Rᵀ * M * R
    set M' := M₁.submatrix Fin.succ Fin.succ
    set Q' := eqDiag M'
    have hconj :
        (R * blockDiag1 Q')ᵀ * M * (R * blockDiag1 Q') =
          (blockDiag1 Q')ᵀ * M₁ * blockDiag1 Q' := by
      simp only [M₁, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hconj]
    have hM₁_herm : M₁.IsHermitian := by
      have h := Matrix.isHermitian_conjTranspose_mul_mul R hM
      simpa [M₁, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hM' : M'.IsHermitian := hM₁_herm.submatrix Fin.succ
    have hM₁_00 : M₁ 0 0 = M.trace / ((k : ℝ) + 1) := stepR_diag_zero M hM
    cases t using Fin.cases with
    | zero =>
      rw [blockDiag1_conj_zero Q' M₁, hM₁_00]
      simp
    | succ s =>
      have hk1 : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le s.1) s.isLt)
      have hsub :
          ((blockDiag1 Q')ᵀ * M₁ * blockDiag1 Q') s.succ s.succ =
            (Q'ᵀ * M' * Q') s s := by
        simpa [M'] using congr_fun (congr_fun (blockDiag1_conj_submatrix Q' M₁) s) s
      rw [hsub, eqDiag_diag hk1 M' hM' s]
      have hRRt : R * Rᵀ = 1 := _root_.mul_eq_one_comm.mp (stepR_orthogonal M)
      have htrace1 : M₁.trace = M.trace := by
        dsimp only [M₁]
        rw [Matrix.trace_mul_cycle, hRRt, Matrix.one_mul]
      have htrace2 : M₁ 0 0 + M'.trace = M₁.trace := Matrix.trace_submatrix_succ M₁
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hM'trace : M'.trace = (k : ℝ) * (M.trace / ((k : ℝ) + 1)) := by
        have hsub' : M'.trace = M.trace - M.trace / ((k : ℝ) + 1) := by
          linarith [htrace1, htrace2, hM₁_00]
        rw [hsub']
        field_simp
        ring
      rw [hM'trace]
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp

/-! ## Section 8: Spectral Padding Helpers & Theorem 1 (`gram_realizable`) -/

theorem eigs_eq_zero_of_rank_le {m r : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) (hr : G.rank ≤ r) {i : Fin m} (hi : r ≤ (i : ℕ)) :
    eigs G i = 0 := by
  by_contra hne
  have hpos : 0 < eigs G i := lt_of_le_of_ne (eigs_nonneg hG i) (Ne.symm hne)
  let fn : Fin ((i : ℕ) + 1) → {j : Fin m // eigs G j ≠ 0} := fun k =>
    ⟨⟨k.1, lt_of_lt_of_le k.isLt i.isLt⟩, by
      have hle : (⟨k.1, lt_of_lt_of_le k.isLt i.isLt⟩ : Fin m) ≤ i :=
        Fin.mk_le_mk.mpr (Nat.le_of_lt_succ k.isLt)
      exact ne_of_gt (lt_of_lt_of_le hpos (eigs_antitone G hle))⟩
  have hinj : Function.Injective fn := by
    intro a b hab
    exact Fin.ext (congrArg (fun x => (x.1 : ℕ)) hab)
  have hcard : (i : ℕ) + 1 ≤ Fintype.card {j : Fin m // eigs G j ≠ 0} := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective fn hinj
  rw [← rank_eq_card_eigs_ne_zero hG.isHermitian] at hcard
  omega

private theorem sum_fin_lt_min_eq {K m : ℕ} (g : ℕ → ℝ) :
    (∑ t : Fin K, if (t : ℕ) < min K m then g t.1 else 0) =
      (∑ x : Fin m, if (x : ℕ) < min K m then g x.1 else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun t ht => ⟨t.1, lt_of_lt_of_le (Finset.mem_filter.mp ht).2 (min_le_right K m)⟩)
    ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
  · intro a _ b _ hab
    exact Fin.ext (congrArg (@Fin.val m) hab)
  · intro x hx
    exact ⟨⟨x.1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 (min_le_left K m)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  · intro t _
    rfl

/-- Unrotated padded square-root factor `A₀ : Fin m → Fin K → ℝ` for spectral padding. -/
noncomputable def specPadA0 {m K : ℕ} (σ : ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) : Matrix (Fin m) (Fin K) ℝ :=
  fun i t =>
    if ht : (t : ℕ) < min K m then
      Real.sqrt (σ ^ 2 * s ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩) *
        U i ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩
    else 0

/-- Gram matrix `M₀ = A₀ᵀ * A₀` of the unrotated padded factor. -/
noncomputable def specPadM0 {m K : ℕ} (σ : ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (specPadA0 σ U s)ᵀ * specPadA0 σ U s

/-- Equal-norm padded factor `A = A₀ * eqDiag (A₀ᵀ * A₀)` (reusable across M2, M3, M4). -/
noncomputable def specPadA {m K : ℕ} (σ : ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) : Matrix (Fin m) (Fin K) ℝ :=
  specPadA0 σ U s * eqDiag (specPadM0 σ U s)

theorem specPadA0_mul_transpose {m K : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (U : Matrix (Fin m) (Fin m) ℝ) {s : Fin m → ℝ}
    (hs_nonneg : ∀ i, 0 ≤ s i)
    (hs_trunc : ∀ i : Fin m, min K m ≤ (i : ℕ) → s i = 0) :
    (1 / σ ^ 2) • (specPadA0 (K := K) σ U s * (specPadA0 (K := K) σ U s)ᵀ) =
      U * Matrix.diagonal s * Uᵀ := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply]
  have hinner : ∀ c : Fin m,
      (∑ x : Fin m, U i x * if x = c then s x else 0) = U i c * s c := by
    intro c
    simp [Finset.sum_ite_eq']
  simp_rw [hinner]
  rw [Finset.mul_sum]
  have hσ2 : σ ^ 2 ≠ 0 := by positivity
  have hterm : ∀ t : Fin K,
      (1 / σ ^ 2) * (specPadA0 (K := K) σ U s i t * specPadA0 (K := K) σ U s j t) =
        if ht : (t : ℕ) < min K m then
          s ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩ *
            (U i ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩ *
              U j ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩)
        else 0 := by
    intro t
    by_cases ht : (t : ℕ) < min K m
    · simp only [specPadA0, ht, ↓reduceDIte]
      set idx : Fin m := ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩
      have hsq : Real.sqrt (σ ^ 2 * s idx) * Real.sqrt (σ ^ 2 * s idx) = σ ^ 2 * s idx :=
        Real.mul_self_sqrt (mul_nonneg (sq_nonneg σ) (hs_nonneg idx))
      calc
        (1 / σ ^ 2) * (Real.sqrt (σ ^ 2 * s idx) * U i idx * (Real.sqrt (σ ^ 2 * s idx) * U j idx))
          = (1 / σ ^ 2) * (Real.sqrt (σ ^ 2 * s idx) * Real.sqrt (σ ^ 2 * s idx)) *
              (U i idx * U j idx) := by ring
        _ = (1 / σ ^ 2) * (σ ^ 2 * s idx) * (U i idx * U j idx) := by rw [hsq]
        _ = s idx * (U i idx * U j idx) := by field_simp
    · simp only [specPadA0, ht, ↓reduceDIte, mul_zero]
  simp_rw [hterm]
  have hrhs :
      (∑ x : Fin m, U i x * s x * U j x) =
        ∑ x : Fin m, if (x : ℕ) < min K m then s x * (U i x * U j x) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (x : ℕ) < min K m
    · simp only [hx, ↓reduceIte]; ring
    · have hge : min K m ≤ (x : ℕ) := Nat.not_lt.mp hx
      simp [hx, hs_trunc x hge]
  rw [hrhs]
  let g : ℕ → ℝ := fun n =>
    if hn : n < m then s ⟨n, hn⟩ * (U i ⟨n, hn⟩ * U j ⟨n, hn⟩) else 0
  have h1 :
      (∑ t : Fin K, if ht : (t : ℕ) < min K m then
        s ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩ *
          (U i ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩ *
            U j ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩)
      else 0) =
        ∑ t : Fin K, if (t : ℕ) < min K m then g t.1 else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : (t : ℕ) < min K m
    · simp [ht, g, lt_of_lt_of_le ht (min_le_right K m)]
    · simp [ht]
  have h2 :
      (∑ x : Fin m, if (x : ℕ) < min K m then s x * (U i x * U j x) else 0) =
        ∑ x : Fin m, if (x : ℕ) < min K m then g x.1 else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (x : ℕ) < min K m
    · simp [hx, g, x.isLt]
    · simp [hx]
  rw [h1, h2]
  exact sum_fin_lt_min_eq g

theorem specPadM0_eq_diagonal {m K : ℕ} (σ : ℝ) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) {s : Fin m → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i) :
    specPadM0 σ U s =
      Matrix.diagonal (fun t : Fin K =>
        if ht : (t : ℕ) < min K m then
          σ ^ 2 * s ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩
        else 0) := by
  ext t₁ t₂
  simp only [specPadM0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases ht₁ : (t₁ : ℕ) < min K m
  · by_cases ht₂ : (t₂ : ℕ) < min K m
    · set r₁ : Fin m := ⟨t₁.1, lt_of_lt_of_le ht₁ (min_le_right K m)⟩
      set r₂ : Fin m := ⟨t₂.1, lt_of_lt_of_le ht₂ (min_le_right K m)⟩
      have hfactor :
          (∑ i : Fin m, specPadA0 σ U s i t₁ * specPadA0 σ U s i t₂) =
            (Real.sqrt (σ ^ 2 * s r₁) * Real.sqrt (σ ^ 2 * s r₂)) *
              (∑ i : Fin m, U i r₁ * U i r₂) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [specPadA0, ht₁, ht₂, ↓reduceDIte]
        ring
      have hdot : (∑ i : Fin m, U i r₁ * U i r₂) = if r₁ = r₂ then 1 else 0 := by
        have h_entry := congr_fun (congr_fun hU r₁) r₂
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h_entry
      rw [hfactor, hdot]
      by_cases h12 : t₁ = t₂
      · subst h12
        have hr12 : r₁ = r₂ := rfl
        simp only [hr12, ↓reduceIte, mul_one, ht₁, ↓reduceDIte]
        exact Real.mul_self_sqrt (mul_nonneg (sq_nonneg σ) (hs_nonneg r₁))
      · have hr12 : r₁ ≠ r₂ := fun h => h12 (Fin.ext (congrArg (@Fin.val m) h))
        simp [h12, hr12]
    · have h0 : ∑ i : Fin m, specPadA0 σ U s i t₁ * specPadA0 σ U s i t₂ = 0 :=
        Finset.sum_eq_zero fun i _ => by simp only [specPadA0, ht₂, ↓reduceDIte, mul_zero]
      rw [h0]
      by_cases h12 : t₁ = t₂
      · subst h12; exact False.elim (ht₂ ht₁)
      · simp [h12]
  · have h0 : ∑ i : Fin m, specPadA0 σ U s i t₁ * specPadA0 σ U s i t₂ = 0 :=
      Finset.sum_eq_zero fun i _ => by simp only [specPadA0, ht₁, ↓reduceDIte, zero_mul]
    rw [h0]
    by_cases h12 : t₁ = t₂
    · subst h12; simp [ht₁]
    · simp [h12]

theorem specPadM0_isHermitian {m K : ℕ} (σ : ℝ) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) {s : Fin m → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i) :
    (specPadM0 (K := K) σ U s).IsHermitian := by
  rw [specPadM0_eq_diagonal σ hU hs_nonneg]
  exact Matrix.isHermitian_diagonal _

theorem specPadM0_trace {m K : ℕ} (σ : ℝ) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) {s : Fin m → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i)
    (hs_trunc : ∀ i : Fin m, min K m ≤ (i : ℕ) → s i = 0) :
    (specPadM0 (K := K) σ U s).trace = σ ^ 2 * ∑ i : Fin m, s i := by
  rw [specPadM0_eq_diagonal σ hU hs_nonneg, Matrix.trace_diagonal]
  let g : ℕ → ℝ := fun n => if hn : n < m then σ ^ 2 * s ⟨n, hn⟩ else 0
  have h1 :
      (∑ t : Fin K, if ht : (t : ℕ) < min K m then
        σ ^ 2 * s ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩ else 0) =
        ∑ t : Fin K, if (t : ℕ) < min K m then g t.1 else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : (t : ℕ) < min K m
    · simp [ht, g, lt_of_lt_of_le ht (min_le_right K m)]
    · simp [ht]
  have h2 :
      (σ ^ 2 * ∑ i : Fin m, s i) =
        ∑ i : Fin m, if (i : ℕ) < min K m then g i.1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (i : ℕ) < min K m
    · simp [hi, g, i.isLt]
    · have hge : min K m ≤ (i : ℕ) := Nat.not_lt.mp hi
      simp [hi, hs_trunc i hge]
  rw [h1, h2]
  exact sum_fin_lt_min_eq g

theorem realizable_of_spectral_pad {m K : ℕ} (hK : 1 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    {s : Fin m → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i)
    (hs_trunc : ∀ i : Fin m, min K m ≤ (i : ℕ) → s i = 0)
    (hs_sum : ∑ i : Fin m, s i ≤ (K : ℝ) / σ ^ 2) :
    (∀ t : Fin K, ∑ i : Fin m, (specPadA (K := K) σ U s i t) ^ 2 ≤ 1) ∧
      (1 / σ ^ 2) • (specPadA (K := K) σ U s * (specPadA (K := K) σ U s)ᵀ) =
        U * Matrix.diagonal s * Uᵀ := by
  constructor
  · intro t
    set M₀ := specPadM0 (K := K) σ U s
    have hcol : ∑ i : Fin m, (specPadA (K := K) σ U s i t) ^ 2 =
        ((eqDiag M₀)ᵀ * M₀ * eqDiag M₀) t t := by
      have hsq :
          ∑ i : Fin m, (specPadA (K := K) σ U s i t) ^ 2 =
            ((specPadA (K := K) σ U s)ᵀ * specPadA (K := K) σ U s) t t := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [hsq]
      simp only [specPadA, M₀, specPadM0, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hcol, eqDiag_diag hK M₀ (specPadM0_isHermitian σ hU hs_nonneg) t,
      specPadM0_trace σ hU hs_nonneg hs_trunc]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hσ2_pos : 0 < σ ^ 2 := by positivity
    have hle : σ ^ 2 * ∑ i : Fin m, s i ≤ (K : ℝ) := by
      calc
        σ ^ 2 * ∑ i : Fin m, s i ≤ σ ^ 2 * ((K : ℝ) / σ ^ 2) :=
          mul_le_mul_of_nonneg_left hs_sum hσ2_pos.le
        _ = (K : ℝ) := by field_simp
    exact (div_le_one hK_pos).2 hle
  · have hmul :
        specPadA (K := K) σ U s * (specPadA (K := K) σ U s)ᵀ =
          specPadA0 (K := K) σ U s * (specPadA0 (K := K) σ U s)ᵀ := by
      unfold specPadA
      rw [Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (eqDiag (specPadM0 (K := K) σ U s)),
        eqDiag_mul_transpose (specPadM0 (K := K) σ U s), Matrix.one_mul]
    rw [hmul]
    exact specPadA0_mul_transpose hσ U hs_nonneg hs_trunc

/-- **Theorem 1 (`gram_realizable`)**: Equivalence between spectral/rank-constrained Gram
feasibility and realizability by `K` unit-ball probe columns (`A : Matrix (Fin m) (Fin K) ℝ`). -/
theorem gram_realizable {m K : ℕ} (hK : 1 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    (G : Matrix (Fin m) (Fin m) ℝ) :
    feasibleGram m K σ G ↔ realizableGram m K σ G := by
  constructor
  · intro h
    have hPSD := h.1
    have htrace := h.2.1
    have hrank := h.2.2
    have hH := hPSD.isHermitian
    have hpad := realizable_of_spectral_pad hK hσ
      (sortedU_transpose_mul_self G hH)
      (eigs_nonneg hPSD)
      (fun i hi => eigs_eq_zero_of_rank_le hPSD hrank hi)
      (by rw [← trace_eq_sum_eigs]; exact htrace)
    refine ⟨specPadA σ (sortedU G hH) (eigs G), hpad.1, ?_⟩
    exact (sortedU_spectral G hH).trans hpad.2.symm
  · rintro ⟨A, hA, hG⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hG]
      have hAAt : (A * Aᵀ).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose A
      exact hAAt.smul (by positivity)
    · rw [hG, Matrix.trace_smul, smul_eq_mul]
      have htr : (A * Aᵀ).trace ≤ (K : ℝ) := by
        calc
          (A * Aᵀ).trace = ∑ i : Fin m, ∑ t : Fin K, (A i t) ^ 2 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
          _ = ∑ t : Fin K, ∑ i : Fin m, (A i t) ^ 2 := Finset.sum_comm
          _ ≤ ∑ _t : Fin K, (1 : ℝ) := Finset.sum_le_sum fun t _ => hA t
          _ = (K : ℝ) := by simp
      calc
        (1 / σ ^ 2) * (A * Aᵀ).trace ≤ (1 / σ ^ 2) * (K : ℝ) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
        _ = (K : ℝ) / σ ^ 2 := by ring
    · rw [hG, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by positivity))]
      exact le_min ((Matrix.rank_mul_le_left A Aᵀ).trans (Matrix.rank_le_width A))
        (Matrix.rank_le_height (A * Aᵀ))

#print axioms Stage7.RankTraceBatch.gram_realizable

/-! ## Section 9: Matrix Gain Spectral Formula & Doubly-Stochastic Abel Rearrangement -/

/-- Spectral representation of `1 - (1 + G)⁻¹` for any PSD matrix `G`. -/
theorem one_sub_one_add_inv_spectral {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) :
    1 - (1 + G)⁻¹ =
      sortedU G hG.isHermitian * Matrix.diagonal (fun j => f (eigs G j)) *
        (sortedU G hG.isHermitian)ᵀ := by
  set V := sortedU G hG.isHermitian
  set s := eigs G
  have hVVt : V * Vᵀ = 1 := sortedU_mul_transpose_self G hG.isHermitian
  have hVtV : Vᵀ * V = 1 := sortedU_transpose_mul_self G hG.isHermitian
  have h1G : 1 + G = V * Matrix.diagonal (fun j => 1 + s j) * Vᵀ := by
    calc
      1 + G
        = V * (1 : Matrix (Fin m) (Fin m) ℝ) * Vᵀ + V * Matrix.diagonal s * Vᵀ := by
            rw [Matrix.mul_one, hVVt, ← sortedU_spectral G hG.isHermitian]
      _ = V * Matrix.diagonal (fun j => 1 + s j) * Vᵀ := by
            rw [← Matrix.diagonal_one, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  let W := V * Matrix.diagonal (fun j => (1 + s j)⁻¹) * Vᵀ
  have hmul : (1 + G) * W = 1 := by
    calc
      (1 + G) * W
        = V * (Matrix.diagonal (fun j => 1 + s j) * (Vᵀ * V) *
            Matrix.diagonal (fun j => (1 + s j)⁻¹)) * Vᵀ := by
            simp only [W, h1G, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun j => 1 + s j) * Matrix.diagonal (fun j => (1 + s j)⁻¹)) * Vᵀ := by
            rw [hVtV, Matrix.mul_one]
      _ = V * Matrix.diagonal (fun j => (1 + s j) * (1 + s j)⁻¹) * Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
      _ = V * (1 : Matrix (Fin m) (Fin m) ℝ) * Vᵀ := by
            have hdiag : (fun j => (1 + s j) * (1 + s j)⁻¹) = fun _ => (1 : ℝ) := by
              funext j
              have hpos : 1 + s j ≠ 0 := by linarith [eigs_nonneg hG j]
              exact mul_inv_cancel₀ hpos
            rw [hdiag, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hVVt]
  have hinv : (1 + G)⁻¹ = W := Matrix.inv_eq_right_inv hmul
  rw [hinv]
  calc
    1 - W
      = V * Matrix.diagonal (fun _ => (1 : ℝ)) * Vᵀ -
          V * Matrix.diagonal (fun j => (1 + s j)⁻¹) * Vᵀ := by
          simp only [W, Matrix.diagonal_one, Matrix.mul_one, hVVt]
    _ = V * Matrix.diagonal (fun j => 1 - (1 + s j)⁻¹) * Vᵀ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    _ = V * Matrix.diagonal (fun j => f (s j)) * Vᵀ := by
          have hfun : (fun j => 1 - (1 + s j)⁻¹) = fun j => f (s j) := by
            funext j
            unfold f
            have hpos : 1 + s j ≠ 0 := by linarith [eigs_nonneg hG j]
            field_simp
            ring
          rw [hfun]

/-- Spectral alignment formula for `matGain H G` when `H` is Hermitian and `G` is PSD. -/
theorem matGain_spectral_formula {m : ℕ} {H G : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsHermitian) (hG : G.PosSemidef) :
    matGain H G =
      ∑ i : Fin m, ∑ j : Fin m,
        eigs H i * ((sortedU H hH)ᵀ * sortedU G hG.isHermitian) i j ^ 2 * f (eigs G j) := by
  set U := sortedU H hH
  set V := sortedU G hG.isHermitian
  set d := eigs H
  set s := eigs G
  set B := Uᵀ * V
  unfold matGain
  rw [sortedU_spectral H hH, one_sub_one_add_inv_spectral hG]
  have hassoc1 :
      (U * Matrix.diagonal d * Uᵀ) * (V * Matrix.diagonal (fun j => f (s j)) * Vᵀ) =
        U * (Matrix.diagonal d * B * Matrix.diagonal (fun j => f (s j)) * Vᵀ) := by
    simp only [B, Matrix.mul_assoc]
  rw [hassoc1, Matrix.trace_mul_comm]
  have hVtU : Vᵀ * U = Bᵀ := by
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hassoc2 :
      (Matrix.diagonal d * B * Matrix.diagonal (fun j => f (s j)) * Vᵀ) * U =
        (Matrix.diagonal d * B) * (Matrix.diagonal (fun j => f (s j)) * Bᵀ) := by
    calc
      (Matrix.diagonal d * B * Matrix.diagonal (fun j => f (s j)) * Vᵀ) * U
        = Matrix.diagonal d * B * Matrix.diagonal (fun j => f (s j)) * (Vᵀ * U) := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal d * B) * (Matrix.diagonal (fun j => f (s j)) * Bᵀ) := by
            rw [hVtU]
            simp only [Matrix.mul_assoc]
  rw [hassoc2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Basis-aligned `matGain` identity (reusable across M3, M4, and M5). -/
theorem matGain_eq_sum_of_same_basis {m : ℕ}
    {H G U : Matrix (Fin m) (Fin m) ℝ}
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    {d s : Fin m → ℝ}
    (hH : H = U * Matrix.diagonal d * Uᵀ)
    (hG : G = U * Matrix.diagonal s * Uᵀ)
    (hs : ∀ i, 0 ≤ s i) :
    matGain H G = ∑ i : Fin m, d i * f (s i) := by
  have h1G : 1 + G = U * Matrix.diagonal (fun i => 1 + s i) * Uᵀ := by
    calc
      1 + G
        = U * (1 : Matrix (Fin m) (Fin m) ℝ) * Uᵀ + U * Matrix.diagonal s * Uᵀ := by
            rw [Matrix.mul_one, hUUt, ← hG]
      _ = U * Matrix.diagonal (fun i => 1 + s i) * Uᵀ := by
            rw [← Matrix.diagonal_one, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  let W := U * Matrix.diagonal (fun i => (1 + s i)⁻¹) * Uᵀ
  have hmul : (1 + G) * W = 1 := by
    calc
      (1 + G) * W
        = U * (Matrix.diagonal (fun i => 1 + s i) * (Uᵀ * U) *
            Matrix.diagonal (fun i => (1 + s i)⁻¹)) * Uᵀ := by
            simp only [W, h1G, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => 1 + s i) * Matrix.diagonal (fun i => (1 + s i)⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => (1 + s i) * (1 + s i)⁻¹) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
      _ = U * (1 : Matrix (Fin m) (Fin m) ℝ) * Uᵀ := by
            have hdiag : (fun i => (1 + s i) * (1 + s i)⁻¹) = fun _ => (1 : ℝ) := by
              funext i
              have hpos : 1 + s i ≠ 0 := by linarith [hs i]
              exact mul_inv_cancel₀ hpos
            rw [hdiag, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hinv : (1 + G)⁻¹ = W := Matrix.inv_eq_right_inv hmul
  have hsub : 1 - (1 + G)⁻¹ = U * Matrix.diagonal (fun i => f (s i)) * Uᵀ := by
    rw [hinv]
    calc
      1 - W
        = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ -
            U * Matrix.diagonal (fun i => (1 + s i)⁻¹) * Uᵀ := by
            simp only [W, Matrix.diagonal_one, Matrix.mul_one, hUUt]
      _ = U * Matrix.diagonal (fun i => 1 - (1 + s i)⁻¹) * Uᵀ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      _ = U * Matrix.diagonal (fun i => f (s i)) * Uᵀ := by
            have hfun : (fun i => 1 - (1 + s i)⁻¹) = fun i => f (s i) := by
              funext i
              have hlt : -1 < s i := by linarith [hs i]
              have hsub1 := f_one_sub hlt
              rw [one_div] at hsub1
              linarith
            rw [hfun]
  unfold matGain
  rw [hH, hsub]
  have hprod :
      (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i => f (s i)) * Uᵀ) =
        U * Matrix.diagonal (fun i => d i * f (s i)) * Uᵀ := by
    calc
      (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i => f (s i)) * Uᵀ)
        = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun i => f (s i))) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => f (s i))) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => d i * f (s i)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
  rw [hprod, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]

theorem ortho_mul_is_ortho {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℝ}
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1) :
    (Uᵀ * V)ᵀ * (Uᵀ * V) = 1 ∧ (Uᵀ * V) * (Uᵀ * V)ᵀ = 1 := by
  constructor
  · calc
      (Uᵀ * V)ᵀ * (Uᵀ * V) = Vᵀ * (U * Uᵀ) * V := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Vᵀ * V := by rw [hUUt, Matrix.mul_one]
      _ = 1 := hVtV
  · calc
      (Uᵀ * V) * (Uᵀ * V)ᵀ = Uᵀ * (V * Vᵀ) * U := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hVVt, Matrix.mul_one]
      _ = 1 := hUtU

theorem ortho_sq_doubly_stochastic {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (h1 : Bᵀ * B = 1) (h2 : B * Bᵀ = 1) :
    (∀ i j : Fin m, 0 ≤ (B i j) ^ 2) ∧
    (∀ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 = 1) ∧
    (∀ j : Fin m, ∑ i : Fin m, (B i j) ^ 2 = 1) := by
  refine ⟨fun i j => sq_nonneg (B i j), ?_, ?_⟩
  · intro i
    have h_entry := congr_fun (congr_fun h2 i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h_entry
  · intro j
    have h_entry := congr_fun (congr_fun h1 j) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h_entry

private theorem fin_telescope_last {n : ℕ} (g : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    g j = g (Fin.last n) +
      ∑ k : Fin n, if (j : ℕ) ≤ (k : ℕ) then g k.castSucc - g k.succ else 0 := by
  induction n with
  | zero =>
    have hj : j = Fin.last 0 := Fin.ext (by omega)
    subst hj
    simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    let g' : Fin (n + 1) → ℝ := fun r => g r.succ
    have hlast : Fin.last (n + 1) = (Fin.last n).succ := Fin.ext rfl
    cases j using Fin.cases with
    | zero =>
      have h0 : ((0 : Fin (n + 2)) : ℕ) ≤ ((0 : Fin (n + 1)) : ℕ) := le_rfl
      simp only [h0, ↓reduceIte, Fin.castSucc_zero]
      have ih0 := ih g' 0
      have hsum :
          (∑ x : Fin n,
            if ((0 : Fin (n + 2)) : ℕ) ≤ (x.succ : ℕ) then
              g x.succ.castSucc - g x.succ.succ
            else 0) =
          ∑ x : Fin n,
            if ((0 : Fin (n + 1)) : ℕ) ≤ (x : ℕ) then
              g' x.castSucc - g' x.succ
            else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx1 : ((0 : Fin (n + 2)) : ℕ) ≤ (x.succ : ℕ) := Nat.zero_le _
        have hx2 : ((0 : Fin (n + 1)) : ℕ) ≤ (x : ℕ) := Nat.zero_le _
        have hcs : x.succ.castSucc = x.castSucc.succ := Fin.ext rfl
        simp only [hx1, hx2, ↓reduceIte, g', hcs]
      rw [hsum, hlast]
      have hg'0 : g' 0 = g (0 : Fin (n + 1)).succ := rfl
      have hg'last : g' (Fin.last n) = g (Fin.last n).succ := rfl
      linarith
    | succ j' =>
      have hnot : ¬((j'.succ : ℕ) ≤ ((0 : Fin (n + 1)) : ℕ)) :=
        Nat.not_le.mpr (Nat.succ_pos _)
      simp only [hnot, ↓reduceIte]
      have ihj := ih g' j'
      have hsum :
          (∑ x : Fin n,
            if (j'.succ : ℕ) ≤ (x.succ : ℕ) then
              g x.succ.castSucc - g x.succ.succ
            else 0) =
          ∑ x : Fin n,
            if (j' : ℕ) ≤ (x : ℕ) then
              g' x.castSucc - g' x.succ
            else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (j'.succ : ℕ) ≤ (x.succ : ℕ) ↔ (j' : ℕ) ≤ (x : ℕ) :=
          Nat.succ_le_succ_iff
        have hcs : x.succ.castSucc = x.castSucc.succ := Fin.ext rfl
        simp only [hiff, g', hcs]
      rw [hsum, hlast]
      have hg'j : g' j' = g j'.succ := rfl
      have hg'last : g' (Fin.last n) = g (Fin.last n).succ := rfl
      linarith

private theorem prefix_dom_le_of_doubly_stochastic {n : ℕ} (k : Fin n)
    {d : Fin (n + 1) → ℝ} (hd : Antitone d)
    {w : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hw_nonneg : ∀ i j : Fin (n + 1), 0 ≤ w i j)
    (hw_row : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), w i j = 1)
    (hw_col : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), w i j = 1) :
    ∑ i : Fin (n + 1), d i * (∑ j : Fin (n + 1), if (j : ℕ) ≤ (k : ℕ) then w i j else 0) ≤
      ∑ i : Fin (n + 1), if (i : ℕ) ≤ (k : ℕ) then d i else 0 := by
  let p : Fin (n + 1) → ℝ := fun i => ∑ j : Fin (n + 1), if (j : ℕ) ≤ (k : ℕ) then w i j else 0
  let q : Fin (n + 1) → ℝ := fun i => if (i : ℕ) ≤ (k : ℕ) then 1 else 0
  have hp0 : ∀ i, 0 ≤ p i := fun i =>
    Finset.sum_nonneg fun j _ => by split_ifs; exact hw_nonneg i j; exact le_rfl
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    calc
      p i ≤ ∑ j : Fin (n + 1), w i j :=
        Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact hw_nonneg i j
      _ = 1 := hw_row i
  have hpq : ∑ i : Fin (n + 1), p i = ∑ i : Fin (n + 1), q i := by
    calc
      ∑ i : Fin (n + 1), p i
        = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), if (j : ℕ) ≤ (k : ℕ) then w i j else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin (n + 1), q j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hjk : (j : ℕ) ≤ (k : ℕ)
            · simp only [hjk, ↓reduceIte, q]
              exact hw_col j
            · simp [hjk, q]
  have hrhs :
      (∑ i : Fin (n + 1), if (i : ℕ) ≤ (k : ℕ) then d i else 0) =
        ∑ i : Fin (n + 1), d i * q i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hik : (i : ℕ) ≤ (k : ℕ) <;> simp [hik, q]
  rw [hrhs]
  apply sub_nonneg.mp
  have hdiff :
      (∑ i : Fin (n + 1), d i * q i) - (∑ i : Fin (n + 1), d i * p i) =
        ∑ i : Fin (n + 1), (d i - d k.castSucc) * (q i - p i) := by
    have hshift :
        ∑ i : Fin (n + 1), d k.castSucc * q i = ∑ i : Fin (n + 1), d k.castSucc * p i := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hpq]
    calc
      (∑ i : Fin (n + 1), d i * q i) - (∑ i : Fin (n + 1), d i * p i)
        = ((∑ i : Fin (n + 1), d i * q i) - (∑ i : Fin (n + 1), d i * p i)) -
            ((∑ i : Fin (n + 1), d k.castSucc * q i) -
              (∑ i : Fin (n + 1), d k.castSucc * p i)) := by
            rw [hshift, sub_self, sub_zero]
      _ = ∑ i : Fin (n + 1), (d i - d k.castSucc) * (q i - p i) := by
            simp_rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
  rw [hdiff]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hik : (i : ℕ) ≤ (k : ℕ)
  · have hdi : d k.castSucc ≤ d i := hd (Fin.mk_le_mk.mpr hik)
    have hqi : q i = 1 := by simp [q, hik]
    exact mul_nonneg (sub_nonneg.mpr hdi) (by linarith [hp1 i])
  · have hki : (k : ℕ) ≤ (i : ℕ) := Nat.le_of_not_ge hik
    have hdi : d i ≤ d k.castSucc := hd (Fin.mk_le_mk.mpr hki)
    have hqi : q i = 0 := by simp [q, hik]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hdi) (by linarith [hp0 i])

/-- Abel summation by parts rearrangement inequality for antitone sequences under
doubly-stochastic weights. -/
theorem abel_rearrangement_doubly_stochastic {m : ℕ} {d a : Fin m → ℝ}
    (hd : Antitone d) (ha : Antitone a)
    {w : Fin m → Fin m → ℝ}
    (hw_nonneg : ∀ i j : Fin m, 0 ≤ w i j)
    (hw_row : ∀ i : Fin m, ∑ j : Fin m, w i j = 1)
    (hw_col : ∀ j : Fin m, ∑ i : Fin m, w i j = 1) :
    ∑ i : Fin m, ∑ j : Fin m, d i * w i j * a j ≤ ∑ i : Fin m, d i * a i := by
  cases m with
  | zero => simp
  | succ n =>
    let c : ℝ := a (Fin.last n)
    let δ : Fin n → ℝ := fun k => a k.castSucc - a k.succ
    have hδ : ∀ k : Fin n, 0 ≤ δ k := fun k => sub_nonneg.mpr (ha (Fin.castSucc_le_succ k))
    have hlhs :
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), d i * w i j * a j) =
          (∑ i : Fin (n + 1), d i * c) +
            ∑ k : Fin n, δ k *
              (∑ i : Fin (n + 1), d i *
                (∑ j : Fin (n + 1), if (j : ℕ) ≤ (k : ℕ) then w i j else 0)) := by
      have hterm : ∀ i : Fin (n + 1),
          (∑ j : Fin (n + 1), d i * w i j * a j) =
            d i * c +
              ∑ k : Fin n, δ k *
                (d i * (∑ j : Fin (n + 1), if (j : ℕ) ≤ (k : ℕ) then w i j else 0)) := by
        intro i
        have hrew : ∀ j : Fin (n + 1),
            d i * w i j * a j =
              d i * w i j * c +
                ∑ k : Fin n, δ k * (d i * (if (j : ℕ) ≤ (k : ℕ) then w i j else 0)) := by
          intro j
          rw [fin_telescope_last a j, mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hjk : (j : ℕ) ≤ (k : ℕ)
          · simp only [hjk, ↓reduceIte, δ]; ring
          · simp [hjk]
        simp_rw [hrew, Finset.sum_add_distrib]
        congr 1
        · calc
            ∑ j : Fin (n + 1), d i * w i j * c
              = (d i * c) * ∑ j : Fin (n + 1), w i j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = d i * c := by rw [hw_row i, mul_one]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
    have hrhs :
        (∑ i : Fin (n + 1), d i * a i) =
          (∑ i : Fin (n + 1), d i * c) +
            ∑ k : Fin n, δ k * (∑ i : Fin (n + 1), if (i : ℕ) ≤ (k : ℕ) then d i else 0) := by
      have hterm : ∀ i : Fin (n + 1),
          d i * a i =
            d i * c + ∑ k : Fin n, δ k * (if (i : ℕ) ≤ (k : ℕ) then d i else 0) := by
        intro i
        rw [fin_telescope_last a i, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hik : (i : ℕ) ≤ (k : ℕ)
        · simp only [hik, ↓reduceIte, δ]; ring
        · simp [hik]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
    rw [hlhs, hrhs]
    exact add_le_add (le_refl _) (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left
        (prefix_dom_le_of_doubly_stochastic k hd hw_nonneg hw_row hw_col) (hδ k))

/-! ## Section 10: Tangent Remainder Identity & Water-Filling Optimality -/

theorem tangent_remainder_identity {x y : ℝ} (hx : x ≠ -1) (hy : y ≠ -1) :
    f x - f y - (1 / (1 + y) ^ 2) * (x - y) =
      -((x - y) ^ 2) / ((1 + x) * (1 + y) ^ 2) := by
  unfold f
  have hx1 : 1 + x ≠ 0 := fun h => hx (by linarith)
  have hy1 : 1 + y ≠ 0 := fun h => hy (by linarith)
  field_simp
  ring

theorem tangent_remainder_nonpos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f x - f y - (1 / (1 + y) ^ 2) * (x - y) ≤ 0 := by
  rw [tangent_remainder_identity (by linarith) (by linarith)]
  have hnum : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have hden : 0 < (1 + x) * (1 + y) ^ 2 := by positivity
  rw [neg_div]
  linarith [div_nonneg hnum hden.le]

theorem f_le_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f x ≤ f y + (1 / (1 + y) ^ 2) * (x - y) := by
  linarith [tangent_remainder_nonpos hx hy]

private theorem finset_downward_eq_lt_card {m : ℕ} (S : Finset (Fin m))
    (hdown : ∀ i j : Fin m, (j : ℕ) ≤ (i : ℕ) → i ∈ S → j ∈ S) :
    ∀ i : Fin m, i ∈ S ↔ (i : ℕ) < S.card := by
  intro i
  constructor
  · intro hi
    let fn : Fin ((i : ℕ) + 1) → S := fun k =>
      ⟨⟨k.1, lt_of_lt_of_le k.isLt i.isLt⟩,
        hdown i ⟨k.1, lt_of_lt_of_le k.isLt i.isLt⟩ (Nat.le_of_lt_succ k.isLt) hi⟩
    have hinj : Function.Injective fn := by
      intro a b hab
      exact Fin.ext (congrArg (fun x => (x.1 : ℕ)) hab)
    have hcard : (i : ℕ) + 1 ≤ Fintype.card S := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective fn hinj
    simpa [Fintype.card_coe] using hcard
  · intro hlt
    by_contra hi
    let fn : S → Fin (i : ℕ) := fun j =>
      ⟨j.1.1, by
        by_contra hge
        have hle : (i : ℕ) ≤ (j.1 : ℕ) := Nat.le_of_not_lt hge
        exact hi (hdown j.1 i hle j.2)⟩
    have hinj : Function.Injective fn := by
      intro a b hab
      exact Subtype.ext (Fin.ext (congrArg (@Fin.val (i : ℕ)) hab))
    have hcard : Fintype.card S ≤ (i : ℕ) := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective fn hinj
    rw [Fintype.card_coe] at hcard
    omega

private theorem sum_ite_lt_one (m k : ℕ) :
    (∑ i : Fin m, if (i : ℕ) < k then (1 : ℝ) else 0) = ((min k m : ℕ) : ℝ) := by
  rw [← Finset.sum_filter]
  have hcard :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), (1 : ℝ)) =
        ∑ _x : Fin (min k m), (1 : ℝ) := by
    refine Finset.sum_bij
      (fun i hi => ⟨i.1, lt_min (Finset.mem_filter.mp hi).2 i.isLt⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (congrArg (@Fin.val (min k m)) hab)
    · intro x _
      exact ⟨⟨x.1, lt_of_lt_of_le x.isLt (min_le_right k m)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le x.isLt (min_le_left k m)⟩,
        rfl⟩
    · intro _ _; rfl
  rw [hcard]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem sum_ite_lt_one_of_le {m k : ℕ} (hkm : k ≤ m) :
    (∑ i : Fin m, if (i : ℕ) < k then (1 : ℝ) else 0) = (k : ℝ) := by
  rw [sum_ite_lt_one m k, min_eq_left hkm]

theorem waterAlloc_zero_lam {m : ℕ} (q : ℕ) {d : Fin m → ℝ} (hd : Antitone d) (i : Fin m) :
    waterAlloc q 0 d i = 0 := by
  by_cases hm : m = 0
  · subst hm; exact Fin.elim0 i
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    by_cases hq : q = 0
    · subst hq; exact waterAlloc_eq_zero_of_ge (Nat.zero_le _)
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
      by_cases hd0 : d ⟨0, hm1⟩ ≤ 0
      · have hle0 : ∀ j : Fin m, d j ≤ 0 := fun j =>
          le_trans (hd (Fin.mk_le_mk.mpr (Nat.zero_le _))) hd0
        have hsqrt0 : ∀ j : Fin m, Real.sqrt (d j) = 0 := fun j =>
          Real.sqrt_eq_zero_of_nonpos (hle0 j)
        have hnu0 : sqrtNu q 0 d = 0 := by
          apply le_antisymm _ (sqrtNu_nonneg q 0 d)
          rw [sqrtNu_le_iff le_rfl]
          intro k _ _
          have hp0 : prefixSqrtSum d k = 0 := by
            unfold prefixSqrtSum
            exact Finset.sum_eq_zero fun j _ => by split_ifs <;> simp [hsqrt0 j]
          simp [candidateSqrtNu, hp0]
        unfold waterAlloc
        split_ifs
        · simp [hsqrt0 i, hnu0]
        · rfl
      · have hd0_pos : 0 < d ⟨0, hm1⟩ := lt_of_not_ge hd0
        have hcand1 : candidateSqrtNu 0 d 1 = Real.sqrt (d ⟨0, hm1⟩) := by
          unfold candidateSqrtNu
          rw [prefixSqrtSum_one hm1 d]
          norm_num
        have hnu_ge : Real.sqrt (d ⟨0, hm1⟩) ≤ sqrtNu q 0 d := by
          rw [← hcand1]
          exact le_sqrtNu le_rfl hq1 0 d
        have hnu_pos : 0 < sqrtNu q 0 d := lt_of_lt_of_le (Real.sqrt_pos.mpr hd0_pos) hnu_ge
        have hle_top : Real.sqrt (d i) ≤ sqrtNu q 0 d := by
          have hdi_le : d i ≤ d ⟨0, hm1⟩ := hd (Fin.mk_le_mk.mpr (Nat.zero_le _))
          exact le_trans (Real.sqrt_le_sqrt hdi_le) hnu_ge
        have hdiv_le : Real.sqrt (d i) / sqrtNu q 0 d ≤ 1 := (div_le_one hnu_pos).2 hle_top
        unfold waterAlloc
        split_ifs
        · exact max_eq_right (by linarith)
        · rfl

theorem waterAlloc_zero_eig0 {m : ℕ} (hm : 1 ≤ m) (q : ℕ) (lam : ℝ) {d : Fin m → ℝ}
    (hd : Antitone d) (hd0 : d ⟨0, hm⟩ = 0) (i : Fin m) :
    waterAlloc q lam d i = 0 := by
  have hle0 : ∀ j : Fin m, d j ≤ 0 := fun j => by
    have h := hd (show (⟨0, hm⟩ : Fin m) ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le (j : ℕ)))
    linarith
  have hsqrt0 : ∀ j : Fin m, Real.sqrt (d j) = 0 := fun j =>
    Real.sqrt_eq_zero_of_nonpos (hle0 j)
  have hnu0 : sqrtNu q lam d = 0 := by
    apply le_antisymm _ (sqrtNu_nonneg q lam d)
    rw [sqrtNu_le_iff le_rfl]
    intro k _ _
    have hp0 : prefixSqrtSum d k = 0 := by
      unfold prefixSqrtSum
      exact Finset.sum_eq_zero fun j _ => by split_ifs <;> simp [hsqrt0 j]
    simp [candidateSqrtNu, hp0]
  unfold waterAlloc
  split_ifs
  · simp [hsqrt0 i, hnu0]
  · rfl

/-- Feasibility of `waterAlloc`: requires `Antitone d` (fails for non-antitone `d`). -/
theorem waterAlloc_sum_le {m : ℕ} (q : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    {d : Fin m → ℝ} (hd : Antitone d) :
    ∑ i : Fin m, waterAlloc q lam d i ≤ lam := by
  set νs := sqrtNu q lam d
  by_cases hν : νs ≤ 0
  · have hν0 : νs = 0 := le_antisymm hν (sqrtNu_nonneg q lam d)
    have hsum0 : ∑ i : Fin m, waterAlloc q lam d i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold waterAlloc
      change (if (i : ℕ) < q then max (Real.sqrt (d i) / νs - 1) 0 else 0) = 0
      split_ifs
      · simp [hν0]
      · rfl
    linarith
  · have hν_pos : 0 < νs := lt_of_not_ge hν
    let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (i : ℕ) < q ∧ νs < Real.sqrt (d i))
    have hdown : ∀ i j : Fin m, (j : ℕ) ≤ (i : ℕ) → i ∈ S → j ∈ S := by
      intro i j hji hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ j, lt_of_le_of_lt hji hi.2.1, ?_⟩
      exact lt_of_lt_of_le hi.2.2 (Real.sqrt_le_sqrt (hd (Fin.mk_le_mk.mpr hji)))
    have hiff : ∀ i : Fin m, i ∈ S ↔ (i : ℕ) < S.card := finset_downward_eq_lt_card S hdown
    set k := S.card
    by_cases hk0 : k = 0
    · have hsum0 : ∑ i : Fin m, waterAlloc q lam d i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnotS : i ∉ S := by
          rw [hiff, hk0]
          exact Nat.not_lt_zero _
        rw [Finset.mem_filter] at hnotS
        unfold waterAlloc
        split_ifs with hq
        · have hle : Real.sqrt (d i) ≤ νs := by
            by_contra hgt
            exact hnotS ⟨Finset.mem_univ i, hq, lt_of_not_ge hgt⟩
          have hdiv : Real.sqrt (d i) / νs ≤ 1 := (div_le_one hν_pos).2 hle
          exact max_eq_right (by linarith)
        · rfl
      linarith
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkm : k ≤ m := by
        simpa [k, Fintype.card_fin] using Finset.card_le_univ S
      have hkq : k ≤ q := by
        by_contra hqk
        have hqk' : q < k := Nat.lt_of_not_ge hqk
        have hqm : q < m := lt_of_lt_of_le hqk' hkm
        have hi_mem : (⟨q, hqm⟩ : Fin m) ∈ S := (hiff ⟨q, hqm⟩).2 hqk'
        rw [Finset.mem_filter] at hi_mem
        exact Nat.lt_irrefl q hi_mem.2.1
      have hterm : ∀ i : Fin m,
          waterAlloc q lam d i =
            (if (i : ℕ) < k then Real.sqrt (d i) else 0) / νs -
              (if (i : ℕ) < k then (1 : ℝ) else 0) := by
        intro i
        by_cases hi : (i : ℕ) < k
        · have hiS : i ∈ S := (hiff i).2 hi
          rw [Finset.mem_filter] at hiS
          have hgt : 0 ≤ Real.sqrt (d i) / νs - 1 := by
            have : 1 < Real.sqrt (d i) / νs := (one_lt_div hν_pos).2 hiS.2.2
            linarith
          unfold waterAlloc
          change (if (i : ℕ) < q then max (Real.sqrt (d i) / νs - 1) 0 else 0) =
            (if (i : ℕ) < k then Real.sqrt (d i) else 0) / νs -
              (if (i : ℕ) < k then (1 : ℝ) else 0)
          simp only [hiS.2.1, hi, ↓reduceIte]
          exact max_eq_left hgt
        · have hnotS : i ∉ S := by
            intro hiS
            exact hi ((hiff i).1 hiS)
          rw [Finset.mem_filter] at hnotS
          unfold waterAlloc
          change (if (i : ℕ) < q then max (Real.sqrt (d i) / νs - 1) 0 else 0) =
            (if (i : ℕ) < k then Real.sqrt (d i) else 0) / νs -
              (if (i : ℕ) < k then (1 : ℝ) else 0)
          simp only [hi, ↓reduceIte, zero_div, sub_zero]
          split_ifs with hq
          · have hle : Real.sqrt (d i) ≤ νs := by
              by_contra hgt
              exact hnotS ⟨Finset.mem_univ i, hq, lt_of_not_ge hgt⟩
            have hdiv : Real.sqrt (d i) / νs ≤ 1 := (div_le_one hν_pos).2 hle
            exact max_eq_right (by linarith)
          · rfl
      have hsum_eq :
          (∑ i : Fin m, waterAlloc q lam d i) = prefixSqrtSum d k / νs - (k : ℝ) := by
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
        rw [sum_ite_lt_one_of_le hkm]
        rfl
      rw [hsum_eq]
      have hle_nu : candidateSqrtNu lam d k ≤ νs := le_sqrtNu hk1 hkq lam d
      have hlk_pos : 0 < lam + (k : ℝ) := add_pos_of_nonneg_of_pos hlam (Nat.cast_pos.mpr hk1)
      have hmul : prefixSqrtSum d k ≤ (lam + (k : ℝ)) * νs := by
        unfold candidateSqrtNu at hle_nu
        linarith [(div_le_iff₀ hlk_pos).1 hle_nu]
      have hdiv : prefixSqrtSum d k / νs ≤ lam + (k : ℝ) := (div_le_iff₀ hν_pos).2 hmul
      linarith

/-- Positive-`d₀` water-filling closed form, active prefix characterization, and KKT-threshold
uniqueness (reusable across M3 and M5). -/
theorem waterValue_closed_form_of_pos {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    {lam : ℝ} (hlam : 0 < lam) {d : Fin m → ℝ}
    (hd : Antitone d) (hd_nonneg : ∀ i, 0 ≤ d i) (hd0 : 0 < d ⟨0, hm⟩) :
    ∃ kstar : ℕ, 1 ≤ kstar ∧ kstar ≤ min q m ∧
      sqrtNu q lam d = candidateSqrtNu lam d kstar ∧
      (∀ i : Fin m, (i : ℕ) < kstar ↔ (i : ℕ) < q ∧ sqrtNu q lam d < Real.sqrt (d i)) ∧
      (∀ i : Fin m, waterAlloc q lam d i =
        if (i : ℕ) < kstar then Real.sqrt (d i) / sqrtNu q lam d - 1 else 0) ∧
      (∑ i : Fin m, waterAlloc q lam d i = lam) ∧
      (waterValue q lam d =
        (∑ i : Fin m, if (i : ℕ) < kstar then d i else 0) -
          (prefixSqrtSum d kstar) ^ 2 / (lam + (kstar : ℝ))) ∧
      (∀ k' : ℕ, 1 ≤ k' → k' ≤ min q m →
        (∀ i : Fin m, (i : ℕ) < k' → candidateSqrtNu lam d k' < Real.sqrt (d i)) →
        (∀ i : Fin m, k' ≤ (i : ℕ) → (i : ℕ) < q → Real.sqrt (d i) ≤ candidateSqrtNu lam d k') →
        k' = kstar) := by
  set νs := sqrtNu q lam d
  have hcand1_pos : 0 < candidateSqrtNu lam d 1 := by
    unfold candidateSqrtNu
    rw [prefixSqrtSum_one hm d]
    exact div_pos (Real.sqrt_pos.mpr hd0) (by positivity)
  have hν_pos : 0 < νs := lt_of_lt_of_le hcand1_pos (le_sqrtNu le_rfl hq lam d)
  obtain ⟨k_max, hkmax_ge1, hkmax_leq, hkmax_eq⟩ := exists_eq_sqrtNu_of_pos hν_pos
  have hkmax_sum : prefixSqrtSum d k_max = (lam + (k_max : ℝ)) * νs := by
    have hden : 0 < lam + (k_max : ℝ) := add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg _)
    unfold candidateSqrtNu at hkmax_eq
    linarith [(div_eq_iff hden.ne').1 hkmax_eq]
  let S : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m => (i : ℕ) < q ∧ νs < Real.sqrt (d i))
  have hdown : ∀ i j : Fin m, (j : ℕ) ≤ (i : ℕ) → i ∈ S → j ∈ S := by
    intro i j hji hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ j, lt_of_le_of_lt hji hi.2.1, ?_⟩
    exact lt_of_lt_of_le hi.2.2 (Real.sqrt_le_sqrt (hd (Fin.mk_le_mk.mpr hji)))
  have hiff : ∀ i : Fin m, i ∈ S ↔ (i : ℕ) < S.card := finset_downward_eq_lt_card S hdown
  have hiff_prop : ∀ i : Fin m, (i : ℕ) < S.card ↔ (i : ℕ) < q ∧ νs < Real.sqrt (d i) := by
    intro i
    rw [← hiff i, Finset.mem_filter]
    simp
  set kstar := S.card
  have hkstar_pos : 1 ≤ kstar := by
    by_contra hk0
    have hk0' : kstar = 0 := by omega
    have hS_empty : ∀ i : Fin m, (i : ℕ) < k_max → Real.sqrt (d i) ≤ νs := by
      intro i hik
      have hiq : (i : ℕ) < q := lt_of_lt_of_le hik hkmax_leq
      have hnot : ¬((i : ℕ) < kstar) := by omega
      by_contra hgt
      exact hnot ((hiff_prop i).2 ⟨hiq, lt_of_not_ge hgt⟩)
    have hle_sum : prefixSqrtSum d k_max ≤ ((min k_max m : ℕ) : ℝ) * νs := by
      unfold prefixSqrtSum
      calc
        ∑ i : Fin m, (if (i : ℕ) < k_max then Real.sqrt (d i) else 0)
          ≤ ∑ i : Fin m, (if (i : ℕ) < k_max then νs else 0) :=
            Finset.sum_le_sum fun i _ => by
              split_ifs with hik
              · exact hS_empty i hik
              · exact le_rfl
        _ = (∑ i : Fin m, if (i : ℕ) < k_max then (1 : ℝ) else 0) * νs := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        _ = ((min k_max m : ℕ) : ℝ) * νs := by rw [sum_ite_lt_one]
    have hmin_le : ((min k_max m : ℕ) : ℝ) ≤ (k_max : ℝ) := by
      exact_mod_cast min_le_left k_max m
    have hlt_sum : ((min k_max m : ℕ) : ℝ) * νs < (lam + (k_max : ℝ)) * νs := by
      have h1 : ((min k_max m : ℕ) : ℝ) * νs ≤ (k_max : ℝ) * νs :=
        mul_le_mul_of_nonneg_right hmin_le hν_pos.le
      have h2 : (k_max : ℝ) * νs < (lam + (k_max : ℝ)) * νs :=
        mul_lt_mul_of_pos_right (by linarith) hν_pos
      exact lt_of_le_of_lt h1 h2
    linarith [hkmax_sum, hle_sum, hlt_sum]
  have hkstar_m : kstar ≤ m := by
    simpa [kstar, Fintype.card_fin] using Finset.card_le_univ S
  have hkstar_q : kstar ≤ q := by
    by_contra hqk
    have hqk' : q < kstar := Nat.lt_of_not_ge hqk
    have hqm : q < m := lt_of_lt_of_le hqk' hkstar_m
    have hltq := (hiff_prop ⟨q, hqm⟩).1 hqk'
    exact Nat.lt_irrefl q hltq.1
  have hkstar_min : kstar ≤ min q m := le_min hkstar_q hkstar_m
  have hnu_eq : νs = candidateSqrtNu lam d kstar := by
    apply le_antisymm _ (le_sqrtNu hkstar_pos (hkstar_min.trans (min_le_left q m)) lam d)
    have hlk_pos : 0 < lam + (kstar : ℝ) := by positivity
    rw [candidateSqrtNu, le_div_iff₀ hlk_pos]
    rcases le_total k_max kstar with hle | hle
    · have hkmax_m : k_max ≤ m := le_trans hle hkstar_m
      have hdiff_sum :
          prefixSqrtSum d kstar - prefixSqrtSum d k_max ≥ ((kstar : ℝ) - (k_max : ℝ)) * νs := by
        have hterm : ∀ i : Fin m,
            ((if (i : ℕ) < kstar then (1 : ℝ) else 0) -
              (if (i : ℕ) < k_max then (1 : ℝ) else 0)) * νs ≤
            (if (i : ℕ) < kstar then Real.sqrt (d i) else 0) -
              (if (i : ℕ) < k_max then Real.sqrt (d i) else 0) := by
          intro i
          by_cases hi1 : (i : ℕ) < kstar <;> by_cases hi2 : (i : ℕ) < k_max
          · simp [hi1, hi2]
          · have hgt : νs < Real.sqrt (d i) := ((hiff_prop i).1 hi1).2
            simp only [hi1, hi2, ↓reduceIte]
            linarith
          · exact False.elim (hi1 (lt_of_lt_of_le hi2 hle))
          · simp [hi1, hi2]
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
        have hlhs :
            (∑ i : Fin m, ((if (i : ℕ) < kstar then (1 : ℝ) else 0) -
              (if (i : ℕ) < k_max then (1 : ℝ) else 0)) * νs) =
              ((kstar : ℝ) - (k_max : ℝ)) * νs := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib,
            sum_ite_lt_one_of_le hkstar_m, sum_ite_lt_one_of_le hkmax_m]
        have hrhs :
            (∑ i : Fin m, ((if (i : ℕ) < kstar then Real.sqrt (d i) else 0) -
              (if (i : ℕ) < k_max then Real.sqrt (d i) else 0))) =
              prefixSqrtSum d kstar - prefixSqrtSum d k_max := by
          rw [Finset.sum_sub_distrib]; rfl
        linarith
      linarith [hkmax_sum, hdiff_sum]
    · have hdiff_sum :
          prefixSqrtSum d k_max - prefixSqrtSum d kstar ≤ ((k_max : ℝ) - (kstar : ℝ)) * νs := by
        have hterm : ∀ i : Fin m,
            (if (i : ℕ) < k_max then Real.sqrt (d i) else 0) -
              (if (i : ℕ) < kstar then Real.sqrt (d i) else 0) ≤
            ((if (i : ℕ) < k_max then (1 : ℝ) else 0) -
              (if (i : ℕ) < kstar then (1 : ℝ) else 0)) * νs := by
          intro i
          by_cases hi1 : (i : ℕ) < k_max <;> by_cases hi2 : (i : ℕ) < kstar
          · simp [hi1, hi2]
          · have hiq : (i : ℕ) < q := lt_of_lt_of_le hi1 hkmax_leq
            have hle_nu : Real.sqrt (d i) ≤ νs := by
              by_contra hgt
              exact hi2 ((hiff_prop i).2 ⟨hiq, lt_of_not_ge hgt⟩)
            simp only [hi1, hi2, ↓reduceIte]
            linarith
          · exact False.elim (hi1 (lt_of_lt_of_le hi2 hle))
          · simp [hi1, hi2]
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
        have hlhs :
            (∑ i : Fin m, ((if (i : ℕ) < k_max then Real.sqrt (d i) else 0) -
              (if (i : ℕ) < kstar then Real.sqrt (d i) else 0))) =
              prefixSqrtSum d k_max - prefixSqrtSum d kstar := by
          rw [Finset.sum_sub_distrib]; rfl
        have hrhs :
            (∑ i : Fin m, ((if (i : ℕ) < k_max then (1 : ℝ) else 0) -
              (if (i : ℕ) < kstar then (1 : ℝ) else 0)) * νs) =
              (((min k_max m : ℕ) : ℝ) - (kstar : ℝ)) * νs := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib,
            sum_ite_lt_one m k_max, sum_ite_lt_one_of_le hkstar_m]
        have hmin_le : ((min k_max m : ℕ) : ℝ) ≤ (k_max : ℝ) := by
          exact_mod_cast min_le_left k_max m
        have hmul_le :
            (((min k_max m : ℕ) : ℝ) - (kstar : ℝ)) * νs ≤ ((k_max : ℝ) - (kstar : ℝ)) * νs :=
          mul_le_mul_of_nonneg_right (by linarith) hν_pos.le
        linarith
      linarith [hkmax_sum, hdiff_sum]
  have halloc_eq : ∀ i : Fin m,
      waterAlloc q lam d i = if (i : ℕ) < kstar then Real.sqrt (d i) / νs - 1 else 0 := by
    intro i
    by_cases hi : (i : ℕ) < kstar
    · have hi_prop := (hiff_prop i).1 hi
      have hgt : 0 ≤ Real.sqrt (d i) / νs - 1 := by
        have : 1 < Real.sqrt (d i) / νs := (one_lt_div hν_pos).2 hi_prop.2
        linarith
      unfold waterAlloc
      change (if (i : ℕ) < q then max (Real.sqrt (d i) / νs - 1) 0 else 0) =
        if (i : ℕ) < kstar then Real.sqrt (d i) / νs - 1 else 0
      simp only [hi_prop.1, hi, ↓reduceIte]
      exact max_eq_left hgt
    · unfold waterAlloc
      change (if (i : ℕ) < q then max (Real.sqrt (d i) / νs - 1) 0 else 0) =
        if (i : ℕ) < kstar then Real.sqrt (d i) / νs - 1 else 0
      simp only [hi, ↓reduceIte]
      split_ifs with hq_i
      · have hle : Real.sqrt (d i) ≤ νs := by
          by_contra hgt
          exact hi ((hiff_prop i).2 ⟨hq_i, lt_of_not_ge hgt⟩)
        have hdiv : Real.sqrt (d i) / νs ≤ 1 := (div_le_one hν_pos).2 hle
        exact max_eq_right (by linarith)
      · rfl
  have hkstar_sum : prefixSqrtSum d kstar = (lam + (kstar : ℝ)) * νs := by
    have hden : 0 < lam + (kstar : ℝ) := add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg _)
    unfold candidateSqrtNu at hnu_eq
    linarith [(div_eq_iff hden.ne').1 hnu_eq.symm]
  have hsum_alloc : ∑ i : Fin m, waterAlloc q lam d i = lam := by
    simp_rw [halloc_eq]
    have hsplit : ∀ i : Fin m,
        (if (i : ℕ) < kstar then Real.sqrt (d i) / νs - 1 else 0) =
          (if (i : ℕ) < kstar then Real.sqrt (d i) else 0) / νs -
            (if (i : ℕ) < kstar then (1 : ℝ) else 0) := by
      intro i; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div]
    change prefixSqrtSum d kstar / νs -
        ∑ i : Fin m, (if (i : ℕ) < kstar then (1 : ℝ) else 0) = lam
    rw [sum_ite_lt_one_of_le hkstar_m, hkstar_sum]
    have hν_ne : νs ≠ 0 := hν_pos.ne'
    field_simp
    ring
  have hval_eq :
      waterValue q lam d =
        (∑ i : Fin m, if (i : ℕ) < kstar then d i else 0) -
          (prefixSqrtSum d kstar) ^ 2 / (lam + (kstar : ℝ)) := by
    unfold waterValue
    simp_rw [halloc_eq]
    have hterm : ∀ i : Fin m,
        d i * f (if (i : ℕ) < kstar then Real.sqrt (d i) / νs - 1 else 0) =
          (if (i : ℕ) < kstar then d i else 0) -
            νs * (if (i : ℕ) < kstar then Real.sqrt (d i) else 0) := by
      intro i
      by_cases hi : (i : ℕ) < kstar
      · have hsqrt_pos : 0 < Real.sqrt (d i) :=
          lt_trans hν_pos ((hiff_prop i).1 hi).2
        set a := Real.sqrt (d i)
        have ha : d i = a ^ 2 := (Real.sq_sqrt (hd_nonneg i)).symm
        have ha_ne : a ≠ 0 := hsqrt_pos.ne'
        have hν_ne : νs ≠ 0 := hν_pos.ne'
        simp only [hi, ↓reduceIte, f]
        change d i * ((a / νs - 1) / (1 + (a / νs - 1))) = d i - νs * a
        have h1 : 1 + (a / νs - 1) = a / νs := by ring
        rw [h1, ha]
        field_simp
      · simp [hi]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i : Fin m, if (i : ℕ) < kstar then d i else 0) -
        νs * prefixSqrtSum d kstar =
      (∑ i : Fin m, if (i : ℕ) < kstar then d i else 0) -
        (prefixSqrtSum d kstar) ^ 2 / (lam + (kstar : ℝ))
    rw [hnu_eq]
    unfold candidateSqrtNu
    ring
  refine ⟨kstar, hkstar_pos, hkstar_min, hnu_eq, hiff_prop, halloc_eq, hsum_alloc, hval_eq, ?_⟩
  intro k' hk'1 hk'min hlt_k' hge_k'
  have hk'q : k' ≤ q := hk'min.trans (min_le_left q m)
  have hk'm : k' ≤ m := hk'min.trans (min_le_right q m)
  set ν' := candidateSqrtNu lam d k'
  have hν'_nonneg : 0 ≤ ν' := candidateSqrtNu_nonneg hlam.le d k'
  have hk'_sum : prefixSqrtSum d k' = (lam + (k' : ℝ)) * ν' := by
    have hden : 0 < lam + (k' : ℝ) := add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg _)
    dsimp only [ν', candidateSqrtNu]
    field_simp
  have hν_le_ν' : νs ≤ ν' := by
    rcases le_total k_max k' with hle | hle
    · have hkmax_m : k_max ≤ m := le_trans hle hk'm
      have hdiff :
          ((k' : ℝ) - (k_max : ℝ)) * ν' ≤ prefixSqrtSum d k' - prefixSqrtSum d k_max := by
        have hterm : ∀ i : Fin m,
            ((if (i : ℕ) < k' then (1 : ℝ) else 0) -
              (if (i : ℕ) < k_max then (1 : ℝ) else 0)) * ν' ≤
            (if (i : ℕ) < k' then Real.sqrt (d i) else 0) -
              (if (i : ℕ) < k_max then Real.sqrt (d i) else 0) := by
          intro i
          by_cases hi1 : (i : ℕ) < k' <;> by_cases hi2 : (i : ℕ) < k_max
          · simp [hi1, hi2]
          · have hgt : ν' < Real.sqrt (d i) := hlt_k' i hi1
            simp only [hi1, hi2, ↓reduceIte]
            linarith
          · exact False.elim (hi1 (lt_of_lt_of_le hi2 hle))
          · simp [hi1, hi2]
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
        have hlhs :
            (∑ i : Fin m, ((if (i : ℕ) < k' then (1 : ℝ) else 0) -
              (if (i : ℕ) < k_max then (1 : ℝ) else 0)) * ν') =
              ((k' : ℝ) - (k_max : ℝ)) * ν' := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib,
            sum_ite_lt_one_of_le hk'm, sum_ite_lt_one_of_le hkmax_m]
        have hrhs :
            (∑ i : Fin m, ((if (i : ℕ) < k' then Real.sqrt (d i) else 0) -
              (if (i : ℕ) < k_max then Real.sqrt (d i) else 0))) =
              prefixSqrtSum d k' - prefixSqrtSum d k_max := by
          rw [Finset.sum_sub_distrib]; rfl
        linarith
      have hmul_le : (lam + (k_max : ℝ)) * νs ≤ (lam + (k_max : ℝ)) * ν' := by
        linarith [hkmax_sum, hk'_sum, hdiff]
      have hden : 0 < lam + (k_max : ℝ) := add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_left hmul_le hden
    · have hdiff :
          prefixSqrtSum d k_max - prefixSqrtSum d k' ≤ ((k_max : ℝ) - (k' : ℝ)) * ν' := by
        have hterm : ∀ i : Fin m,
            (if (i : ℕ) < k_max then Real.sqrt (d i) else 0) -
              (if (i : ℕ) < k' then Real.sqrt (d i) else 0) ≤
            ((if (i : ℕ) < k_max then (1 : ℝ) else 0) -
              (if (i : ℕ) < k' then (1 : ℝ) else 0)) * ν' := by
          intro i
          by_cases hi1 : (i : ℕ) < k_max <;> by_cases hi2 : (i : ℕ) < k'
          · simp [hi1, hi2]
          · have hiq : (i : ℕ) < q := lt_of_lt_of_le hi1 hkmax_leq
            have hle_nu : Real.sqrt (d i) ≤ ν' := hge_k' i (Nat.le_of_not_lt hi2) hiq
            simp only [hi1, hi2, ↓reduceIte]
            linarith
          · exact False.elim (hi1 (lt_of_lt_of_le hi2 hle))
          · simp [hi1, hi2]
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
        have hlhs :
            (∑ i : Fin m, ((if (i : ℕ) < k_max then Real.sqrt (d i) else 0) -
              (if (i : ℕ) < k' then Real.sqrt (d i) else 0))) =
              prefixSqrtSum d k_max - prefixSqrtSum d k' := by
          rw [Finset.sum_sub_distrib]; rfl
        have hrhs :
            (∑ i : Fin m, ((if (i : ℕ) < k_max then (1 : ℝ) else 0) -
              (if (i : ℕ) < k' then (1 : ℝ) else 0)) * ν') =
              (((min k_max m : ℕ) : ℝ) - (k' : ℝ)) * ν' := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib,
            sum_ite_lt_one m k_max, sum_ite_lt_one_of_le hk'm]
        have hmin_le : ((min k_max m : ℕ) : ℝ) ≤ (k_max : ℝ) := by
          exact_mod_cast min_le_left k_max m
        have hmul_le :
            (((min k_max m : ℕ) : ℝ) - (k' : ℝ)) * ν' ≤ ((k_max : ℝ) - (k' : ℝ)) * ν' :=
          mul_le_mul_of_nonneg_right (by linarith) hν'_nonneg
        linarith
      have hmul_le : (lam + (k_max : ℝ)) * νs ≤ (lam + (k_max : ℝ)) * ν' := by
        linarith [hkmax_sum, hk'_sum, hdiff]
      have hden : 0 < lam + (k_max : ℝ) := add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_left hmul_le hden
  have hν'_eq : ν' = νs := le_antisymm (le_sqrtNu hk'1 hk'q lam d) hν_le_ν'
  have hiff_k' : ∀ i : Fin m, (i : ℕ) < k' ↔ (i : ℕ) < kstar := by
    intro i
    rw [hiff_prop i]
    constructor
    · intro hik
      exact ⟨lt_of_lt_of_le hik hk'q, by rw [← hν'_eq]; exact hlt_k' i hik⟩
    · rintro ⟨hiq, hgt⟩
      by_contra hnot
      have hle : Real.sqrt (d i) ≤ ν' := hge_k' i (Nat.le_of_not_lt hnot) hiq
      rw [hν'_eq] at hle
      linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hltm : k' < m := lt_of_lt_of_le hlt hkstar_m
    have hi := (hiff_k' ⟨k', hltm⟩).2 hlt
    exact Nat.lt_irrefl k' hi
  · have hgtm : kstar < m := lt_of_lt_of_le hgt hk'm
    have hi := (hiff_k' ⟨kstar, hgtm⟩).1 hgt
    exact Nat.lt_irrefl kstar hi

/-- Complete water-filling closed-form theorem covering `d₀ = 0` and `d₀ > 0` (reusable
across M3, M4, and M5). -/
theorem waterValue_eq_closed_form {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    {lam : ℝ} (hlam : 0 < lam) {d : Fin m → ℝ}
    (hd : Antitone d) (hd_nonneg : ∀ i, 0 ≤ d i) :
    (d ⟨0, hm⟩ = 0 →
      sqrtNu q lam d = 0 ∧
      (∀ i : Fin m, waterAlloc q lam d i = 0) ∧
      waterValue q lam d = 0) ∧
    (0 < d ⟨0, hm⟩ →
      ∃ kstar : ℕ, 1 ≤ kstar ∧ kstar ≤ min q m ∧
        sqrtNu q lam d = candidateSqrtNu lam d kstar ∧
        (∀ i : Fin m, (i : ℕ) < kstar ↔ (i : ℕ) < q ∧ sqrtNu q lam d < Real.sqrt (d i)) ∧
        (∑ i : Fin m, waterAlloc q lam d i = lam) ∧
        waterValue q lam d =
          (∑ i : Fin m, if (i : ℕ) < kstar then d i else 0) -
            (prefixSqrtSum d kstar) ^ 2 / (lam + (kstar : ℝ))) := by
  constructor
  · intro hd0
    have hle0 : ∀ j : Fin m, d j ≤ 0 := fun j => by
      have h := hd (show (⟨0, hm⟩ : Fin m) ≤ j from Fin.mk_le_mk.mpr (Nat.zero_le (j : ℕ)))
      linarith
    have hsqrt0 : ∀ j : Fin m, Real.sqrt (d j) = 0 := fun j =>
      Real.sqrt_eq_zero_of_nonpos (hle0 j)
    have hnu0 : sqrtNu q lam d = 0 := by
      apply le_antisymm _ (sqrtNu_nonneg q lam d)
      rw [sqrtNu_le_iff le_rfl]
      intro k _ _
      have hp0 : prefixSqrtSum d k = 0 := by
        unfold prefixSqrtSum
        exact Finset.sum_eq_zero fun j _ => by split_ifs <;> simp [hsqrt0 j]
      simp [candidateSqrtNu, hp0]
    exact ⟨hnu0, fun i => waterAlloc_zero_eig0 hm q lam hd hd0 i, waterValue_zero_eig0 hm q lam hd hd0⟩
  · intro hd0
    obtain ⟨kstar, hk1, hkmin, hnu, hiff, _, hsum, hval, _⟩ :=
      waterValue_closed_form_of_pos hm hq hlam hd hd_nonneg hd0
    exact ⟨kstar, hk1, hkmin, hnu, hiff, hsum, hval⟩

/-- Optimality of `waterAlloc` over all nonnegative rank-`q`-truncated allocations with total
mass at most `lam` (reusable across M3 and M5). -/
theorem waterAlloc_optimal {m : ℕ} (q : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    {d : Fin m → ℝ} (hd : Antitone d) (hd_nonneg : ∀ i, 0 ≤ d i)
    {s : Fin m → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i)
    (hs_sum : ∑ i : Fin m, s i ≤ lam)
    (hs_trunc : ∀ i : Fin m, q ≤ (i : ℕ) → s i = 0) :
    ∑ i : Fin m, d i * f (s i) ≤ waterValue q lam d := by
  by_cases hm : m = 0
  · subst hm; simp [waterValue]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    by_cases hq : q = 0
    · subst hq
      have hlhs0 : ∑ i : Fin m, d i * f (s i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hs_trunc i (Nat.zero_le _), f_zero, mul_zero]
      have hrhs0 : waterValue 0 lam d = 0 := by
        unfold waterValue
        exact Finset.sum_eq_zero fun i _ => by
          rw [waterAlloc_eq_zero_of_ge (Nat.zero_le _), f_zero, mul_zero]
      rw [hlhs0, hrhs0]
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
      rcases eq_or_lt_of_le hlam with rfl | hlam_pos
      · have hs0 : ∀ i : Fin m, s i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs_nonneg j)).1
            (le_antisymm hs_sum (Finset.sum_nonneg fun j _ => hs_nonneg j)) i (Finset.mem_univ i)
        have hlhs0 : ∑ i : Fin m, d i * f (s i) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hs0 i, f_zero, mul_zero]
        rw [hlhs0, waterValue_zero_lam q hd]
      · rcases eq_or_lt_of_le (hd_nonneg ⟨0, hm1⟩) with hd0_eq | hd0_pos
        · have hd0 : d ⟨0, hm1⟩ = 0 := hd0_eq.symm
          have hdi0 : ∀ i : Fin m, d i = 0 := fun i =>
            le_antisymm (by
              have h := hd (show (⟨0, hm1⟩ : Fin m) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
              linarith) (hd_nonneg i)
          have hlhs0 : ∑ i : Fin m, d i * f (s i) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hdi0 i, zero_mul]
          rw [hlhs0, waterValue_zero_eig0 hm1 q lam hd hd0]
        · obtain ⟨kstar, _, _, _, hiff, halloc_eq, hsum_w, _, _⟩ :=
            waterValue_closed_form_of_pos hm1 hq1 hlam_pos hd hd_nonneg hd0_pos
          set νs := sqrtNu q lam d
          have hν_pos : 0 < νs := by
            have hcand1 : 0 < candidateSqrtNu lam d 1 := by
              unfold candidateSqrtNu
              rw [prefixSqrtSum_one hm1 d]
              exact div_pos (Real.sqrt_pos.mpr hd0_pos) (by positivity)
            exact lt_of_lt_of_le hcand1 (le_sqrtNu le_rfl hq1 lam d)
          set w := waterAlloc q lam d
          have hterm : ∀ i : Fin m, d i * f (s i) ≤ d i * f (w i) + νs ^ 2 * (s i - w i) := by
            intro i
            by_cases hiq : q ≤ (i : ℕ)
            · have hsi0 : s i = 0 := hs_trunc i hiq
              have hwi0 : w i = 0 := waterAlloc_eq_zero_of_ge hiq
              simp [hsi0, hwi0]
            · have hiq' : (i : ℕ) < q := Nat.lt_of_not_ge hiq
              by_cases hik : (i : ℕ) < kstar
              · have hact : νs < Real.sqrt (d i) := ((hiff i).1 hik).2
                have hwi_eq : w i = Real.sqrt (d i) / νs - 1 := by
                  simp only [w, halloc_eq i, hik, ↓reduceIte]
                have htan := mul_le_mul_of_nonneg_left
                  (f_le_tangent (hs_nonneg i) (waterAlloc_nonneg q lam d i)) (hd_nonneg i)
                have h1wi : 1 + w i = Real.sqrt (d i) / νs := by rw [hwi_eq]; ring
                have hsqrt_ne : Real.sqrt (d i) ≠ 0 := (lt_trans hν_pos hact).ne'
                have hν_ne : νs ≠ 0 := hν_pos.ne'
                have hslope : d i * (1 / (1 + w i) ^ 2) = νs ^ 2 := by
                  rw [h1wi]
                  field_simp
                  rw [Real.sq_sqrt (hd_nonneg i)]
                calc
                  d i * f (s i)
                    ≤ d i * (f (w i) + (1 / (1 + w i) ^ 2) * (s i - w i)) := htan
                  _ = d i * f (w i) + (d i * (1 / (1 + w i) ^ 2)) * (s i - w i) := by ring
                  _ = d i * f (w i) + νs ^ 2 * (s i - w i) := by rw [hslope]
              · have hwi0 : w i = 0 := by
                  simp only [w, halloc_eq i, hik, ↓reduceIte]
                have hle_sqrt : Real.sqrt (d i) ≤ νs := by
                  by_contra hgt
                  exact hik ((hiff i).2 ⟨hiq', lt_of_not_ge hgt⟩)
                have hdi_le : d i ≤ νs ^ 2 := by
                  calc
                    d i = (Real.sqrt (d i)) ^ 2 := (Real.sq_sqrt (hd_nonneg i)).symm
                    _ ≤ νs ^ 2 := by
                      nlinarith [Real.sqrt_nonneg (d i), hle_sqrt, hν_pos]
                have htan := f_le_tangent (hs_nonneg i) le_rfl
                have hfs : f (s i) ≤ s i := by simpa using htan
                have h1 : d i * f (s i) ≤ d i * s i :=
                  mul_le_mul_of_nonneg_left hfs (hd_nonneg i)
                have h2 : d i * s i ≤ νs ^ 2 * s i :=
                  mul_le_mul_of_nonneg_right hdi_le (hs_nonneg i)
                have h3 : d i * f (w i) + νs ^ 2 * (s i - w i) = νs ^ 2 * s i := by
                  simp [hwi0]
                linarith
          have hsum_ineq :
              (∑ i : Fin m, d i * f (s i)) ≤
                (∑ i : Fin m, d i * f (w i)) + νs ^ 2 * ((∑ i : Fin m, s i) - (∑ i : Fin m, w i)) := by
            calc
              ∑ i : Fin m, d i * f (s i)
                ≤ ∑ i : Fin m, (d i * f (w i) + νs ^ 2 * (s i - w i)) :=
                  Finset.sum_le_sum fun i _ => hterm i
              _ = (∑ i : Fin m, d i * f (w i)) + νs ^ 2 * ((∑ i : Fin m, s i) - (∑ i : Fin m, w i)) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          have hw_val : ∑ i : Fin m, d i * f (w i) = waterValue q lam d := rfl
          have hrem_nonpos : νs ^ 2 * ((∑ i : Fin m, s i) - (∑ i : Fin m, w i)) ≤ 0 := by
            rw [hsum_w]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg νs) (sub_nonpos.mpr hs_sum)
          linarith [hsum_ineq, hw_val, hrem_nonpos]

/-! ## Section 11: Upper Bound & Theorem 2 (`truncated_water_max_attained`) -/

/-- General rank-`q`, trace-`lam` upper bound on `matGain H G` for any PSD `H, G`. -/
theorem truncated_water_upper_bound {m : ℕ} (q : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    {H G : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosSemidef) (hG : G.PosSemidef)
    (hTr : G.trace ≤ lam) (hRk : G.rank ≤ q) :
    matGain H G ≤ waterValue q lam (eigs H) := by
  let B := (sortedU H hH.isHermitian)ᵀ * sortedU G hG.isHermitian
  have hBortho := ortho_mul_is_ortho
    (sortedU_transpose_mul_self H hH.isHermitian) (sortedU_mul_transpose_self H hH.isHermitian)
    (sortedU_transpose_mul_self G hG.isHermitian) (sortedU_mul_transpose_self G hG.isHermitian)
  obtain ⟨hw0, hw_row, hw_col⟩ := ortho_sq_doubly_stochastic hBortho.1 hBortho.2
  have hanti_fg : Antitone (fun j => f (eigs G j)) := fun i j hij =>
    f_mono_nonneg (eigs_nonneg hG j) (eigs_antitone G hij)
  have hmat : matGain H G ≤ ∑ i : Fin m, eigs H i * f (eigs G i) := by
    rw [matGain_spectral_formula hH.isHermitian hG]
    exact abel_rearrangement_doubly_stochastic (eigs_antitone H) hanti_fg hw0 hw_row hw_col
  have hopt : ∑ i : Fin m, eigs H i * f (eigs G i) ≤ waterValue q lam (eigs H) :=
    waterAlloc_optimal q hlam (eigs_antitone H) (eigs_nonneg hH) (eigs_nonneg hG)
      (by rw [← trace_eq_sum_eigs G]; exact hTr)
      (fun i hi => eigs_eq_zero_of_rank_le hG hRk hi)
  exact hmat.trans hopt

/-- **Theorem 2 (`truncated_water_max_attained`)**: Upper bound for arbitrary `lam ≥ 0`
(rank `≤ min K m`, trace `≤ lam`) and `feasibleGram m K σ G`, plus exact attainment of
`waterValue (min K m) ((K : ℝ) / σ ^ 2) (eigs H)` by a column-norm-bounded `m × K` matrix `A`. -/
theorem truncated_water_max_attained {m K : ℕ} (hK : 1 ≤ K)
    {σ : ℝ} (hσ : 0 < σ) (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.PosSemidef) :
    (∀ (lam : ℝ), 0 ≤ lam → ∀ G : Matrix (Fin m) (Fin m) ℝ,
      G.PosSemidef → G.trace ≤ lam → G.rank ≤ min K m →
      matGain H G ≤ waterValue (min K m) lam (eigs H)) ∧
    (∀ G : Matrix (Fin m) (Fin m) ℝ,
      feasibleGram m K σ G →
      matGain H G ≤ waterValue (min K m) ((K : ℝ) / σ ^ 2) (eigs H)) ∧
    (∃ A : Matrix (Fin m) (Fin K) ℝ,
      (∀ t : Fin K, ∑ i : Fin m, (A i t) ^ 2 ≤ 1) ∧
      matGain H ((1 / σ ^ 2) • (A * Aᵀ)) =
        waterValue (min K m) ((K : ℝ) / σ ^ 2) (eigs H)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam hlam G hG hTr hRk
    exact truncated_water_upper_bound (min K m) hlam hH hG hTr hRk
  · intro G hFG
    exact truncated_water_upper_bound (min K m) (by positivity) hH hFG.1 hFG.2.1 hFG.2.2
  · set lam : ℝ := (K : ℝ) / σ ^ 2
    set q : ℕ := min K m
    set U := sortedU H hH.isHermitian
    set s := waterAlloc q lam (eigs H)
    have hlam : 0 ≤ lam := by positivity
    have hpad := realizable_of_spectral_pad hK hσ
      (sortedU_transpose_mul_self H hH.isHermitian)
      (waterAlloc_nonneg q lam (eigs H))
      (fun i hi => waterAlloc_eq_zero_of_ge hi)
      (waterAlloc_sum_le q hlam (eigs_antitone H))
    refine ⟨specPadA (K := K) σ U s, hpad.1, ?_⟩
    rw [matGain_eq_sum_of_same_basis
      (sortedU_transpose_mul_self H hH.isHermitian)
      (sortedU_mul_transpose_self H hH.isHermitian)
      (sortedU_spectral H hH.isHermitian)
      hpad.2
      (waterAlloc_nonneg q lam (eigs H))]
    rfl

#print axioms Stage7.RankTraceBatch.truncated_water_max_attained

/-! ## Section 12: Weyl 1-Lipschitz Continuity & Borel Measurability of `eigs` (M4 Step 1) -/

private theorem linearIndependent_cols_of_ortho {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hUtU : Uᵀ * U = 1) :
    LinearIndependent ℝ (fun r : Fin m => U.col r) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  have hdot : (∑ a : Fin m, U a s * (∑ r : Fin m, g r • U.col r) a) = 0 := by
    rw [hg]
    simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply',
    Finset.mul_sum] at hdot
  rw [Finset.sum_comm] at hdot
  have hterm : ∀ r : Fin m, (∑ a : Fin m, U a s * (g r * U a r)) = if s = r then g r else 0 := by
    intro r
    have h_entry := congr_fun (congr_fun hUtU s) r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h_entry
    calc
      (∑ a : Fin m, U a s * (g r * U a r))
        = g r * ∑ a : Fin m, U a s * U a r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = g r * (if s = r then 1 else 0) := by rw [h_entry]
      _ = if s = r then g r else 0 := by split_ifs <;> ring
  simp_rw [hterm] at hdot
  simpa using hdot

private theorem rayleigh_spectral_eq {m : ℕ} {H U : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ}
    (hH : H = U * Matrix.diagonal d * Uᵀ) (x : Fin m → ℝ) :
    x ⬝ᵥ (H *ᵥ x) = ∑ r : Fin m, d r * (Uᵀ *ᵥ x) r ^ 2 := by
  have hxv : x ᵥ* U = Uᵀ *ᵥ x := by
    ext r
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [hH, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hxv]
  simp only [dotProduct, mulVec_diagonal, sq]
  refine Finset.sum_congr rfl fun r _ => by ring

private theorem eigs_sub_le_of_isHermitian {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin m) :
    eigs A k - eigs B k ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j - B i j| := by
  set U₁ := sortedU A hA
  set U₂ := sortedU B hB
  set d₁ := eigs A
  set d₂ := eigs B
  let f₁ : Fin (k.1 + 1) → (Fin m → ℝ) :=
    fun j => U₁.col ⟨j.1, lt_of_lt_of_le j.isLt k.isLt⟩
  let f₂ : Fin (m - k.1) → (Fin m → ℝ) :=
    fun j => U₂.col ⟨k.1 + j.1, by omega⟩
  let U₁_sub : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range f₁)
  let W₂_sub : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range f₂)
  have hf₁_li : LinearIndependent ℝ f₁ :=
    (linearIndependent_cols_of_ortho (sortedU_transpose_mul_self A hA)).comp
      (fun j : Fin (k.1 + 1) => (⟨j.1, lt_of_lt_of_le j.isLt k.isLt⟩ : Fin m))
      (fun a b hab => Fin.ext (congrArg (@Fin.val m) hab))
  have hf₂_li : LinearIndependent ℝ f₂ :=
    (linearIndependent_cols_of_ortho (sortedU_transpose_mul_self B hB)).comp
      (fun j : Fin (m - k.1) => (⟨k.1 + j.1, by omega⟩ : Fin m))
      (fun a b hab => Fin.ext (by have h := congrArg (@Fin.val m) hab; dsimp at h; omega))
  have hfr₁ : Module.finrank ℝ ↥U₁_sub = k.1 + 1 := by
    rw [finrank_span_eq_card hf₁_li, Fintype.card_fin]
  have hfr₂ : Module.finrank ℝ ↥W₂_sub = m - k.1 := by
    rw [finrank_span_eq_card hf₂_li, Fintype.card_fin]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U₁_sub W₂_sub
  have hsup : Module.finrank ℝ ↥(U₁_sub ⊔ W₂_sub) ≤ m := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U₁_sub ⊔ W₂_sub)
  have hinf : 1 ≤ Module.finrank ℝ ↥(U₁_sub ⊓ W₂_sub) := by
    have hk_le : k.1 ≤ m := k.isLt.le
    omega
  have hne_bot : U₁_sub ⊓ W₂_sub ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf
    omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hxx_pos : 0 < x ⬝ᵥ x := by
    have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro h0
    exact hx_ne (dotProduct_self_eq_zero.mp h0)
  set nrm : ℝ := Real.sqrt (x ⬝ᵥ x)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hxx_pos
  set y : Fin m → ℝ := nrm⁻¹ • x
  have hy_mem : y ∈ U₁_sub ⊓ W₂_sub := Submodule.smul_mem _ _ hx_mem
  have hy₁ : y ∈ U₁_sub := (Submodule.mem_inf.mp hy_mem).1
  have hy₂ : y ∈ W₂_sub := (Submodule.mem_inf.mp hy_mem).2
  have hy_dot : y ⬝ᵥ y = 1 := by
    simp only [y, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq : nrm ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hxx_pos.le
    have hnrm_ne : nrm ≠ 0 := hnrm_pos.ne'
    calc
      nrm⁻¹ * (nrm⁻¹ * (x ⬝ᵥ x)) = (nrm⁻¹ * nrm⁻¹) * nrm ^ 2 := by rw [hsq]; ring
      _ = 1 := by field_simp
  have horth₁ : ∀ r : Fin m, k.1 < r.1 → (U₁ᵀ *ᵥ y) r = 0 := by
    intro r hr
    have hcol_dot : (U₁ᵀ *ᵥ y) r = U₁.col r ⬝ᵥ y := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hcol_dot]
    have hspan_dot : ∀ z ∈ U₁_sub, U₁.col r ⬝ᵥ z = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz' =>
        obtain ⟨j, rfl⟩ := hz'
        have hne : r ≠ ⟨j.1, lt_of_lt_of_le j.isLt k.isLt⟩ := by
          intro heq
          have hv := congrArg (@Fin.val m) heq
          dsimp at hv
          omega
        have h_entry := congr_fun (congr_fun (sortedU_transpose_mul_self A hA) r)
          ⟨j.1, lt_of_lt_of_le j.isLt k.isLt⟩
        simpa [f₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply', dotProduct,
          Matrix.one_apply, hne] using h_entry
      | zero => simp
      | add u v _ _ hu hv => simp [dotProduct_add, hu, hv]
      | smul c u _ hu => simp [dotProduct_smul, hu]
    exact hspan_dot y hy₁
  have horth₂ : ∀ r : Fin m, r.1 < k.1 → (U₂ᵀ *ᵥ y) r = 0 := by
    intro r hr
    have hcol_dot : (U₂ᵀ *ᵥ y) r = U₂.col r ⬝ᵥ y := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hcol_dot]
    have hspan_dot : ∀ z ∈ W₂_sub, U₂.col r ⬝ᵥ z = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz' =>
        obtain ⟨j, rfl⟩ := hz'
        have hne : r ≠ ⟨k.1 + j.1, by omega⟩ := by
          intro heq
          have hv := congrArg (@Fin.val m) heq
          dsimp at hv
          omega
        have h_entry := congr_fun (congr_fun (sortedU_transpose_mul_self B hB) r)
          ⟨k.1 + j.1, by omega⟩
        simpa [f₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply', dotProduct,
          Matrix.one_apply, hne] using h_entry
      | zero => simp
      | add u v _ _ hu hv => simp [dotProduct_add, hu, hv]
      | smul c u _ hu => simp [dotProduct_smul, hu]
    exact hspan_dot y hy₂
  have hrayA : d₁ k ≤ y ⬝ᵥ (A *ᵥ y) := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) =
        U₁ * Matrix.diagonal (fun _ => (1 : ℝ)) * U₁ᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, sortedU_mul_transpose_self A hA]
    have hy1_sum : y ⬝ᵥ y = ∑ r : Fin m, (U₁ᵀ *ᵥ y) r ^ 2 := by
      simpa [Matrix.one_mulVec] using rayleigh_spectral_eq h1 y
    rw [rayleigh_spectral_eq (sortedU_spectral A hA) y]
    calc
      d₁ k = d₁ k * (y ⬝ᵥ y) := by rw [hy_dot, mul_one]
      _ = ∑ r : Fin m, d₁ k * (U₁ᵀ *ᵥ y) r ^ 2 := by
            rw [hy1_sum, Finset.mul_sum]
      _ ≤ ∑ r : Fin m, d₁ r * (U₁ᵀ *ᵥ y) r ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hr : r.1 ≤ k.1
            · exact mul_le_mul_of_nonneg_right
                (eigs_antitone A (Fin.mk_le_mk.mpr hr)) (sq_nonneg _)
            · have hrk : k.1 < r.1 := Nat.lt_of_not_ge hr
              simp [horth₁ r hrk]
  have hrayB : y ⬝ᵥ (B *ᵥ y) ≤ d₂ k := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) =
        U₂ * Matrix.diagonal (fun _ => (1 : ℝ)) * U₂ᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, sortedU_mul_transpose_self B hB]
    have hy2_sum : y ⬝ᵥ y = ∑ r : Fin m, (U₂ᵀ *ᵥ y) r ^ 2 := by
      simpa [Matrix.one_mulVec] using rayleigh_spectral_eq h1 y
    rw [rayleigh_spectral_eq (sortedU_spectral B hB) y]
    calc
      ∑ r : Fin m, d₂ r * (U₂ᵀ *ᵥ y) r ^ 2
        ≤ ∑ r : Fin m, d₂ k * (U₂ᵀ *ᵥ y) r ^ 2 := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hr : r.1 < k.1
            · simp [horth₂ r hr]
            · have hkr : k.1 ≤ r.1 := Nat.le_of_not_lt hr
              exact mul_le_mul_of_nonneg_right
                (eigs_antitone B (Fin.mk_le_mk.mpr hkr)) (sq_nonneg _)
      _ = d₂ k * (y ⬝ᵥ y) := by
            rw [hy2_sum, Finset.mul_sum]
      _ = d₂ k := by rw [hy_dot, mul_one]
  have hy_abs : ∀ i : Fin m, |y i| ≤ 1 := by
    intro i
    have hsq_le : y i ^ 2 ≤ ∑ r : Fin m, y r ^ 2 :=
      Finset.single_le_sum (fun r _ => sq_nonneg (y r)) (Finset.mem_univ i)
    have hsum_sq : ∑ r : Fin m, y r ^ 2 = 1 := by
      simpa [dotProduct, sq] using hy_dot
    rw [hsum_sq] at hsq_le
    nlinarith [abs_nonneg (y i), sq_abs (y i)]
  have hdiff_eq : y ⬝ᵥ (A *ᵥ y) - y ⬝ᵥ (B *ᵥ y) =
      ∑ i : Fin m, ∑ j : Fin m, y i * (A i j - B i j) * y j := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc
    eigs A k - eigs B k ≤ y ⬝ᵥ (A *ᵥ y) - y ⬝ᵥ (B *ᵥ y) := sub_le_sub hrayA hrayB
    _ = ∑ i : Fin m, ∑ j : Fin m, y i * (A i j - B i j) * y j := hdiff_eq
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j - B i j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          calc
            y i * (A i j - B i j) * y j
              ≤ |y i * (A i j - B i j) * y j| := le_abs_self _
            _ = |y i| * |A i j - B i j| * |y j| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * |A i j - B i j| * 1 := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_right (hy_abs i) (abs_nonneg _))
                    (hy_abs j) (abs_nonneg _) (by positivity)
            _ = |A i j - B i j| := by ring

private theorem eigs_symPart_eq {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    eigs (symPart H) = eigs H := by
  unfold eigs
  rw [eigenvalues₀_congr (isHermitian_symPart (symPart H)) (isHermitian_symPart H)
    (symPart_eq_self_of_isHermitian (isHermitian_symPart H))]

private theorem sum_abs_symPart_sub_le {m : ℕ} (H₁ H₂ : Matrix (Fin m) (Fin m) ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, |symPart H₁ i j - symPart H₂ i j| ≤
      ∑ i : Fin m, ∑ j : Fin m, |H₁ i j - H₂ i j| := by
  have hterm : ∀ i j : Fin m,
      |symPart H₁ i j - symPart H₂ i j| ≤
        (1 / 2 : ℝ) * |H₁ i j - H₂ i j| + (1 / 2 : ℝ) * |H₁ j i - H₂ j i| := by
    intro i j
    have heq : symPart H₁ i j - symPart H₂ i j =
        (1 / 2 : ℝ) * ((H₁ i j - H₂ i j) + (H₁ j i - H₂ j i)) := by
      simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc
      (1 / 2 : ℝ) * |(H₁ i j - H₂ i j) + (H₁ j i - H₂ j i)|
        ≤ (1 / 2 : ℝ) * (|H₁ i j - H₂ i j| + |H₁ j i - H₂ j i|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ = (1 / 2 : ℝ) * |H₁ i j - H₂ i j| + (1 / 2 : ℝ) * |H₁ j i - H₂ j i| := by ring
  calc
    ∑ i : Fin m, ∑ j : Fin m, |symPart H₁ i j - symPart H₂ i j|
      ≤ ∑ i : Fin m, ∑ j : Fin m,
          ((1 / 2 : ℝ) * |H₁ i j - H₂ i j| + (1 / 2 : ℝ) * |H₁ j i - H₂ j i|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, |H₁ i j - H₂ i j|) +
          (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, |H₁ j i - H₂ j i|) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i : Fin m, ∑ j : Fin m, |H₁ i j - H₂ i j| := by
        have hcomm :
            (∑ i : Fin m, ∑ j : Fin m, |H₁ j i - H₂ j i|) =
              ∑ i : Fin m, ∑ j : Fin m, |H₁ i j - H₂ i j| :=
          Finset.sum_comm
        rw [hcomm]
        ring

/-- **Weyl 1-Lipschitz inequality** for sorted eigenvalues `eigs` in matrix `ℓ₁` norm. -/
theorem eigs_lipschitz {m : ℕ} (H₁ H₂ : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) :
    |eigs H₁ k - eigs H₂ k| ≤ ∑ i : Fin m, ∑ j : Fin m, |H₁ i j - H₂ i j| := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 := eigs_sub_le_of_isHermitian (isHermitian_symPart H₁) (isHermitian_symPart H₂) k
    rw [eigs_symPart_eq H₁, eigs_symPart_eq H₂] at h1
    exact h1.trans (sum_abs_symPart_sub_le H₁ H₂)
  · have h2 := eigs_sub_le_of_isHermitian (isHermitian_symPart H₂) (isHermitian_symPart H₁) k
    rw [eigs_symPart_eq H₁, eigs_symPart_eq H₂] at h2
    have hcomm :
        (∑ i : Fin m, ∑ j : Fin m, |H₂ i j - H₁ i j|) =
          ∑ i : Fin m, ∑ j : Fin m, |H₁ i j - H₂ i j| := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
    exact h2.trans ((sum_abs_symPart_sub_le H₂ H₁).trans_eq hcomm)

/-- Continuity of each sorted eigenvalue `eigs · k` on `Matrix (Fin m) (Fin m) ℝ`. -/
theorem continuous_eigs {m : ℕ} (k : Fin m) :
    Continuous (fun H : Matrix (Fin m) (Fin m) ℝ => eigs H k) := by
  rw [Metric.continuous_iff']
  intro H₀ ε hε
  let g : Matrix (Fin m) (Fin m) ℝ → ℝ :=
    fun H => ∑ i : Fin m, ∑ j : Fin m, |H i j - H₀ i j|
  have hg_cont : Continuous g := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact Real.uniformContinuous_abs.continuous.comp
      ((continuous_id.matrix_elem i j).sub continuous_const)
  have hg0 : g H₀ ∈ Set.Iio ε := by
    simpa [g] using hε
  have hmem : g ⁻¹' Set.Iio ε ∈ nhds H₀ :=
    hg_cont.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hg0)
  filter_upwards [hmem] with H hH
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (eigs_lipschitz H H₀ k) hH

/-- Borel measurability of each sorted eigenvalue coordinate `eigs · k`. -/
theorem measurable_eigs_apply {m : ℕ} (k : Fin m) :
    Measurable (fun H : Matrix (Fin m) (Fin m) ℝ => eigs H k) :=
  (continuous_eigs k).measurable

/-- Borel measurability of `eigs : Matrix (Fin m) (Fin m) ℝ → Fin m → ℝ`. -/
theorem measurable_eigs {m : ℕ} :
    Measurable (eigs (m := m)) :=
  measurable_pi_iff.mpr measurable_eigs_apply

/-! ## Section 13: Measurable Lagrange Spectral Projections `specProj` (M4 Step 2) -/

/-- Lagrange interpolation factor for eigenvalue `eigs H k` skipping `eigs H j = eigs H k`. -/
noncomputable def specFactor {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (k j : Fin m) :
    Matrix (Fin m) (Fin m) ℝ :=
  if eigs H j = eigs H k then 1
  else (eigs H k - eigs H j)⁻¹ • (symPart H - eigs H j • (1 : Matrix (Fin m) (Fin m) ℝ))

/-- Constructive Lagrange spectral projection onto the `eigs H k`-eigenspace of `symPart H`. -/
noncomputable def specProj {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) :
    Matrix (Fin m) (Fin m) ℝ :=
  List.foldl (· * ·) (1 : Matrix (Fin m) (Fin m) ℝ) ((List.finRange m).map (specFactor H k))

private theorem measurable_symPart {m : ℕ} :
    Measurable (symPart (m := m)) := by
  have hcont : Continuous (symPart (m := m)) := by
    unfold symPart
    exact (continuous_id.add continuous_id.matrix_transpose).const_smul (1 / 2 : ℝ)
  exact hcont.measurable

private theorem measurable_matrix_mul {Ω : Type*} [MeasurableSpace Ω] {m n p : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {B : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun x => A x * B x) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ =>
    (Matrix.measurable_iff.mp hA i k).mul (Matrix.measurable_iff.mp hB k j)

private theorem measurable_matrix_transpose {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) :
    Measurable (fun x => (A x)ᵀ) := by
  rw [Matrix.measurable_iff]
  intro i j
  simpa [Matrix.transpose_apply] using Matrix.measurable_iff.mp hA j i

theorem measurable_specFactor {m : ℕ} (k j : Fin m) :
    Measurable (fun H : Matrix (Fin m) (Fin m) ℝ => specFactor H k j) := by
  refine Measurable.ite
    (measurableSet_eq_fun (measurable_eigs_apply j) (measurable_eigs_apply k))
    measurable_const ?_
  rw [Matrix.measurable_iff]
  intro a b
  have hcoeff : Measurable (fun H : Matrix (Fin m) (Fin m) ℝ => (eigs H k - eigs H j)⁻¹) :=
    ((measurable_eigs_apply k).sub (measurable_eigs_apply j)).inv
  have hmat : Measurable (fun H : Matrix (Fin m) (Fin m) ℝ =>
      symPart H a b - eigs H j * (1 : Matrix (Fin m) (Fin m) ℝ) a b) :=
    (Matrix.measurable_iff.mp measurable_symPart a b).sub
      ((measurable_eigs_apply j).mul measurable_const)
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  exact hcoeff.mul hmat

private theorem measurable_list_foldl_mul {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (L : List (Ω → Matrix (Fin m) (Fin m) ℝ))
    (hL : ∀ f ∈ L, Measurable f)
    (acc : Ω → Matrix (Fin m) (Fin m) ℝ) (hacc : Measurable acc) :
    Measurable (fun x => List.foldl (· * ·) (acc x) (L.map (fun f => f x))) := by
  induction L generalizing acc with
  | nil => simpa using hacc
  | cons f fs ih =>
    simp only [List.map_cons, List.foldl_cons]
    refine ih (fun g hg => hL g (List.mem_cons_of_mem f hg))
      (fun x => acc x * f x)
      (measurable_matrix_mul hacc (hL f (List.mem_cons_self ..)))

/-- Borel measurability of Lagrange spectral projection `specProj · k`. -/
theorem measurable_specProj {m : ℕ} (k : Fin m) :
    Measurable (fun H : Matrix (Fin m) (Fin m) ℝ => specProj H k) := by
  have hrew :
      (fun H : Matrix (Fin m) (Fin m) ℝ => specProj H k) =
        fun H => List.foldl (· * ·) (1 : Matrix (Fin m) (Fin m) ℝ)
          (((List.finRange m).map (fun j H => specFactor H k j)).map (fun f => f H)) := by
    funext H
    simp [specProj, List.map_map, Function.comp_def]
  rw [hrew]
  refine measurable_list_foldl_mul _ (fun f hf => ?_) _ measurable_const
  rw [List.mem_map] at hf
  obtain ⟨j, _, rfl⟩ := hf
  exact measurable_specFactor k j

private noncomputable def eigFactor {m : ℕ} (d : Fin m → ℝ) (k j r : Fin m) : ℝ :=
  if d j = d k then 1 else (d k - d j)⁻¹ * (d r - d j)

private theorem foldl_mul_eq_zero_of_mem_zero (L : List ℝ) (acc : ℝ)
    (h : acc = 0 ∨ (0 : ℝ) ∈ L) :
    List.foldl (· * ·) acc L = 0 := by
  induction L generalizing acc with
  | nil =>
    rcases h with rfl | hmem
    · rfl
    · simp at hmem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with rfl | hmem
    · left; ring
    · rw [List.mem_cons] at hmem
      rcases hmem with rfl | hxs
      · left; ring
      · exact Or.inr hxs

private theorem specProj_spectral_of_ortho {m : ℕ} (H U : Matrix (Fin m) (Fin m) ℝ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hH : symPart H = U * Matrix.diagonal (eigs H) * Uᵀ) (k : Fin m) :
    specProj H k =
      U * Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0) * Uᵀ := by
  set d := eigs H
  have hfac : ∀ j : Fin m,
      specFactor H k j = U * Matrix.diagonal (eigFactor d k j) * Uᵀ := by
    intro j
    unfold specFactor eigFactor
    change (if d j = d k then 1
      else (d k - d j)⁻¹ • (symPart H - d j • (1 : Matrix (Fin m) (Fin m) ℝ))) =
      U * Matrix.diagonal (fun r => if d j = d k then 1 else (d k - d j)⁻¹ * (d r - d j)) * Uᵀ
    by_cases hjk : d j = d k
    · simp [hjk, Matrix.diagonal_one, hUUt]
    · simp only [hjk, ↓reduceIte]
      have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUUt]
      rw [hH]
      calc
        (d k - d j)⁻¹ • (U * Matrix.diagonal d * Uᵀ - d j • (1 : Matrix (Fin m) (Fin m) ℝ))
          = (d k - d j)⁻¹ • (U * Matrix.diagonal d * Uᵀ -
              d j • (U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ)) := by rw [← h1]
        _ = U * Matrix.diagonal (fun r => (d k - d j)⁻¹ * (d r - d j)) * Uᵀ := by
              ext a b
              simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
                Matrix.diagonal_apply, Matrix.transpose_apply, smul_eq_mul,
                mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              have hsub :
                  (∑ x : Fin m, U a x * d x * U b x) - d j * ∑ x : Fin m, U a x * 1 * U b x =
                    ∑ x : Fin m, (d x - d j) * U a x * U b x := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun x _ => by ring
              rw [hsub, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
  have hmul_diag : ∀ a b : Fin m → ℝ,
      (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ) =
        U * Matrix.diagonal (fun r => a r * b r) * Uᵀ := by
    intro a b
    calc
      (U * Matrix.diagonal a * Uᵀ) * (U * Matrix.diagonal b * Uᵀ)
        = U * (Matrix.diagonal a * (Uᵀ * U) * Matrix.diagonal b) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal a * Matrix.diagonal b) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun r => a r * b r) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
  have hfold : ∀ (L : List (Fin m)) (a : Fin m → ℝ),
      List.foldl (· * ·) (U * Matrix.diagonal a * Uᵀ) (L.map (specFactor H k)) =
        U * Matrix.diagonal (fun r => List.foldl (· * ·) (a r) (L.map fun j => eigFactor d k j r)) * Uᵀ := by
    intro L
    induction L with
    | nil => intro a; simp
    | cons j js ih =>
      intro a
      simp only [List.map_cons, List.foldl_cons]
      rw [hfac j, hmul_diag]
      exact ih (fun r => a r * eigFactor d k j r)
  have hstart : (1 : Matrix (Fin m) (Fin m) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hUUt]
  unfold specProj
  rw [hstart, hfold]
  refine congrArg (fun f => U * Matrix.diagonal f * Uᵀ) (funext fun r => ?_)
  by_cases hrk : d r = d k
  · simp only [hrk, ↓reduceIte]
    have hones : ∀ (L : List (Fin m)) (acc : ℝ),
        (∀ j ∈ L, eigFactor d k j r = 1) →
        List.foldl (· * ·) acc (L.map fun j => eigFactor d k j r) = acc := by
      intro L
      induction L with
      | nil => intro acc _; simp
      | cons j js ih =>
        intro acc hL
        simp only [List.map_cons, List.foldl_cons,
          hL j (List.mem_cons_self ..), mul_one]
        exact ih acc fun j' hj' => hL j' (List.mem_cons_of_mem j hj')
    exact hones (List.finRange m) 1 fun j _ => by
      unfold eigFactor
      by_cases hjk : d j = d k
      · simp [hjk]
      · simp only [hjk, ↓reduceIte, hrk]
        have hne : d k - d j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjk)
        field_simp
  · simp only [hrk, ↓reduceIte]
    refine foldl_mul_eq_zero_of_mem_zero _ 1 (Or.inr ?_)
    rw [List.mem_map]
    refine ⟨r, List.mem_finRange r, ?_⟩
    unfold eigFactor
    simp [hrk]

/-- Spectral representation of `specProj H k` for any Hermitian `H`. -/
theorem specProj_spectral {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) (k : Fin m) :
    specProj H k =
      sortedU H hH * Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0) *
        (sortedU H hH)ᵀ :=
  specProj_spectral_of_ortho H (sortedU H hH)
    (sortedU_transpose_mul_self H hH) (sortedU_mul_transpose_self H hH)
    ((symPart_eq_self_of_isHermitian hH).trans (sortedU_spectral H hH)) k

private theorem specProj_spectral_symPart {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) :
    specProj H k =
      sortedU (symPart H) (isHermitian_symPart H) *
        Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0) *
        (sortedU (symPart H) (isHermitian_symPart H))ᵀ := by
  refine specProj_spectral_of_ortho H (sortedU (symPart H) (isHermitian_symPart H))
    (sortedU_transpose_mul_self (symPart H) (isHermitian_symPart H))
    (sortedU_mul_transpose_self (symPart H) (isHermitian_symPart H)) ?_ k
  have hs := sortedU_spectral (symPart H) (isHermitian_symPart H)
  rwa [eigs_symPart_eq H] at hs

theorem specProj_transpose {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) (k : Fin m) :
    (specProj H k)ᵀ = specProj H k := by
  rw [specProj_spectral H hH k, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem specProj_idem {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) (k : Fin m) :
    specProj H k * specProj H k = specProj H k := by
  rw [specProj_spectral H hH k]
  set U := sortedU H hH
  calc
    (U * Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0) * Uᵀ) *
        (U * Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0) * Uᵀ)
      = U * (Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0) * (Uᵀ * U) *
          Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0) *
          Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0)) * Uᵀ := by
          rw [sortedU_transpose_mul_self H hH, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun r =>
          (if eigs H r = eigs H k then (1 : ℝ) else 0) *
            (if eigs H r = eigs H k then (1 : ℝ) else 0)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
    _ = U * Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0) * Uᵀ := by
          congr 2
          ext r r'
          simp only [Matrix.diagonal_apply]
          split_ifs <;> ring

private theorem ortho_mulVec_col {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hUtU : Uᵀ * U = 1) (r : Fin m) :
    Uᵀ *ᵥ U.col r = Pi.single r (1 : ℝ) := by
  ext s
  have h_entry := congr_fun (congr_fun hUtU s) r
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h_entry
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply', Pi.single_apply]
  rw [h_entry]

private theorem mulVec_single_one_eq_col {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (r : Fin m) :
    U *ᵥ Pi.single r (1 : ℝ) = U.col r := by
  ext a
  simp [Matrix.col_apply']

private theorem specProj_mulVec_of_ortho {m : ℕ} (H U : Matrix (Fin m) (Fin m) ℝ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hH : symPart H = U * Matrix.diagonal (eigs H) * Uᵀ) (k r : Fin m) :
    specProj H k *ᵥ U.col r =
      if eigs H r = eigs H k then U.col r else 0 := by
  rw [specProj_spectral_of_ortho H U hUtU hUUt hH k, ← mulVec_mulVec, ← mulVec_mulVec,
    ortho_mulVec_col hUtU r]
  have hdiag_mul :
      Matrix.diagonal (fun r_1 => if eigs H r_1 = eigs H k then (1 : ℝ) else 0) *ᵥ Pi.single r (1 : ℝ) =
        fun i : Fin m => (if eigs H i = eigs H k then (1 : ℝ) else 0) * (Pi.single r (1 : ℝ) : Fin m → ℝ) i := by
    funext i
    exact mulVec_diagonal _ _ i
  rw [hdiag_mul]
  by_cases hrk : eigs H r = eigs H k
  · simp only [hrk, ↓reduceIte]
    have hdiag : (fun i : Fin m =>
        (if eigs H i = eigs H k then (1 : ℝ) else 0) * (Pi.single r (1 : ℝ) : Fin m → ℝ) i) =
        Pi.single r (1 : ℝ) := by
      funext i
      by_cases hir : i = r
      · subst hir; simp [hrk]
      · simp [hir]
    rw [hdiag, mulVec_single_one_eq_col]
  · simp only [hrk, ↓reduceIte]
    have hdiag : (fun i : Fin m =>
        (if eigs H i = eigs H k then (1 : ℝ) else 0) * (Pi.single r (1 : ℝ) : Fin m → ℝ) i) = 0 := by
      funext i
      by_cases hir : i = r
      · subst hir; simp [hrk]
      · simp [hir]
    rw [hdiag, mulVec_zero]

theorem specProj_mulVec_sortedU {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian)
    (k r : Fin m) :
    specProj H k *ᵥ (sortedU H hH).col r =
      if eigs H r = eigs H k then (sortedU H hH).col r else 0 :=
  specProj_mulVec_of_ortho H (sortedU H hH)
    (sortedU_transpose_mul_self H hH) (sortedU_mul_transpose_self H hH)
    ((symPart_eq_self_of_isHermitian hH).trans (sortedU_spectral H hH)) k r

theorem mul_specProj_eq {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) (k : Fin m) :
    H * specProj H k = eigs H k • specProj H k := by
  conv_lhs => arg 1; rw [sortedU_spectral H hH]
  rw [specProj_spectral H hH k]
  set U := sortedU H hH
  calc
    (U * Matrix.diagonal (eigs H) * Uᵀ) *
        (U * Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0) * Uᵀ)
      = U * (Matrix.diagonal (eigs H) * (Uᵀ * U) *
          Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (eigs H) *
          Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0)) * Uᵀ := by
          rw [sortedU_transpose_mul_self H hH, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun r =>
          eigs H r * (if eigs H r = eigs H k then (1 : ℝ) else 0)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
    _ = U * Matrix.diagonal (fun r =>
          eigs H k * (if eigs H r = eigs H k then (1 : ℝ) else 0)) * Uᵀ := by
          congr 2
          ext r r'
          simp only [Matrix.diagonal_apply]
          split_ifs with h1 h2 <;> simp_all
    _ = eigs H k • (U * Matrix.diagonal (fun r => if eigs H r = eigs H k then (1 : ℝ) else 0) * Uᵀ) := by
          ext a b
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring

/-! ## Section 14: Constructive Sequential Gram-Schmidt & `measU` (M4 Step 3) -/

/-- Step-bounded `ℕ`-recursive sequential Gram-Schmidt orthogonalization. -/
noncomputable def gsRawAux {m : ℕ} (c : Fin m → (Fin m → ℝ)) : ℕ → Fin m → (Fin m → ℝ)
  | 0 => fun _ => 0
  | n + 1 =>
    let prev := gsRawAux c n
    fun p =>
      if (p : ℕ) < n then prev p
      else if (p : ℕ) = n then
        let w := c p - ∑ j : Fin m, if (j : ℕ) < n then (prev j ⬝ᵥ c p) • prev j else 0
        if w ⬝ᵥ w = 0 then 0 else (Real.sqrt (w ⬝ᵥ w))⁻¹ • w
      else 0

/-- Constructive sequential Gram-Schmidt orthonormalization keeping zeros in-place. -/
noncomputable def gsRaw {m : ℕ} (c : Fin m → (Fin m → ℝ)) : Fin m → (Fin m → ℝ) :=
  gsRawAux c m

private theorem gsRawAux_succ {m : ℕ} (c : Fin m → (Fin m → ℝ)) (n : ℕ) (p : Fin m) :
    gsRawAux c (n + 1) p =
      if (p : ℕ) < n then gsRawAux c n p
      else if (p : ℕ) = n then
        let w := c p - ∑ j : Fin m, if (j : ℕ) < n then (gsRawAux c n j ⬝ᵥ c p) • gsRawAux c n j else 0
        if w ⬝ᵥ w = 0 then 0 else (Real.sqrt (w ⬝ᵥ w))⁻¹ • w
      else 0 :=
  rfl

private theorem gsRawAux_agree_lt {m : ℕ} (c : Fin m → (Fin m → ℝ)) {n k : ℕ} (hnk : n ≤ k)
    {p : Fin m} (hp : (p : ℕ) < n) :
    gsRawAux c k p = gsRawAux c n p := by
  induction k with
  | zero =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnk
    subst hn0
    rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · rfl
    · have hnk' : n ≤ k := Nat.lt_succ_iff.mp hlt
      have hpk : (p : ℕ) < k := lt_of_lt_of_le hp hnk'
      rw [gsRawAux_succ]
      simp only [hpk, ↓reduceIte]
      exact ih hnk'

/-- Unfolding recurrence for `gsRaw c p`. -/
theorem gsRaw_eq {m : ℕ} (c : Fin m → (Fin m → ℝ)) (p : Fin m) :
    gsRaw c p =
      let w := c p - ∑ j : Fin m, if (j : ℕ) < (p : ℕ) then (gsRaw c j ⬝ᵥ c p) • gsRaw c j else 0
      if w ⬝ᵥ w = 0 then 0 else (Real.sqrt (w ⬝ᵥ w))⁻¹ • w := by
  unfold gsRaw
  rw [gsRawAux_agree_lt c (Nat.succ_le_of_lt p.isLt) (Nat.lt_succ_self p.1),
    gsRawAux_succ]
  simp only [Nat.lt_irrefl, ↓reduceIte]
  have hsum :
      (∑ j : Fin m, if (j : ℕ) < p.1 then (gsRawAux c p.1 j ⬝ᵥ c p) • gsRawAux c p.1 j else 0) =
        ∑ j : Fin m, if (j : ℕ) < (p : ℕ) then (gsRawAux c m j ⬝ᵥ c p) • gsRawAux c m j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) < p.1
    · simp only [hj, ↓reduceIte]
      rw [gsRawAux_agree_lt c p.isLt.le hj]
    · simp [hj]
  rw [hsum]

/-- Count of nonzero vectors strictly preceding index `p`. -/
noncomputable def rankBefore {m : ℕ} (v : Fin m → (Fin m → ℝ)) (p : Fin m) : ℕ :=
  ∑ j : Fin m, if (j : ℕ) < (p : ℕ) ∧ v j ≠ 0 then (1 : ℕ) else 0

/-- Compactified `s`-th nonzero vector in `v` (returning `0` if `s` is out of range). -/
noncomputable def pickNth {m : ℕ} (v : Fin m → (Fin m → ℝ)) (s : ℕ) : Fin m → ℝ :=
  ∑ p : Fin m, if v p ≠ 0 ∧ rankBefore v p = s then v p else 0

/-- Multiplicity rank of index `i` within the `eigs H i` eigenspace. -/
noncomputable def localIdx {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ℕ :=
  ∑ j : Fin m, if (j : ℕ) < (i : ℕ) ∧ eigs H j = eigs H i then (1 : ℕ) else 0

/-- Deterministic Borel-measurable `i`-th eigenvector column of `symPart H`. -/
noncomputable def measEigVec {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : Fin m → ℝ :=
  pickNth (gsRaw (fun j a => specProj H i a j)) (localIdx H i)

/-- Deterministic Borel-measurable orthogonal eigenbasis matrix `measU H`. -/
noncomputable def measU {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun a i => measEigVec H i a

private theorem measurable_gsRawAux {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {c : Ω → Fin m → (Fin m → ℝ)}
    (hc : ∀ j a, Measurable (fun x => c x j a)) :
    ∀ n p a, Measurable (fun x => gsRawAux (c x) n p a)
  | 0, _, _ => measurable_const
  | n + 1, p, a => by
    simp_rw [gsRawAux_succ]
    by_cases hpn : (p : ℕ) < n
    · simp only [hpn, ↓reduceIte]
      exact measurable_gsRawAux hc n p a
    · by_cases hpeq : (p : ℕ) = n
      · simp only [hpeq, lt_self_iff_false, ↓reduceIte]
        have hprev : ∀ j b, Measurable (fun x => gsRawAux (c x) n j b) :=
          measurable_gsRawAux hc n
        have hdot : ∀ j : Fin m,
            Measurable (fun x => gsRawAux (c x) n j ⬝ᵥ c x p) := fun j =>
          Finset.measurable_sum _ fun b _ => (hprev j b).mul (hc p b)
        have hw : ∀ b : Fin m, Measurable (fun x =>
            (c x p - ∑ j : Fin m, if (j : ℕ) < n then
              (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0) b) := by
          intro b
          simp only [Pi.sub_apply, Finset.sum_apply]
          refine (hc p b).sub (Finset.measurable_sum _ fun j _ => ?_)
          by_cases hjn : (j : ℕ) < n
          · simp only [hjn, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
            exact (hdot j).mul (hprev j b)
          · simp [hjn, measurable_const]
        have hww : Measurable (fun x =>
            (c x p - ∑ j : Fin m, if (j : ℕ) < n then
              (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0) ⬝ᵥ
            (c x p - ∑ j : Fin m, if (j : ℕ) < n then
              (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0)) :=
          Finset.measurable_sum _ fun b _ => (hw b).mul (hw b)
        have hrew :
            (fun x => (if (c x p - ∑ j : Fin m, if (j : ℕ) < n then
                (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0) ⬝ᵥ
                (c x p - ∑ j : Fin m, if (j : ℕ) < n then
                (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0) = 0 then (0 : Fin m → ℝ)
              else (Real.sqrt ((c x p - ∑ j : Fin m, if (j : ℕ) < n then
                (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0) ⬝ᵥ
                (c x p - ∑ j : Fin m, if (j : ℕ) < n then
                (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0)))⁻¹ •
                (c x p - ∑ j : Fin m, if (j : ℕ) < n then
                (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0)) a) =
            fun x => if (c x p - ∑ j : Fin m, if (j : ℕ) < n then
                (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0) ⬝ᵥ
                (c x p - ∑ j : Fin m, if (j : ℕ) < n then
                (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0) = 0 then (0 : ℝ)
              else (Real.sqrt ((c x p - ∑ j : Fin m, if (j : ℕ) < n then
                (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0) ⬝ᵥ
                (c x p - ∑ j : Fin m, if (j : ℕ) < n then
                (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0)))⁻¹ *
                (c x p - ∑ j : Fin m, if (j : ℕ) < n then
                (gsRawAux (c x) n j ⬝ᵥ c x p) • gsRawAux (c x) n j else 0) a := by
          funext x
          split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
        rw [hrew]
        refine Measurable.ite (measurableSet_eq_fun hww measurable_const) measurable_const ?_
        exact ((Real.continuous_sqrt.measurable.comp hww).inv).mul (hw a)
      · simp [hpn, hpeq, measurable_const]

private theorem measurable_gsRaw {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {c : Ω → Fin m → (Fin m → ℝ)}
    (hc : ∀ j a, Measurable (fun x => c x j a)) (p a : Fin m) :
    Measurable (fun x => gsRaw (c x) p a) :=
  measurable_gsRawAux hc m p a

private theorem measurableSet_vec_ne_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {v : Ω → Fin m → ℝ} (hv : ∀ a, Measurable (fun x => v x a)) :
    MeasurableSet {x : Ω | v x ≠ 0} := by
  have heq : {x : Ω | v x ≠ 0} = (⋂ a : Fin m, {x : Ω | v x a = 0})ᶜ := by
    ext x
    simp [funext_iff]
  rw [heq]
  exact (MeasurableSet.iInter fun a => measurableSet_eq_fun (hv a) measurable_const).compl

private theorem measurable_rankBefore {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {v : Ω → Fin m → (Fin m → ℝ)}
    (hv : ∀ j a, Measurable (fun x => v x j a)) (p : Fin m) :
    Measurable (fun x => rankBefore (v x) p) := by
  unfold rankBefore
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases hjp : (j : ℕ) < (p : ℕ)
  · have hrew :
        (fun x => if (j : ℕ) < (p : ℕ) ∧ v x j ≠ 0 then (1 : ℕ) else 0) =
          fun x => if v x j ≠ 0 then (1 : ℕ) else 0 := by
      funext x
      simp [hjp]
    rw [hrew]
    exact Measurable.ite (measurableSet_vec_ne_zero (hv j)) measurable_const measurable_const
  · have hrew :
        (fun x => if (j : ℕ) < (p : ℕ) ∧ v x j ≠ 0 then (1 : ℕ) else 0) = fun _ => (0 : ℕ) := by
      funext x
      simp [hjp]
    rw [hrew]
    exact measurable_const

private theorem measurable_pickNth {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {v : Ω → Fin m → (Fin m → ℝ)} (hv : ∀ p a, Measurable (fun x => v x p a))
    {s : Ω → ℕ} (hs : Measurable s) (a : Fin m) :
    Measurable (fun x => pickNth (v x) (s x) a) := by
  unfold pickNth
  simp only [Finset.sum_apply]
  refine Finset.measurable_sum _ fun p _ => ?_
  have hcond : MeasurableSet {x : Ω | v x p ≠ 0 ∧ rankBefore (v x) p = s x} :=
    (measurableSet_vec_ne_zero (hv p)).inter
      (measurableSet_eq_fun (measurable_rankBefore hv p) hs)
  have hrew :
      (fun x => (if v x p ≠ 0 ∧ rankBefore (v x) p = s x then v x p else 0) a) =
        fun x => if v x p ≠ 0 ∧ rankBefore (v x) p = s x then v x p a else 0 := by
    funext x
    split_ifs <;> rfl
  rw [hrew]
  exact Measurable.ite hcond (hv p a) measurable_const

private theorem measurable_localIdx {m : ℕ} (i : Fin m) :
    Measurable (fun H : Matrix (Fin m) (Fin m) ℝ => localIdx H i) := by
  unfold localIdx
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases hji : (j : ℕ) < (i : ℕ)
  · have hrew :
        (fun H : Matrix (Fin m) (Fin m) ℝ =>
          if (j : ℕ) < (i : ℕ) ∧ eigs H j = eigs H i then (1 : ℕ) else 0) =
          fun H => if eigs H j = eigs H i then (1 : ℕ) else 0 := by
      funext H
      simp [hji]
    rw [hrew]
    exact Measurable.ite (measurableSet_eq_fun (measurable_eigs_apply j) (measurable_eigs_apply i))
      measurable_const measurable_const
  · have hrew :
        (fun H : Matrix (Fin m) (Fin m) ℝ =>
          if (j : ℕ) < (i : ℕ) ∧ eigs H j = eigs H i then (1 : ℕ) else 0) = fun _ => (0 : ℕ) := by
      funext H
      simp [hji]
    rw [hrew]
    exact measurable_const

/-- Borel measurability of `measU : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ`. -/
theorem measurable_measU {m : ℕ} :
    Measurable (measU (m := m)) := by
  rw [Matrix.measurable_iff]
  intro a i
  unfold measU measEigVec
  refine measurable_pickNth ?_ (measurable_localIdx i) a
  intro p b
  exact measurable_gsRaw
    (fun j b' => Matrix.measurable_iff.mp (measurable_specProj i) b' j) p b

private theorem gsRaw_dot_lt {m : ℕ} (c : Fin m → (Fin m → ℝ)) :
    ∀ N : ℕ, ∀ p : Fin m, (p : ℕ) < N →
      (∀ j : Fin m, (j : ℕ) < (p : ℕ) → gsRaw c j ⬝ᵥ gsRaw c p = 0) ∧
      (gsRaw c p ≠ 0 → gsRaw c p ⬝ᵥ gsRaw c p = 1)
  | 0, p, hp => False.elim (Nat.not_lt_zero _ hp)
  | N + 1, p, hp => by
    have ih := gsRaw_dot_lt c N
    let s_sub : Fin m → ℝ :=
      ∑ j : Fin m, if (j : ℕ) < (p : ℕ) then (gsRaw c j ⬝ᵥ c p) • gsRaw c j else 0
    let w : Fin m → ℝ := c p - s_sub
    have hdot_w : ∀ j : Fin m, (j : ℕ) < (p : ℕ) → gsRaw c j ⬝ᵥ w = 0 := by
      intro j hj
      have hjN : (j : ℕ) < N := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp hp)
      have hj_ih := ih j hjN
      have hdot_s : gsRaw c j ⬝ᵥ s_sub =
          ∑ k : Fin m, if (k : ℕ) < (p : ℕ) then
            (gsRaw c k ⬝ᵥ c p) * (gsRaw c j ⬝ᵥ gsRaw c k) else 0 := by
        simp only [s_sub, dotProduct, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkp : (k : ℕ) < (p : ℕ)
        · simp only [hkp, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        · simp [hkp]
      have hcoll : (∑ k : Fin m, if (k : ℕ) < (p : ℕ) then
          (gsRaw c k ⬝ᵥ c p) * (gsRaw c j ⬝ᵥ gsRaw c k) else 0) =
          (gsRaw c j ⬝ᵥ c p) * (gsRaw c j ⬝ᵥ gsRaw c j) := by
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro k _ hkj
          by_cases hkp : (k : ℕ) < (p : ℕ)
          · simp only [hkp, ↓reduceIte]
            have hjk_zero : gsRaw c j ⬝ᵥ gsRaw c k = 0 := by
              rcases lt_or_gt_of_ne (Ne.symm hkj) with hlt | hlt
              · exact (ih k (lt_of_lt_of_le hkp (Nat.lt_succ_iff.mp hp))).1 j hlt
              · rw [dotProduct_comm]
                exact hj_ih.1 k hlt
            rw [hjk_zero, mul_zero]
          · simp [hkp]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      have hsub_eq : gsRaw c j ⬝ᵥ w = gsRaw c j ⬝ᵥ c p - gsRaw c j ⬝ᵥ s_sub := by
        simp [w, dotProduct_sub]
      rw [hsub_eq, hdot_s, hcoll]
      by_cases hj0 : gsRaw c j = 0
      · simp [hj0]
      · rw [hj_ih.2 hj0, mul_one, sub_self]
    rw [gsRaw_eq c p]
    change (∀ j : Fin m, (j : ℕ) < (p : ℕ) →
        gsRaw c j ⬝ᵥ (if w ⬝ᵥ w = 0 then 0 else (Real.sqrt (w ⬝ᵥ w))⁻¹ • w) = 0) ∧
      ((if w ⬝ᵥ w = 0 then 0 else (Real.sqrt (w ⬝ᵥ w))⁻¹ • w) ≠ 0 →
        (if w ⬝ᵥ w = 0 then 0 else (Real.sqrt (w ⬝ᵥ w))⁻¹ • w) ⬝ᵥ
          (if w ⬝ᵥ w = 0 then 0 else (Real.sqrt (w ⬝ᵥ w))⁻¹ • w) = 1)
    by_cases hww : w ⬝ᵥ w = 0
    · simp [hww]
    · have hww_pos : 0 < w ⬝ᵥ w :=
        lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg (w a)) (Ne.symm hww)
      have hsq : Real.sqrt (w ⬝ᵥ w) ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hww_pos.le
      have hsq_ne : Real.sqrt (w ⬝ᵥ w) ≠ 0 := (Real.sqrt_pos.mpr hww_pos).ne'
      simp only [hww, ↓reduceIte]
      constructor
      · intro j hj
        rw [dotProduct_smul, hdot_w j hj, smul_zero]
      · intro _
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        calc
          (Real.sqrt (w ⬝ᵥ w))⁻¹ * ((Real.sqrt (w ⬝ᵥ w))⁻¹ * (w ⬝ᵥ w))
            = (Real.sqrt (w ⬝ᵥ w))⁻¹ * ((Real.sqrt (w ⬝ᵥ w))⁻¹ * Real.sqrt (w ⬝ᵥ w) ^ 2) := by
                rw [hsq]
          _ = 1 := by field_simp

private theorem gsRaw_dot {m : ℕ} (c : Fin m → (Fin m → ℝ)) (i j : Fin m) :
    (i ≠ j → gsRaw c i ⬝ᵥ gsRaw c j = 0) ∧
    (gsRaw c i ≠ 0 → gsRaw c i ⬝ᵥ gsRaw c i = 1) := by
  constructor
  · intro hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact (gsRaw_dot_lt c m j j.isLt).1 i hlt
    · rw [dotProduct_comm]
      exact (gsRaw_dot_lt c m i i.isLt).1 j hlt
  · exact (gsRaw_dot_lt c m i i.isLt).2

private theorem gsRaw_span_prefix_eq {m : ℕ} (c : Fin m → (Fin m → ℝ)) :
    ∀ n : ℕ,
      Submodule.span ℝ {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n ∧ gsRaw c j = x} =
        Submodule.span ℝ {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n ∧ c j = x}
  | 0 => by simp
  | n + 1 => by
    have ih := gsRaw_span_prefix_eq c n
    by_cases hn : n < m
    · set p : Fin m := ⟨n, hn⟩
      let Vn : Submodule ℝ (Fin m → ℝ) :=
        Submodule.span ℝ {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n ∧ gsRaw c j = x}
      let Wn : Submodule ℝ (Fin m → ℝ) :=
        Submodule.span ℝ {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n ∧ c j = x}
      have hset1 :
          {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n + 1 ∧ gsRaw c j = x} =
            insert (gsRaw c p) {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n ∧ gsRaw c j = x} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact Or.inr ⟨j, hlt, rfl⟩
          · exact Or.inl (congrArg (gsRaw c) (Fin.ext heq))
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨p, Nat.lt_succ_self n, rfl⟩
          · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      have hset2 :
          {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n + 1 ∧ c j = x} =
            insert (c p) {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n ∧ c j = x} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact Or.inr ⟨j, hlt, rfl⟩
          · exact Or.inl (congrArg c (Fin.ext heq))
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨p, Nat.lt_succ_self n, rfl⟩
          · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      rw [hset1, hset2]
      let s_sub : Fin m → ℝ :=
        ∑ j : Fin m, if (j : ℕ) < (p : ℕ) then (gsRaw c j ⬝ᵥ c p) • gsRaw c j else 0
      let w : Fin m → ℝ := c p - s_sub
      have hs_mem : s_sub ∈ Vn := by
        refine Submodule.sum_mem Vn fun j _ => ?_
        by_cases hjp : (j : ℕ) < n
        · have hjp' : (j : ℕ) < (p : ℕ) := hjp
          simp only [hjp', ↓reduceIte]
          exact Vn.smul_mem _ (Submodule.subset_span ⟨j, hjp, rfl⟩)
        · have hjp' : ¬((j : ℕ) < (p : ℕ)) := hjp
          simp [hjp']
      have hgs : gsRaw c p = if w ⬝ᵥ w = 0 then 0 else (Real.sqrt (w ⬝ᵥ w))⁻¹ • w :=
        gsRaw_eq c p
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro x (rfl | ⟨j, hj, rfl⟩)
        · rw [hgs]
          by_cases hww : w ⬝ᵥ w = 0
          · simp [hww]
          · simp only [hww, ↓reduceIte]
            have hcp : c p ∈ Submodule.span ℝ (insert (c p)
                {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n ∧ c j = x}) :=
              Submodule.subset_span (Set.mem_insert _ _)
            have hsW : s_sub ∈ Submodule.span ℝ (insert (c p)
                {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n ∧ c j = x}) :=
              Submodule.span_mono (Set.subset_insert _ _) (ih ▸ hs_mem)
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hcp hsW)
        · exact Submodule.span_mono (Set.subset_insert _ _)
            (ih ▸ Submodule.subset_span ⟨j, hj, rfl⟩)
      · rw [Submodule.span_le]
        rintro x (rfl | ⟨j, hj, rfl⟩)
        · by_cases hww : w ⬝ᵥ w = 0
          · have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
            have hcp_eq : c p = s_sub := sub_eq_zero.mp hw0
            rw [hcp_eq]
            exact Submodule.span_mono (Set.subset_insert _ _) hs_mem
          · have hww_pos : 0 < w ⬝ᵥ w :=
              lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg (w a)) (Ne.symm hww)
            have hr_ne : Real.sqrt (w ⬝ᵥ w) ≠ 0 := (Real.sqrt_pos.mpr hww_pos).ne'
            have hcp_eq : c p = Real.sqrt (w ⬝ᵥ w) • gsRaw c p + s_sub := by
              rw [hgs]
              simp only [hww, ↓reduceIte, smul_smul, mul_inv_cancel₀ hr_ne, one_smul, w]
              abel
            rw [hcp_eq]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
              (Submodule.span_mono (Set.subset_insert _ _) hs_mem)
        · exact Submodule.span_mono (Set.subset_insert _ _)
            (ih.symm ▸ Submodule.subset_span ⟨j, hj, rfl⟩)
    · have h1 :
          {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n + 1 ∧ gsRaw c j = x} =
            {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n ∧ gsRaw c j = x} := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hn), rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      have h2 :
          {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n + 1 ∧ c j = x} =
            {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < n ∧ c j = x} := by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hn), rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      rw [h1, h2, ih]

private theorem gsRaw_span_eq {m : ℕ} (c : Fin m → (Fin m → ℝ)) :
    Submodule.span ℝ (Set.range (gsRaw c)) = Submodule.span ℝ (Set.range c) := by
  have h1 : Set.range (gsRaw c) =
      {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < m ∧ gsRaw c j = x} := by
    ext x
    simp
  have h2 : Set.range c =
      {x : Fin m → ℝ | ∃ j : Fin m, (j : ℕ) < m ∧ c j = x} := by
    ext x
    simp
  rw [h1, h2]
  exact gsRaw_span_prefix_eq c m

private theorem card_filter_lt_eq_sum_ite {m : ℕ} (P : Fin m → Prop) [DecidablePred P] (p : Fin m) :
    ((Finset.univ.filter P).filter (fun j : Fin m => j.1 < p.1)).card =
      ∑ j : Fin m, if j.1 < p.1 ∧ P j then (1 : ℕ) else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : P j <;> by_cases h2 : j.1 < p.1 <;> simp [h1, h2]

private theorem finset_order_enum {m : ℕ} (S : Finset (Fin m)) :
    (∀ p ∈ S, (S.filter (fun j : Fin m => j.1 < p.1)).card < S.card) ∧
    (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
      (S.filter (fun j : Fin m => j.1 < p₁.1)).card ≠
        (S.filter (fun j : Fin m => j.1 < p₂.1)).card) ∧
    (∀ s : ℕ, s < S.card →
      ∃! p : Fin m, p ∈ S ∧ (S.filter (fun j : Fin m => j.1 < p.1)).card = s) := by
  let idx : Fin m → ℕ := fun p => (S.filter (fun j : Fin m => j.1 < p.1)).card
  have hlt : ∀ p ∈ S, idx p < S.card := by
    intro p hp
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)]
    refine ⟨p, hp, ?_⟩
    simp [Finset.mem_filter]
  have hstrict : ∀ p₁ ∈ S, ∀ p₂ ∈ S, (p₁ : ℕ) < (p₂ : ℕ) → idx p₁ < idx p₂ := by
    intro p₁ hp₁ p₂ _ h12
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨p₁, Finset.mem_filter.mpr ⟨hp₁, h12⟩, ?_⟩
      simp [Finset.mem_filter]
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, lt_trans hj.2 h12⟩
  have hne : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → idx p₁ ≠ idx p₂ := by
    intro p₁ hp₁ p₂ hp₂ h12
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h12) with h | h
    · exact ne_of_lt (hstrict p₁ hp₁ p₂ hp₂ h)
    · exact ne_of_gt (hstrict p₂ hp₂ p₁ hp₁ h)
  refine ⟨hlt, hne, ?_⟩
  let fn : S → Fin S.card := fun p => ⟨idx p.1, hlt p.1 p.2⟩
  have hinj : Function.Injective fn := by
    intro a b hab
    by_contra hne_ab
    have hval := congrArg (@Fin.val S.card) hab
    exact hne a.1 a.2 b.1 b.2 (fun h => hne_ab (Subtype.ext h)) hval
  have hbij : Function.Bijective fn := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [Fintype.card_coe]
  intro s hs
  obtain ⟨⟨p, hp⟩, hp_eq⟩ := hbij.2 ⟨s, hs⟩
  refine ⟨p, ⟨hp, congrArg (@Fin.val S.card) hp_eq⟩, ?_⟩
  rintro p' ⟨hp', hp'_eq⟩
  have hfn : fn ⟨p', hp'⟩ = fn ⟨p, hp⟩ := by
    apply Fin.ext
    dsimp [fn, idx]
    have hp_val : idx p = s := congrArg (@Fin.val S.card) hp_eq
    exact hp'_eq.trans hp_val.symm
  exact congrArg Subtype.val (hinj hfn)

private theorem gsRaw_card_ne_zero {m : ℕ} (c : Fin m → (Fin m → ℝ)) :
    (Finset.univ.filter (fun p : Fin m => gsRaw c p ≠ 0)).card =
      Module.finrank ℝ (Submodule.span ℝ (Set.range c)) := by
  let N : Finset (Fin m) := Finset.univ.filter (fun p : Fin m => gsRaw c p ≠ 0)
  have hli : LinearIndependent ℝ (fun p : N => gsRaw c p.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have hdot : (∑ a : Fin m, gsRaw c p.1 a * (∑ q : N, g q • gsRaw c q.1) a) = 0 := by
      rw [hg]
      simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hdot
    rw [Finset.sum_comm] at hdot
    have hterm : ∀ q : N,
        (∑ a : Fin m, gsRaw c p.1 a * (g q * gsRaw c q.1 a)) = if p = q then g q else 0 := by
      intro q
      have hmul : (∑ a : Fin m, gsRaw c p.1 a * (g q * gsRaw c q.1 a)) =
          g q * (gsRaw c p.1 ⬝ᵥ gsRaw c q.1) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hmul]
      by_cases hpq : p = q
      · subst hpq
        have hp_ne : gsRaw c p.1 ≠ 0 := (Finset.mem_filter.mp p.2).2
        rw [(gsRaw_dot c p.1 p.1).2 hp_ne, mul_one]
        simp
      · have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
        rw [(gsRaw_dot c p.1 q.1).1 hpq', mul_zero]
        simp [hpq]
    simp_rw [hterm] at hdot
    simpa using hdot
  have hspan : Submodule.span ℝ (Set.range (fun p : N => gsRaw c p.1)) =
      Submodule.span ℝ (Set.range c) := by
    rw [← gsRaw_span_eq c]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨p, rfl⟩
      exact Submodule.subset_span ⟨p.1, rfl⟩
    · rw [Submodule.span_le]
      rintro x ⟨p, rfl⟩
      by_cases hp : gsRaw c p = 0
      · rw [hp]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩, rfl⟩
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]

private theorem pickNth_gsRaw_prop {m : ℕ} (c : Fin m → (Fin m → ℝ)) {s : ℕ}
    (hs : s < (Finset.univ.filter (fun p : Fin m => gsRaw c p ≠ 0)).card) :
    ∃ p : Fin m, gsRaw c p ≠ 0 ∧ rankBefore (gsRaw c) p = s ∧
      pickNth (gsRaw c) s = gsRaw c p ∧
      pickNth (gsRaw c) s ∈ Submodule.span ℝ (Set.range c) := by
  let N : Finset (Fin m) := Finset.univ.filter (fun p : Fin m => gsRaw c p ≠ 0)
  have henum := (finset_order_enum N).2.2 s hs
  obtain ⟨p, ⟨hpN, hidx⟩, huniq⟩ := henum
  have hp_ne : gsRaw c p ≠ 0 := (Finset.mem_filter.mp hpN).2
  have hrank : rankBefore (gsRaw c) p = s := by
    unfold rankBefore
    rw [← hidx]
    exact (card_filter_lt_eq_sum_ite (fun q => gsRaw c q ≠ 0) p).symm
  have hpick : pickNth (gsRaw c) s = gsRaw c p := by
    unfold pickNth
    rw [Finset.sum_eq_single p]
    · simp [hp_ne, hrank]
    · intro q _ hqp
      by_cases hcond : gsRaw c q ≠ 0 ∧ rankBefore (gsRaw c) q = s
      · exfalso
        have hqN : q ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hcond.1⟩
        have hq_idx : (N.filter (fun j : Fin m => j.1 < q.1)).card = s := by
          rw [← hcond.2]
          unfold rankBefore
          exact card_filter_lt_eq_sum_ite (fun x => gsRaw c x ≠ 0) q
        exact hqp (huniq q ⟨hqN, hq_idx⟩)
      · simp [hcond]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  refine ⟨p, hp_ne, hrank, hpick, ?_⟩
  rw [hpick, ← gsRaw_span_eq c]
  exact Submodule.subset_span ⟨p, rfl⟩

private theorem eigenspace_span_eq {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) :
    Submodule.span ℝ (Set.range (fun j a : Fin m => specProj H k a j)) =
      Submodule.span ℝ (Set.range (fun r : {r : Fin m // eigs H r = eigs H k} =>
        (sortedU (symPart H) (isHermitian_symPart H)).col r.1)) := by
  set U₀ := sortedU (symPart H) (isHermitian_symPart H)
  set c : Fin m → (Fin m → ℝ) := fun j a => specProj H k a j
  set E := Submodule.span ℝ (Set.range (fun r : {r : Fin m // eigs H r = eigs H k} => U₀.col r.1))
  have hU₀tU₀ := sortedU_transpose_mul_self (symPart H) (isHermitian_symPart H)
  have hU₀U₀t := sortedU_mul_transpose_self (symPart H) (isHermitian_symPart H)
  have hHs : symPart H = U₀ * Matrix.diagonal (eigs H) * U₀ᵀ := by
    have h := sortedU_spectral (symPart H) (isHermitian_symPart H)
    rwa [eigs_symPart_eq H] at h
  have hspec_u : ∀ r : Fin m, specProj H k *ᵥ U₀.col r =
      if eigs H r = eigs H k then U₀.col r else 0 :=
    specProj_mulVec_of_ortho H U₀ hU₀tU₀ hU₀U₀t hHs k
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨j, rfl⟩
    have hj_decomp : Pi.single j (1 : ℝ) = ∑ r : Fin m, U₀ j r • U₀.col r := by
      ext a
      have h_entry := congr_fun (congr_fun hU₀U₀t j) a
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h_entry
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply', Pi.single_apply]
      rw [h_entry]
      by_cases haj : a = j
      · subst haj; simp
      · simp [haj, Ne.symm haj]
    have hcj : c j = specProj H k *ᵥ Pi.single j (1 : ℝ) := by
      ext a
      simp [c]
    rw [hcj, hj_decomp, mulVec_sum]
    refine Submodule.sum_mem E fun r _ => ?_
    rw [mulVec_smul, hspec_u r]
    by_cases hrk : eigs H r = eigs H k
    · simp only [hrk, ↓reduceIte]
      exact E.smul_mem _ (Submodule.subset_span ⟨⟨r, hrk⟩, rfl⟩)
    · simp [hrk]
  · rw [Submodule.span_le]
    rintro x ⟨⟨r, hrk⟩, rfl⟩
    dsimp only
    have hur : U₀.col r = specProj H k *ᵥ U₀.col r := by
      rw [hspec_u r]
      simp only [hrk, ↓reduceIte]
    have hmul_sum : specProj H k *ᵥ U₀.col r = ∑ j : Fin m, U₀.col r j • c j := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hur, hmul_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem eigenspace_finrank_eq {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j a : Fin m => specProj H k a j))) =
      Fintype.card {r : Fin m // eigs H r = eigs H k} := by
  rw [eigenspace_span_eq H k]
  have hli : LinearIndependent ℝ
      (fun r : {r : Fin m // eigs H r = eigs H k} =>
        (sortedU (symPart H) (isHermitian_symPart H)).col r.1) :=
    (linearIndependent_cols_of_ortho
      (sortedU_transpose_mul_self (symPart H) (isHermitian_symPart H))).comp
      Subtype.val Subtype.val_injective
  exact finrank_span_eq_card hli

private theorem specProj_congr_eigs {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    {k₁ k₂ : Fin m} (hk : eigs H k₁ = eigs H k₂) :
    specProj H k₁ = specProj H k₂ := by
  unfold specProj
  congr 2
  funext j
  simp only [specFactor, hk]

private theorem measEigVec_dot {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (i₁ i₂ : Fin m) :
    measEigVec H i₁ ⬝ᵥ measEigVec H i₂ = if i₁ = i₂ then 1 else 0 := by
  set U₀ := sortedU (symPart H) (isHermitian_symPart H)
  have hU₀tU₀ := sortedU_transpose_mul_self (symPart H) (isHermitian_symPart H)
  have hlocal : ∀ i : Fin m,
      localIdx H i < Fintype.card {r : Fin m // eigs H r = eigs H i} := by
    intro i
    let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => eigs H j = eigs H i)
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hlt := (finset_order_enum S).1 i hiS
    have hloc_eq : localIdx H i = (S.filter (fun j : Fin m => j.1 < i.1)).card := by
      unfold localIdx
      exact (card_filter_lt_eq_sum_ite (fun j => eigs H j = eigs H i) i).symm
    rw [hloc_eq, Fintype.card_subtype]
    exact hlt
  by_cases heq : eigs H i₁ = eigs H i₂
  · let c : Fin m → (Fin m → ℝ) := fun j a => specProj H i₁ a j
    let N : Finset (Fin m) := Finset.univ.filter (fun p : Fin m => gsRaw c p ≠ 0)
    have hN_card : N.card = Fintype.card {r : Fin m // eigs H r = eigs H i₁} := by
      rw [gsRaw_card_ne_zero c, eigenspace_finrank_eq H i₁]
    have hlt₁ : localIdx H i₁ < N.card := hN_card ▸ hlocal i₁
    have hlt₂ : localIdx H i₂ < N.card := by
      have hcard_eq : Fintype.card {r : Fin m // eigs H r = eigs H i₂} =
          Fintype.card {r : Fin m // eigs H r = eigs H i₁} :=
        Fintype.card_congr (Equiv.subtypeEquivRight (fun r => by simp [heq]))
      rw [hN_card, ← hcard_eq]
      exact hlocal i₂
    obtain ⟨p₁, hp₁_ne, hrank₁, hpick₁, _⟩ := pickNth_gsRaw_prop c hlt₁
    obtain ⟨p₂, hp₂_ne, hrank₂, hpick₂, _⟩ := pickNth_gsRaw_prop c hlt₂
    have hspec_eq : specProj H i₁ = specProj H i₂ := specProj_congr_eigs H heq
    have hm₁ : measEigVec H i₁ = gsRaw c p₁ := by
      simpa [measEigVec, c] using hpick₁
    have hm₂ : measEigVec H i₂ = gsRaw c p₂ := by
      have hc2 : (fun j a => specProj H i₂ a j) = c := by
        funext j a; rw [← hspec_eq]
      simpa [measEigVec, hc2] using hpick₂
    rw [hm₁, hm₂]
    by_cases h12 : i₁ = i₂
    · subst h12
      have hgs_eq : gsRaw c p₁ = gsRaw c p₂ := hpick₁.symm.trans hpick₂
      rw [← hgs_eq, (gsRaw_dot c p₁ p₁).2 hp₁_ne]
      simp
    · have hloc_ne : localIdx H i₁ ≠ localIdx H i₂ := by
        let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => eigs H j = eigs H i₁)
        have h1S : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, rfl⟩
        have h2S : i₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, heq.symm⟩
        have hne_card := (finset_order_enum S).2.1 i₁ h1S i₂ h2S h12
        have hl1 : localIdx H i₁ = (S.filter (fun j : Fin m => j.1 < i₁.1)).card := by
          unfold localIdx
          exact (card_filter_lt_eq_sum_ite (fun j => eigs H j = eigs H i₁) i₁).symm
        have hl2 : localIdx H i₂ = (S.filter (fun j : Fin m => j.1 < i₂.1)).card := by
          have heq_loc : localIdx H i₂ =
              ∑ j : Fin m, if j.1 < i₂.1 ∧ eigs H j = eigs H i₁ then (1 : ℕ) else 0 := by
            unfold localIdx
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h1 : j.1 < i₂.1 <;> by_cases h2 : eigs H j = eigs H i₁ <;>
              simp [h1, h2, heq]
          rw [heq_loc]
          exact (card_filter_lt_eq_sum_ite (fun j => eigs H j = eigs H i₁) i₂).symm
        rw [hl1, hl2]
        exact hne_card
      have hpne : p₁ ≠ p₂ := by
        intro heqp
        subst heqp
        exact hloc_ne (hrank₁.symm.trans hrank₂)
      rw [(gsRaw_dot c p₁ p₂).1 hpne]
      simp [h12]
  · have h12 : i₁ ≠ i₂ := fun h => heq (by rw [h])
    simp only [h12, ↓reduceIte]
    let c₁ : Fin m → (Fin m → ℝ) := fun j a => specProj H i₁ a j
    let c₂ : Fin m → (Fin m → ℝ) := fun j a => specProj H i₂ a j
    let N₁ : Finset (Fin m) := Finset.univ.filter (fun p : Fin m => gsRaw c₁ p ≠ 0)
    let N₂ : Finset (Fin m) := Finset.univ.filter (fun p : Fin m => gsRaw c₂ p ≠ 0)
    have hlt₁ : localIdx H i₁ < N₁.card := by
      have hcard : N₁.card = Fintype.card {r : Fin m // eigs H r = eigs H i₁} := by
        rw [gsRaw_card_ne_zero c₁, eigenspace_finrank_eq H i₁]
      exact hcard ▸ hlocal i₁
    have hlt₂ : localIdx H i₂ < N₂.card := by
      have hcard : N₂.card = Fintype.card {r : Fin m // eigs H r = eigs H i₂} := by
        rw [gsRaw_card_ne_zero c₂, eigenspace_finrank_eq H i₂]
      exact hcard ▸ hlocal i₂
    obtain ⟨_, _, _, _, hm₁_span⟩ := pickNth_gsRaw_prop c₁ hlt₁
    obtain ⟨_, _, _, _, hm₂_span⟩ := pickNth_gsRaw_prop c₂ hlt₂
    have hm₁_mem : measEigVec H i₁ ∈
        Submodule.span ℝ (Set.range (fun r : {r : Fin m // eigs H r = eigs H i₁} => U₀.col r.1)) := by
      simpa [measEigVec, c₁, eigenspace_span_eq H i₁] using hm₁_span
    have hm₂_mem : measEigVec H i₂ ∈
        Submodule.span ℝ (Set.range (fun r : {r : Fin m // eigs H r = eigs H i₂} => U₀.col r.1)) := by
      simpa [measEigVec, c₂, eigenspace_span_eq H i₂] using hm₂_span
    have hspan_orth :
        ∀ v₁ ∈ Submodule.span ℝ (Set.range (fun r : {r : Fin m // eigs H r = eigs H i₁} => U₀.col r.1)),
        ∀ v₂ ∈ Submodule.span ℝ (Set.range (fun r : {r : Fin m // eigs H r = eigs H i₂} => U₀.col r.1)),
          v₁ ⬝ᵥ v₂ = 0 := by
      intro v₁ hv₁ v₂ hv₂
      induction hv₁ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨r₁, hr₁⟩, rfl⟩ := hx
        induction hv₂ using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨⟨r₂, hr₂⟩, rfl⟩ := hy
          have hrne : r₁ ≠ r₂ := by
            intro h
            subst h
            exact heq (hr₁.symm.trans hr₂)
          have h_entry := congr_fun (congr_fun hU₀tU₀ r₁) r₂
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply', dotProduct,
            Matrix.one_apply, hrne] using h_entry
        | zero => simp
        | add u v _ _ hu hv => simp [dotProduct_add, hu, hv]
        | smul a u _ hu => simp [dotProduct_smul, hu]
      | zero => simp
      | add u v _ _ hu hv => simp [add_dotProduct, hu, hv]
      | smul a u _ hu => simp [smul_dotProduct, hu]
    exact hspan_orth _ hm₁_mem _ hm₂_mem

theorem measU_transpose_mul_self {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (measU H)ᵀ * measU H = 1 := by
  ext i₁ i₂
  have h := measEigVec_dot H i₁ i₂
  simpa [measU, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply] using h

theorem measU_mul_transpose_self {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    measU H * (measU H)ᵀ = 1 :=
  _root_.mul_eq_one_comm.mp (measU_transpose_mul_self H)

theorem measU_spectral {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.IsHermitian) :
    H = measU H * Matrix.diagonal (eigs H) * (measU H)ᵀ := by
  set U₀ := sortedU (symPart H) (isHermitian_symPart H)
  have hHs : symPart H = U₀ * Matrix.diagonal (eigs H) * U₀ᵀ := by
    have h := sortedU_spectral (symPart H) (isHermitian_symPart H)
    rwa [eigs_symPart_eq H] at h
  have hU₀tU₀ := sortedU_transpose_mul_self (symPart H) (isHermitian_symPart H)
  have heig_col : ∀ r : Fin m, symPart H *ᵥ U₀.col r = eigs H r • U₀.col r := by
    intro r
    rw [hHs, ← mulVec_mulVec, ← mulVec_mulVec, ortho_mulVec_col hU₀tU₀ r]
    have hdiag_mul :
        Matrix.diagonal (eigs H) *ᵥ Pi.single r (1 : ℝ) =
          eigs H r • Pi.single r (1 : ℝ) := by
      funext i
      rw [mulVec_diagonal]
      by_cases hir : i = r
      · subst hir; simp
      · simp [hir]
    rw [hdiag_mul, mulVec_smul, mulVec_single_one_eq_col]
  have hmul_col : ∀ i : Fin m, symPart H *ᵥ measEigVec H i = eigs H i • measEigVec H i := by
    intro i
    let c : Fin m → (Fin m → ℝ) := fun j a => specProj H i a j
    let N : Finset (Fin m) := Finset.univ.filter (fun p : Fin m => gsRaw c p ≠ 0)
    have hN_card : N.card = Fintype.card {r : Fin m // eigs H r = eigs H i} := by
      rw [gsRaw_card_ne_zero c, eigenspace_finrank_eq H i]
    let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => eigs H j = eigs H i)
    have hlt_local : localIdx H i < Fintype.card {r : Fin m // eigs H r = eigs H i} := by
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hlt := (finset_order_enum S).1 i hiS
      have hloc_eq : localIdx H i = (S.filter (fun j : Fin m => j.1 < i.1)).card := by
        unfold localIdx
        exact (card_filter_lt_eq_sum_ite (fun j => eigs H j = eigs H i) i).symm
      rw [hloc_eq, Fintype.card_subtype]
      exact hlt
    obtain ⟨_, _, _, _, hm_span⟩ := pickNth_gsRaw_prop c (hN_card ▸ hlt_local)
    have hm_mem : measEigVec H i ∈
        Submodule.span ℝ (Set.range (fun r : {r : Fin m // eigs H r = eigs H i} => U₀.col r.1)) := by
      simpa [measEigVec, c, eigenspace_span_eq H i] using hm_span
    have hspan_eig :
        ∀ v ∈ Submodule.span ℝ (Set.range (fun r : {r : Fin m // eigs H r = eigs H i} => U₀.col r.1)),
          symPart H *ᵥ v = eigs H i • v := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨r, hr⟩, rfl⟩ := hx
        rw [heig_col r, hr]
      | zero => simp
      | add u w _ _ hu hw => rw [mulVec_add, hu, hw, smul_add]
      | smul a u _ hu => rw [mulVec_smul, hu, smul_comm]
    exact hspan_eig _ hm_mem
  have hHM : H * measU H = measU H * Matrix.diagonal (eigs H) := by
    ext a i
    have hcol_a := congr_fun (hmul_col i) a
    rw [symPart_eq_self_of_isHermitian hH] at hcol_a
    simp only [Matrix.mul_apply, measU, Matrix.mulVec, dotProduct, Matrix.diagonal_apply] at hcol_a ⊢
    rw [hcol_a]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  calc
    H = H * 1 := (Matrix.mul_one H).symm
    _ = H * (measU H * (measU H)ᵀ) := by rw [measU_mul_transpose_self H]
    _ = (H * measU H) * (measU H)ᵀ := (Matrix.mul_assoc H _ _).symm
    _ = measU H * Matrix.diagonal (eigs H) * (measU H)ᵀ := by rw [hHM]

/-! ## Section 15: Measurable `waterAlloc`, Measurable `eqDiag`, `optActions` & Theorem 3 (M4 Step 4) -/

private theorem measurable_finset_fold_max {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (s : Finset α) (g : α → Ω → ℝ) (hg : ∀ a ∈ s, Measurable (g a)) (c : ℝ) :
    Measurable (fun x => s.fold max c (fun a => g a x)) := by
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).max
      (ih (fun b hb => hg b (Finset.mem_insert_of_mem hb)))

private theorem measurable_prefixSqrtSum {m : ℕ} (k : ℕ) :
    Measurable (fun H : Matrix (Fin m) (Fin m) ℝ => prefixSqrtSum (eigs H) k) := by
  unfold prefixSqrtSum
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hik : (i : ℕ) < k
  · simp only [hik, ↓reduceIte]
    exact Real.continuous_sqrt.measurable.comp (measurable_eigs_apply i)
  · simp [hik, measurable_const]

private theorem measurable_sqrtNu {m : ℕ} (q : ℕ) (lam : ℝ) :
    Measurable (fun H : Matrix (Fin m) (Fin m) ℝ => sqrtNu q lam (eigs H)) := by
  unfold sqrtNu
  refine measurable_finset_fold_max (Finset.Icc 1 q)
    (fun k H => candidateSqrtNu lam (eigs H) k) (fun k _ => ?_) (0 : ℝ)
  unfold candidateSqrtNu
  exact (measurable_prefixSqrtSum k).div_const (lam + (k : ℝ))

/-- Borel measurability of `H ↦ waterAlloc q lam (eigs H)`. -/
theorem measurable_waterAlloc {m : ℕ} (q : ℕ) (lam : ℝ) :
    Measurable (fun H : Matrix (Fin m) (Fin m) ℝ => waterAlloc q lam (eigs H)) := by
  rw [measurable_pi_iff]
  intro i
  unfold waterAlloc
  by_cases hi : (i : ℕ) < q
  · simp only [hi, ↓reduceIte]
    have hsqrt : Measurable (fun H : Matrix (Fin m) (Fin m) ℝ => Real.sqrt (eigs H i)) :=
      Real.continuous_sqrt.measurable.comp (measurable_eigs_apply i)
    exact ((hsqrt.div (measurable_sqrtNu q lam)).sub measurable_const).max measurable_const
  · simp [hi, measurable_const]

private theorem measurable_matrix_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : Measurable M)
    {i j : Ω → Fin n} (hi : Measurable i) (hj : Measurable j) :
    Measurable (fun x => M x (i x) (j x)) := by
  have hrew : (fun x => M x (i x) (j x)) =
      fun x => ∑ a : Fin n, ∑ b : Fin n, if i x = a ∧ j x = b then M x a b else 0 := by
    funext x
    rw [Finset.sum_eq_single (i x)]
    · rw [Finset.sum_eq_single (j x)]
      · simp
      · intro b _ hbj
        simp [Ne.symm hbj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm hai]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hrew]
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  have hcond : MeasurableSet {x : Ω | i x = a ∧ j x = b} :=
    (measurableSet_eq_fun hi measurable_const).inter (measurableSet_eq_fun hj measurable_const)
  exact Measurable.ite hcond (Matrix.measurable_iff.mp hM a b) measurable_const

private theorem measurable_decide_le {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => decide (f x ≤ g x)) := by
  have hrew : (fun x => decide (f x ≤ g x)) = fun x => if f x ≤ g x then true else false := by
    funext x
    by_cases h : f x ≤ g x <;> simp [h]
  rw [hrew]
  exact Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const

private theorem measurable_firstIdx {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} {p : Fin (k + 1) → Ω → Bool},
      (∀ i, Measurable (p i)) →
      Measurable (fun x => firstIdx (fun i => p i x))
  | 0, p, _ => by
    have hrew : (fun x => firstIdx (fun i => p i x)) = fun _ => (0 : Fin 1) := by
      funext x; rfl
    rw [hrew]
    exact measurable_const
  | k + 1, p, hp => by
    have hrew :
        (fun x => firstIdx (fun i => p i x)) =
          fun x => if p 0 x = true then (0 : Fin (k + 2))
            else (firstIdx (fun i => p i.succ x)).succ := by
      funext x
      simp [firstIdx]
    rw [hrew]
    have hcond : MeasurableSet {x : Ω | p 0 x = true} :=
      (hp 0) (measurableSet_singleton true)
    have hsucc : Measurable (fun x => (firstIdx (fun i => p i.succ x)).succ) :=
      (measurable_of_finite Fin.succ).comp
        (measurable_firstIdx (fun i => hp i.succ))
    exact Measurable.ite hcond measurable_const hsucc

private theorem measurable_swapMat {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (a : Fin n) {b : Ω → Fin n} (hb : Measurable b) :
    Measurable (fun x => swapMat a (b x)) := by
  rw [Matrix.measurable_iff]
  intro r c
  have hrew :
      (fun x => swapMat a (b x) r c) =
        fun x => ∑ p : Fin n, if b x = p then (if r = Equiv.swap a p c then (1 : ℝ) else 0) else 0 := by
    funext x
    rw [Finset.sum_eq_single (b x)]
    · simp [swapMat]
    · intro p _ hpb
      simp [Ne.symm hpb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hrew]
  refine Finset.measurable_sum _ fun p _ => ?_
  exact Measurable.ite (measurableSet_eq_fun hb measurable_const) measurable_const measurable_const

private theorem measurable_rot2 {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {i j : Ω → Fin n} (hi : Measurable i) (hj : Measurable j)
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => rot2 (i x) (j x) (a x) (b x)) := by
  rw [Matrix.measurable_iff]
  intro r c
  unfold rot2
  have heq_ij : MeasurableSet {x : Ω | i x = j x} := measurableSet_eq_fun hi hj
  have hrew :
      (fun x => (if i x = j x then (1 : Matrix (Fin n) (Fin n) ℝ)
        else Matrix.of fun r' c' =>
          if c' = i x then (if r' = i x then a x else if r' = j x then b x else 0)
          else if c' = j x then (if r' = i x then -b x else if r' = j x then a x else 0)
          else (if r' = c' then 1 else 0)) r c) =
        fun x => if i x = j x then (if r = c then (1 : ℝ) else 0)
        else if i x = c then (if i x = r then a x else if j x = r then b x else 0)
        else if j x = c then (if i x = r then -b x else if j x = r then a x else 0)
        else (if r = c then 1 else 0) := by
    funext x
    by_cases hij : i x = j x
    · simp [hij, Matrix.one_apply]
    · simp only [hij, ↓reduceIte, Matrix.of_apply]
      simp only [eq_comm]
  rw [hrew]
  refine Measurable.ite heq_ij measurable_const ?_
  refine Measurable.ite (measurableSet_eq_fun hi measurable_const) ?_ ?_
  · refine Measurable.ite (measurableSet_eq_fun hi measurable_const) ha ?_
    exact Measurable.ite (measurableSet_eq_fun hj measurable_const) hb measurable_const
  · refine Measurable.ite (measurableSet_eq_fun hj measurable_const) ?_ measurable_const
    refine Measurable.ite (measurableSet_eq_fun hi measurable_const) hb.neg ?_
    exact Measurable.ite (measurableSet_eq_fun hj measurable_const) ha measurable_const

private theorem measurable_stepR {k : ℕ} :
    Measurable (stepR (k := k)) := by
  let dbar : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ → ℝ :=
    fun M => M.trace / ((k : ℝ) + 1)
  have hdbar : Measurable dbar :=
    (Finset.measurable_sum _ fun p _ =>
      Matrix.measurable_iff.mp measurable_id p p).div_const ((k : ℝ) + 1)
  let iFn : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ → Fin (k + 1) :=
    fun M => firstIdx (fun p => decide (M p p ≤ dbar M))
  let jFn : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ → Fin (k + 1) :=
    fun M => firstIdx (fun p => decide (dbar M ≤ M p p))
  have hiFn : Measurable iFn :=
    measurable_firstIdx fun p =>
      measurable_decide_le (Matrix.measurable_iff.mp measurable_id p p) hdbar
  have hjFn : Measurable jFn :=
    measurable_firstIdx fun p =>
      measurable_decide_le hdbar (Matrix.measurable_iff.mp measurable_id p p)
  have hMii : Measurable (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => M (iFn M) (iFn M)) :=
    measurable_matrix_eval measurable_id hiFn hiFn
  have hMjj : Measurable (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => M (jFn M) (jFn M)) :=
    measurable_matrix_eval measurable_id hjFn hjFn
  have hMij : Measurable (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => M (iFn M) (jFn M)) :=
    measurable_matrix_eval measurable_id hiFn hjFn
  have hΔ : Measurable (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ =>
      (M (iFn M) (jFn M)) ^ 2 - (M (jFn M) (jFn M) - dbar M) * (M (iFn M) (iFn M) - dbar M)) :=
    (hMij.pow_const 2).sub ((hMjj.sub hdbar).mul (hMii.sub hdbar))
  have hs : Measurable (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ =>
      (-M (iFn M) (jFn M) + Real.sqrt ((M (iFn M) (jFn M)) ^ 2 -
        (M (jFn M) (jFn M) - dbar M) * (M (iFn M) (iFn M) - dbar M))) /
        (M (jFn M) (jFn M) - dbar M)) :=
    ((hMij.neg).add (Real.continuous_sqrt.measurable.comp hΔ)).div (hMjj.sub hdbar)
  have hr : Measurable (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => Real.sqrt (1 + (
      (-M (iFn M) (jFn M) + Real.sqrt ((M (iFn M) (jFn M)) ^ 2 -
        (M (jFn M) (jFn M) - dbar M) * (M (iFn M) (iFn M) - dbar M))) /
        (M (jFn M) (jFn M) - dbar M)) ^ 2)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.add (hs.pow_const 2))
  unfold stepR
  dsimp only
  change Measurable (fun M =>
    if M (iFn M) (iFn M) = dbar M then swapMat 0 (iFn M)
    else if M (jFn M) (jFn M) = dbar M then swapMat 0 (jFn M)
    else
      rot2 (iFn M) (jFn M)
        (1 / Real.sqrt (1 + ((-M (iFn M) (jFn M) + Real.sqrt ((M (iFn M) (jFn M)) ^ 2 -
          (M (jFn M) (jFn M) - dbar M) * (M (iFn M) (iFn M) - dbar M))) /
          (M (jFn M) (jFn M) - dbar M)) ^ 2))
        (((-M (iFn M) (jFn M) + Real.sqrt ((M (iFn M) (jFn M)) ^ 2 -
          (M (jFn M) (jFn M) - dbar M) * (M (iFn M) (iFn M) - dbar M))) /
          (M (jFn M) (jFn M) - dbar M)) /
          Real.sqrt (1 + ((-M (iFn M) (jFn M) + Real.sqrt ((M (iFn M) (jFn M)) ^ 2 -
            (M (jFn M) (jFn M) - dbar M) * (M (iFn M) (iFn M) - dbar M))) /
            (M (jFn M) (jFn M) - dbar M)) ^ 2)) * swapMat 0 (iFn M))
  refine Measurable.ite (measurableSet_eq_fun hMii hdbar) (measurable_swapMat 0 hiFn) ?_
  refine Measurable.ite (measurableSet_eq_fun hMjj hdbar) (measurable_swapMat 0 hjFn) ?_
  exact measurable_matrix_mul
    (measurable_rot2 hiFn hjFn (measurable_const.div hr) (hs.div hr))
    (measurable_swapMat 0 hiFn)

private theorem measurable_blockDiag1 {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {Q : Ω → Matrix (Fin k) (Fin k) ℝ} (hQ : Measurable Q) :
    Measurable (fun x => blockDiag1 (Q x)) := by
  rw [Matrix.measurable_iff]
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [blockDiag1, measurable_const]
    | succ j' => simp [blockDiag1, measurable_const]
  | succ i' =>
    cases j using Fin.cases with
    | zero => simp [blockDiag1, measurable_const]
    | succ j' =>
      simpa [blockDiag1] using Matrix.measurable_iff.mp hQ i' j'

/-- Borel measurability of constructive equal-diagonalization `eqDiag`. -/
theorem measurable_eqDiag :
    ∀ {k : ℕ}, Measurable (eqDiag (k := k))
  | 0 => by
    have hrew : (eqDiag (k := 0)) = fun _ => (1 : Matrix (Fin 0) (Fin 0) ℝ) := by
      funext M; rfl
    rw [hrew]
    exact measurable_const
  | k + 1 => by
    have hrew : (eqDiag (k := k + 1)) = fun M =>
        stepR M * blockDiag1 (eqDiag (((stepR M)ᵀ * M * stepR M).submatrix Fin.succ Fin.succ)) := by
      funext M; rfl
    rw [hrew]
    have hM1 : Measurable (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ =>
        (stepR M)ᵀ * M * stepR M) :=
      measurable_matrix_mul
        (measurable_matrix_mul (measurable_matrix_transpose measurable_stepR) measurable_id)
        measurable_stepR
    have hsub : Measurable (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ =>
        ((stepR M)ᵀ * M * stepR M).submatrix Fin.succ Fin.succ) := by
      rw [Matrix.measurable_iff]
      intro i j
      simpa [Matrix.submatrix_apply] using Matrix.measurable_iff.mp hM1 i.succ j.succ
    exact measurable_matrix_mul measurable_stepR
      (measurable_blockDiag1 ((measurable_eqDiag (k := k)).comp hsub))

/-- Constructive Borel-measurable optimal batch action matrix `optActions m K σ H`. -/
noncomputable def optActions (m K : ℕ) (σ : ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin K) ℝ :=
  specPadA (K := K) σ (measU H) (waterAlloc (min K m) ((K : ℝ) / σ ^ 2) (eigs H))

/-- Borel measurability of `optActions m K σ`. -/
theorem measurable_optActions (m K : ℕ) (σ : ℝ) :
    Measurable (optActions m K σ) := by
  unfold optActions specPadA specPadM0
  have hA0 : Measurable (fun H : Matrix (Fin m) (Fin m) ℝ =>
      specPadA0 (K := K) σ (measU H) (waterAlloc (min K m) ((K : ℝ) / σ ^ 2) (eigs H))) := by
    rw [Matrix.measurable_iff]
    intro i t
    unfold specPadA0
    by_cases ht : (t : ℕ) < min K m
    · simp only [ht, ↓reduceDIte]
      have hws : Measurable (fun H : Matrix (Fin m) (Fin m) ℝ =>
          waterAlloc (min K m) ((K : ℝ) / σ ^ 2) (eigs H)
            ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩) :=
        (measurable_pi_iff.mp (measurable_waterAlloc (min K m) ((K : ℝ) / σ ^ 2))) _
      have hsqrt : Measurable (fun H : Matrix (Fin m) (Fin m) ℝ =>
          Real.sqrt (σ ^ 2 * waterAlloc (min K m) ((K : ℝ) / σ ^ 2) (eigs H)
            ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩)) :=
        Real.continuous_sqrt.measurable.comp (measurable_const.mul hws)
      have hU : Measurable (fun H : Matrix (Fin m) (Fin m) ℝ =>
          measU H i ⟨t.1, lt_of_lt_of_le ht (min_le_right K m)⟩) :=
        Matrix.measurable_iff.mp measurable_measU i _
      exact hsqrt.mul hU
    · simp [ht, measurable_const]
  have hM0 : Measurable (fun H : Matrix (Fin m) (Fin m) ℝ =>
      (specPadA0 (K := K) σ (measU H) (waterAlloc (min K m) ((K : ℝ) / σ ^ 2) (eigs H)))ᵀ *
        specPadA0 (K := K) σ (measU H) (waterAlloc (min K m) ((K : ℝ) / σ ^ 2) (eigs H))) :=
    measurable_matrix_mul (measurable_matrix_transpose hA0) hA0
  exact measurable_matrix_mul hA0 (measurable_eqDiag.comp hM0)

/-- **Theorem 3 (`measurable_water_policy`)**: The constructive deterministic policy
`optActions m K σ` is Borel measurable on `Matrix (Fin m) (Fin m) ℝ` and attains the exact
rank-truncated water-filling optimum `waterValue (min K m) ((K : ℝ) / σ ^ 2) (eigs H)` with
unit-ball columns for every PSD `H`. -/
theorem measurable_water_policy {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    {σ : ℝ} (hσ : 0 < σ) :
    Measurable (optActions m K σ) ∧
    ∀ H : Matrix (Fin m) (Fin m) ℝ, H.PosSemidef →
      (∀ t : Fin K, ∑ i : Fin m, (optActions m K σ H i t) ^ 2 ≤ 1) ∧
      matGain H ((1 / σ ^ 2) • (optActions m K σ H * (optActions m K σ H)ᵀ)) =
        waterValue (min K m) ((K : ℝ) / σ ^ 2) (eigs H) := by
  refine ⟨measurable_optActions m K σ, ?_⟩
  intro H hH
  let _ := hm
  set lam : ℝ := (K : ℝ) / σ ^ 2
  set q : ℕ := min K m
  set s := waterAlloc q lam (eigs H)
  have hlam : 0 ≤ lam := by positivity
  have hpad := realizable_of_spectral_pad hK hσ
    (measU_transpose_mul_self H)
    (waterAlloc_nonneg q lam (eigs H))
    (fun i hi => waterAlloc_eq_zero_of_ge hi)
    (waterAlloc_sum_le q hlam (eigs_antitone H))
  refine ⟨hpad.1, ?_⟩
  unfold optActions
  rw [matGain_eq_sum_of_same_basis
    (measU_transpose_mul_self H)
    (measU_mul_transpose_self H)
    (measU_spectral H hH.isHermitian)
    hpad.2
    (waterAlloc_nonneg q lam (eigs H))]
  rfl

#print axioms Stage7.RankTraceBatch.measurable_water_policy

/-! ## Section 16: Batch Amortization, Non-Scalar Strictness & Direction Mismatch (M5) -/

/-- **Theorem 4 (`adaptive_isotropic_ratio`)**: Exact guided rank-1 vs. blind isotropic
matrix water-filling comparison. For any `CM > 0`, `m ≥ 1`, `K ≥ 1`, `σ > 0`, `q = min K m`,
and `lam = K / σ²`:
1. Every vector `h` with `‖h‖² = CM` yields `waterValue q lam (eigs (vecMulVec h h)) = CM * f lam`
   and exact realizable `matGain` attainment `CM * f lam` by a column-norm-bounded `m × K` matrix.
2. Isotropic prior `H_iso = (CM / m) • 1` has `waterValue q lam (eigs H_iso) = CM * (q / m) * f (lam / q)`,
   also attained by a column-norm-bounded `m × K` matrix `A`.
3. The adaptive-to-blind gain ratio equals `(m * (q + lam)) / (q * (1 + lam))`. -/
theorem adaptive_isotropic_ratio {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    {σ CM : ℝ} (hσ : 0 < σ) (hCM : 0 < CM) :
    let q := min K m
    let lam := (K : ℝ) / σ ^ 2
    let H_iso : Matrix (Fin m) (Fin m) ℝ := (CM / (m : ℝ)) • 1
    (∀ h : Fin m → ℝ, h ⬝ᵥ h = CM →
      waterValue q lam (eigs (vecMulVec h h)) = CM * f lam ∧
      (∃ A : Matrix (Fin m) (Fin K) ℝ,
        (∀ t : Fin K, ∑ i : Fin m, (A i t) ^ 2 ≤ 1) ∧
        matGain (vecMulVec h h) ((1 / σ ^ 2) • (A * Aᵀ)) = CM * f lam)) ∧
    waterValue q lam (eigs H_iso) = CM * ((q : ℝ) / (m : ℝ)) * f (lam / (q : ℝ)) ∧
    (∃ A : Matrix (Fin m) (Fin K) ℝ,
      (∀ t : Fin K, ∑ i : Fin m, (A i t) ^ 2 ≤ 1) ∧
      matGain H_iso ((1 / σ ^ 2) • (A * Aᵀ)) =
        CM * ((q : ℝ) / (m : ℝ)) * f (lam / (q : ℝ))) ∧
    (CM * f lam) / (CM * ((q : ℝ) / (m : ℝ)) * f (lam / (q : ℝ))) =
      ((m : ℝ) * ((q : ℝ) + lam)) / ((q : ℝ) * (1 + lam)) := by
  intro q lam H_iso
  have hq_pos : 1 ≤ q := le_min hK hm
  have hqm : q ≤ m := min_le_right K m
  have hlam_pos : 0 < lam := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by positivity
  -- Part 1: Guided rank-1 `vecMulVec h h`
  have hGuided : ∀ h : Fin m → ℝ, h ⬝ᵥ h = CM →
      waterValue q lam (eigs (vecMulVec h h)) = CM * f lam ∧
      (∃ A : Matrix (Fin m) (Fin K) ℝ,
        (∀ t : Fin K, ∑ i : Fin m, (A i t) ^ 2 ≤ 1) ∧
        matGain (vecMulVec h h) ((1 / σ ^ 2) • (A * Aᵀ)) = CM * f lam) := by
    intro h hh
    let H : Matrix (Fin m) (Fin m) ℝ := vecMulVec h h
    have hstar : star h = h := funext fun i => star_trivial (h i)
    have hH_psd : H.PosSemidef := by
      simpa [H, hstar] using Matrix.posSemidef_vecMulVec_self_star h
    have hH_rk : H.rank ≤ 1 := Matrix.rank_vecMulVec_le h h
    have heig_zero : ∀ i : Fin m, i ≠ ⟨0, hm⟩ → eigs H i = 0 := fun i hi =>
      eigs_eq_zero_of_rank_le hH_psd hH_rk (by
        have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
        omega)
    have htr : H.trace = CM := by
      simpa [H, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct] using hh
    have heig_0 : eigs H ⟨0, hm⟩ = CM := by
      have hsum : ∑ i : Fin m, eigs H i = eigs H ⟨0, hm⟩ := by
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · intro i _ hi; exact heig_zero i hi
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [← hsum, ← trace_eq_sum_eigs H, htr]
    obtain ⟨kstar, hk1, hkmin, _, hiff, _, _, hval, _⟩ :=
      waterValue_closed_form_of_pos hm hq_pos hlam_pos
        (eigs_antitone H) (eigs_nonneg hH_psd) (by rw [heig_0]; exact hCM)
    have hkstar_eq : kstar = 1 := by
      by_contra hne
      have h1lt : 1 < kstar := lt_of_le_of_ne hk1 (Ne.symm hne)
      have hm1 : 1 < m := lt_of_lt_of_le h1lt (hkmin.trans (min_le_right q m))
      let i1 : Fin m := ⟨1, hm1⟩
      have hi1_ne : i1 ≠ ⟨0, hm⟩ := fun heq => by
        have hval0 : (i1 : ℕ) = 0 := congrArg (@Fin.val m) heq
        dsimp [i1] at hval0
        omega
      have hlt_nu : sqrtNu q lam (eigs H) < Real.sqrt (eigs H i1) :=
        ((hiff i1).1 h1lt).2
      rw [heig_zero i1 hi1_ne, Real.sqrt_zero] at hlt_nu
      linarith [sqrtNu_nonneg q lam (eigs H)]
    have hwv : waterValue q lam (eigs H) = CM * f lam := by
      rw [hval, hkstar_eq]
      have hsum_d : ∑ i : Fin m, (if (i : ℕ) < 1 then eigs H i else 0) = CM := by
        rw [Finset.sum_eq_single ⟨0, hm⟩]
        · simp [heig_0]
        · intro i _ hi
          have hni : ¬((i : ℕ) < 1) := by
            have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
            omega
          simp [hni]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum_d, prefixSqrtSum_one hm (eigs H), heig_0, Real.sq_sqrt hCM.le]
      unfold f
      have hden1 : lam + 1 ≠ 0 := by positivity
      have hden2 : 1 + lam ≠ 0 := by positivity
      field_simp
      ring
    obtain ⟨A, hA_col, hA_gain⟩ := (truncated_water_max_attained hK hσ H hH_psd).2.2
    refine ⟨hwv, A, hA_col, ?_⟩
    rw [hA_gain]
    exact hwv
  -- Part 2: Blind isotropic `H_iso = (CM / m) • 1`
  have hc_pos : 0 < CM / (m : ℝ) := by positivity
  have hHiso_psd : H_iso.PosSemidef := Matrix.PosSemidef.one.smul hc_pos.le
  have hHiso_herm : H_iso.IsHermitian := hHiso_psd.isHermitian
  have heig_iso : ∀ i : Fin m, eigs H_iso i = CM / (m : ℝ) := by
    set U := sortedU H_iso hHiso_herm
    have hspec := sortedU_spectral H_iso hHiso_herm
    have hdiag : Matrix.diagonal (eigs H_iso) =
        Matrix.diagonal (fun _ : Fin m => CM / (m : ℝ)) := by
      calc Matrix.diagonal (eigs H_iso)
        = (Uᵀ * U) * Matrix.diagonal (eigs H_iso) * (Uᵀ * U) := by
            rw [sortedU_transpose_mul_self H_iso hHiso_herm, Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (U * Matrix.diagonal (eigs H_iso) * Uᵀ) * U := by
            simp only [Matrix.mul_assoc]
        _ = Uᵀ * H_iso * U := by rw [← hspec]
        _ = (CM / (m : ℝ)) • (Uᵀ * U) := by
            simp only [H_iso, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = (CM / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
            rw [sortedU_transpose_mul_self H_iso hHiso_herm]
        _ = Matrix.diagonal (fun _ : Fin m => CM / (m : ℝ)) := by
            ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply]
    intro i
    simpa [Matrix.diagonal_apply] using congr_fun (congr_fun hdiag i) i
  have hpq : prefixSqrtSum (eigs H_iso) q = (q : ℝ) * Real.sqrt (CM / (m : ℝ)) := by
    unfold prefixSqrtSum
    simp_rw [heig_iso]
    calc (∑ i : Fin m, if (i : ℕ) < q then Real.sqrt (CM / (m : ℝ)) else 0)
      = (∑ i : Fin m, if (i : ℕ) < q then (1 : ℝ) else 0) * Real.sqrt (CM / (m : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = (q : ℝ) * Real.sqrt (CM / (m : ℝ)) := by rw [sum_ite_lt_one_of_le hqm]
  obtain ⟨kstar, _, _, _, _, _, _, hval_iso, huniq_iso⟩ :=
    waterValue_closed_form_of_pos hm hq_pos hlam_pos
      (eigs_antitone H_iso) (eigs_nonneg hHiso_psd) (by rw [heig_iso]; exact hc_pos)
  have hq_kstar : q = kstar := by
    refine huniq_iso q hq_pos (by rw [min_eq_left hqm]) ?_ ?_
    · intro i _
      unfold candidateSqrtNu
      rw [hpq, heig_iso i, div_lt_iff₀ (by positivity)]
      nlinarith [Real.sqrt_pos.mpr hc_pos]
    · intro i hi1 hi2
      omega
  have hIso_val : waterValue q lam (eigs H_iso) =
      CM * ((q : ℝ) / (m : ℝ)) * f (lam / (q : ℝ)) := by
    rw [hval_iso, ← hq_kstar, hpq]
    have hsum_iso : ∑ i : Fin m, (if (i : ℕ) < q then eigs H_iso i else 0) =
        (q : ℝ) * (CM / (m : ℝ)) := by
      simp_rw [heig_iso]
      calc (∑ i : Fin m, if (i : ℕ) < q then CM / (m : ℝ) else 0)
        = (∑ i : Fin m, if (i : ℕ) < q then (1 : ℝ) else 0) * (CM / (m : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        _ = (q : ℝ) * (CM / (m : ℝ)) := by rw [sum_ite_lt_one_of_le hqm]
    rw [hsum_iso, mul_pow, Real.sq_sqrt hc_pos.le]
    unfold f
    have hden_lq : lam + (q : ℝ) ≠ 0 := by positivity
    have hden_1lq : 1 + lam / (q : ℝ) ≠ 0 := by positivity
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := hq_rpos.ne'
    field_simp
    ring
  obtain ⟨A_iso, hA_iso_col, hA_iso_gain⟩ :=
    (truncated_water_max_attained hK hσ H_iso hHiso_psd).2.2
  have hIso_att : ∃ A : Matrix (Fin m) (Fin K) ℝ,
      (∀ t : Fin K, ∑ i : Fin m, (A i t) ^ 2 ≤ 1) ∧
      matGain H_iso ((1 / σ ^ 2) • (A * Aᵀ)) =
        CM * ((q : ℝ) / (m : ℝ)) * f (lam / (q : ℝ)) := by
    refine ⟨A_iso, hA_iso_col, ?_⟩
    rw [hA_iso_gain, hIso_val]
  -- Part 3: Exact ratio
  have hRatio : (CM * f lam) / (CM * ((q : ℝ) / (m : ℝ)) * f (lam / (q : ℝ))) =
      ((m : ℝ) * ((q : ℝ) + lam)) / ((q : ℝ) * (1 + lam)) := by
    unfold f
    have hCM_ne : CM ≠ 0 := hCM.ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := hq_rpos.ne'
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    have h1 : 1 + lam ≠ 0 := by positivity
    have h2 : 1 + lam / (q : ℝ) ≠ 0 := by positivity
    have h3 : (q : ℝ) + lam ≠ 0 := by positivity
    field_simp
  exact ⟨hGuided, hIso_val, hIso_att, hRatio⟩

/-- Prefix dominance for antitone sequences: `t * ∑_{i < n} d_i ≤ n * ∑_{i < t} d_i`
whenever `t ≤ n ≤ m`. -/
private theorem antitone_prefix_mul_le {m t n : ℕ} (htn : t ≤ n) (hnm : n ≤ m)
    {d : Fin m → ℝ} (hd : Antitone d) :
    (t : ℝ) * (∑ i : Fin m, if (i : ℕ) < n then d i else 0) ≤
      (n : ℝ) * (∑ i : Fin m, if (i : ℕ) < t then d i else 0) := by
  rcases eq_or_lt_of_le htn with rfl | htn_lt
  · exact le_rfl
  · have htm : t < m := lt_of_lt_of_le htn_lt hnm
    let d_cut : ℝ := d ⟨t, htm⟩
    let S_t : ℝ := ∑ i : Fin m, if (i : ℕ) < t then d i else 0
    let S_n : ℝ := ∑ i : Fin m, if (i : ℕ) < n then d i else 0
    have hlow : (t : ℝ) * d_cut ≤ S_t := by
      calc (t : ℝ) * d_cut
        = (∑ i : Fin m, if (i : ℕ) < t then (1 : ℝ) else 0) * d_cut := by
            rw [sum_ite_lt_one_of_le (htn.trans hnm)]
        _ = ∑ i : Fin m, if (i : ℕ) < t then d_cut else 0 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        _ ≤ S_t := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with hi
            · exact hd (Fin.mk_le_mk.mpr hi.le)
            · exact le_rfl
    have hhigh : S_n - S_t ≤ ((n : ℝ) - (t : ℝ)) * d_cut := by
      have hdiff : S_n - S_t = ∑ i : Fin m, if t ≤ (i : ℕ) ∧ (i : ℕ) < n then d i else 0 := by
        dsimp [S_n, S_t]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : (i : ℕ) < t
        · have h2 : (i : ℕ) < n := lt_trans h1 htn_lt
          simp [h1, h2]
        · by_cases h2 : (i : ℕ) < n
          · have h3 : t ≤ (i : ℕ) ∧ (i : ℕ) < n := ⟨Nat.le_of_not_lt h1, h2⟩
            simp [h1, h2, h3]
          · simp [h1, h2]
      have hcnt : ((n : ℝ) - (t : ℝ)) =
          ∑ i : Fin m, if t ≤ (i : ℕ) ∧ (i : ℕ) < n then (1 : ℝ) else 0 := by
        have h1 := sum_ite_lt_one_of_le hnm
        have h2 := sum_ite_lt_one_of_le (htn.trans hnm)
        rw [← h1, ← h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases ha : (i : ℕ) < t
        · have hb : (i : ℕ) < n := lt_trans ha htn_lt
          simp [ha, hb]
        · by_cases hb : (i : ℕ) < n
          · have hc : t ≤ (i : ℕ) ∧ (i : ℕ) < n := ⟨Nat.le_of_not_lt ha, hb⟩
            simp [ha, hb, hc]
          · simp [ha, hb]
      rw [hdiff, hcnt, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hi
      · simp only [one_mul]
        exact hd (Fin.mk_le_mk.mpr hi.1)
      · simp only [zero_mul, le_rfl]
    have h1 : (t : ℝ) * (S_n - S_t) ≤ (t : ℝ) * (((n : ℝ) - (t : ℝ)) * d_cut) :=
      mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg t)
    have hnt : 0 ≤ (n : ℝ) - (t : ℝ) := by
      have : (t : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr htn
      linarith
    have h2 : ((n : ℝ) - (t : ℝ)) * ((t : ℝ) * d_cut) ≤ ((n : ℝ) - (t : ℝ)) * S_t :=
      mul_le_mul_of_nonneg_left hlow hnt
    linarith

/-- Rank-truncated water-filling lower bound for any PSD matrix `H` of rank at most `n ≤ m`. -/
theorem waterValue_ge_of_rank_le {m q n : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hnm : n ≤ m) {lam : ℝ} (hlam : 0 ≤ lam)
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosSemidef) (hRk : H.rank ≤ n) :
    let t := min n q
    waterValue q lam (eigs H) ≥ H.trace * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam)) := by
  intro t
  let _ := hm
  let d : Fin m → ℝ := eigs H
  have ht_pos : 1 ≤ t := le_min hn hq
  have htn : t ≤ n := min_le_left n q
  have htq : t ≤ q := min_le_right n q
  have htm : t ≤ m := htn.trans hnm
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_rpos : (0 : ℝ) < (t : ℝ) := by positivity
  have htr_eq : H.trace = ∑ i : Fin m, if (i : ℕ) < n then d i else 0 := by
    rw [trace_eq_sum_eigs H]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · exact eigs_eq_zero_of_rank_le hH hRk (Nat.le_of_not_lt hi)
  have hprefix : (t : ℝ) * H.trace ≤ (n : ℝ) * (∑ i : Fin m, if (i : ℕ) < t then d i else 0) := by
    rw [htr_eq]
    exact antitone_prefix_mul_le htn hnm (eigs_antitone H)
  have htrace_le : H.trace * ((t : ℝ) / (n : ℝ)) ≤ ∑ i : Fin m, if (i : ℕ) < t then d i else 0 := by
    rw [show H.trace * ((t : ℝ) / (n : ℝ)) = ((t : ℝ) * H.trace) / (n : ℝ) by ring]
    exact (div_le_iff₀ hn_rpos).2 (by linarith)
  let s_trial : Fin m → ℝ := fun i => if (i : ℕ) < t then lam / (t : ℝ) else 0
  have hs_nonneg : ∀ i : Fin m, 0 ≤ s_trial i := fun i => by
    dsimp [s_trial]; split_ifs <;> positivity
  have hs_sum : ∑ i : Fin m, s_trial i ≤ lam := by
    have hsum_eq : ∑ i : Fin m, s_trial i =
        (∑ i : Fin m, if (i : ℕ) < t then (1 : ℝ) else 0) * (lam / (t : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by
        dsimp [s_trial]; split_ifs <;> ring
    rw [hsum_eq, sum_ite_lt_one_of_le htm]
    have ht_ne : (t : ℝ) ≠ 0 := ht_rpos.ne'
    rw [show (t : ℝ) * (lam / (t : ℝ)) = lam by field_simp]
  have hs_trunc : ∀ i : Fin m, q ≤ (i : ℕ) → s_trial i = 0 := fun i hi => by
    dsimp [s_trial]
    have hnot : ¬((i : ℕ) < t) := by omega
    simp [hnot]
  have hopt := waterAlloc_optimal q hlam (eigs_antitone H) (eigs_nonneg hH)
    hs_nonneg hs_sum hs_trunc
  have hf_trial : f (lam / (t : ℝ)) = lam / ((t : ℝ) + lam) := by
    unfold f
    have ht_ne : (t : ℝ) ≠ 0 := ht_rpos.ne'
    have h1 : 1 + lam / (t : ℝ) ≠ 0 := by positivity
    have h2 : (t : ℝ) + lam ≠ 0 := by positivity
    field_simp
  have hsum_val : ∑ i : Fin m, d i * f (s_trial i) =
      (∑ i : Fin m, if (i : ℕ) < t then d i else 0) * (lam / ((t : ℝ) + lam)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [s_trial]
    split_ifs with hi
    · rw [hf_trial]
    · simp [f_zero]
  have hmul : H.trace * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam)) ≤
      (∑ i : Fin m, if (i : ℕ) < t then d i else 0) * (lam / ((t : ℝ) + lam)) :=
    mul_le_mul_of_nonneg_right htrace_le (by positivity)
  linarith

/-- **Theorem 5a (`batch_finite_rank_bound`)**: For any batch of `Nq ≥ 1` vectors
`h : Fin Nq → (Fin m → ℝ)`, the empirical second-moment matrix `Hhat` is PSD of rank at most
`n = min Nq m`, satisfies the pathwise water-filling lower bound
`waterValue q lam (eigs Hhat) ≥ Hhat.trace * (t / n) * (lam / (t + lam))` (with `t = min n q`),
and when `0 < Hhat.trace` strictly beats the isotropic blind baseline by at least
`(m * (q + lam)) / (q * (n + lam))` (if `n ≤ q`) or `m / n` (if `q ≤ n`). -/
theorem batch_finite_rank_bound {m K Nq : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) (hNq : 1 ≤ Nq)
    {σ : ℝ} (hσ : 0 < σ) (h : Fin Nq → (Fin m → ℝ)) :
    let q := min K m
    let lam := (K : ℝ) / σ ^ 2
    let n := min Nq m
    let t := min n q
    let Hhat : Matrix (Fin m) (Fin m) ℝ := (1 / (Nq : ℝ)) • ∑ r : Fin Nq, vecMulVec (h r) (h r)
    Hhat.PosSemidef ∧ Hhat.rank ≤ n ∧
    waterValue q lam (eigs Hhat) ≥ Hhat.trace * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam)) ∧
    (0 < Hhat.trace →
      let blind := Hhat.trace * ((q : ℝ) / (m : ℝ)) * (lam / ((q : ℝ) + lam))
      (n ≤ q → waterValue q lam (eigs Hhat) / blind ≥
        ((m : ℝ) * ((q : ℝ) + lam)) / ((q : ℝ) * ((n : ℝ) + lam))) ∧
      (q ≤ n → waterValue q lam (eigs Hhat) / blind ≥ (m : ℝ) / (n : ℝ))) := by
  intro q lam n t Hhat
  have hHhat_psd : Hhat.PosSemidef := by
    have hsum_psd : (∑ r : Fin Nq, vecMulVec (h r) (h r)).PosSemidef := by
      refine Finset.sum_induction _ (fun M : Matrix (Fin m) (Fin m) ℝ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun r _ => ?_
      have hstar : star (h r) = h r := funext fun i => star_trivial (h r i)
      simpa [hstar] using Matrix.posSemidef_vecMulVec_self_star (h r)
    exact hsum_psd.smul (by positivity)
  have hHhat_rk : Hhat.rank ≤ n := by
    dsimp [Hhat]
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by positivity))]
    refine le_min ?_ (Matrix.rank_le_height _)
    calc (∑ r : Fin Nq, vecMulVec (h r) (h r)).rank
      ≤ ∑ r : Fin Nq, (vecMulVec (h r) (h r)).rank := rank_sum_le Finset.univ _
      _ ≤ ∑ _r : Fin Nq, 1 := Finset.sum_le_sum fun r _ => Matrix.rank_vecMulVec_le (h r) (h r)
      _ = Nq := by simp
  have hq_pos : 1 ≤ q := le_min hK hm
  have hn_pos : 1 ≤ n := le_min hNq hm
  have hnm : n ≤ m := min_le_right Nq m
  have hlam_pos : 0 < lam := by positivity
  have hbound : waterValue q lam (eigs Hhat) ≥
      Hhat.trace * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam)) :=
    waterValue_ge_of_rank_le hm hq_pos hn_pos hnm hlam_pos.le hHhat_psd hHhat_rk
  refine ⟨hHhat_psd, hHhat_rk, hbound, ?_⟩
  intro hTr blind
  have hblind_pos : 0 < blind := by
    dsimp [blind]
    positivity
  have hdiv : waterValue q lam (eigs Hhat) / blind ≥
      (Hhat.trace * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam))) / blind :=
    div_le_div_of_nonneg_right hbound hblind_pos.le
  refine ⟨?_, ?_⟩
  · intro hnq
    have ht_eq : t = n := min_eq_left hnq
    have hsimp : (Hhat.trace * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam))) / blind =
        ((m : ℝ) * ((q : ℝ) + lam)) / ((q : ℝ) * ((n : ℝ) + lam)) := by
      rw [ht_eq]
      dsimp [blind]
      have hTr_ne : Hhat.trace ≠ 0 := hTr.ne'
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'
      have h1 : (q : ℝ) + lam ≠ 0 := by positivity
      have h2 : (n : ℝ) + lam ≠ 0 := by positivity
      field_simp
    linarith
  · intro hqn
    have ht_eq : t = q := min_eq_right hqn
    have hsimp : (Hhat.trace * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam))) / blind =
        (m : ℝ) / (n : ℝ) := by
      rw [ht_eq]
      dsimp [blind]
      have hTr_ne : Hhat.trace ≠ 0 := hTr.ne'
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'
      have h1 : (q : ℝ) + lam ≠ 0 := by positivity
      field_simp
    linarith

/-- **Theorem 5b (`batch_finite_rank_expectation_ratio`)**: Ensemble expectation corollary over
probability weights `p : Fin B → ℝ` (`p b ≥ 0`, `∑ b, p b = 1`) for PSD matrices `Hhat b` of
rank at most `n ≤ m` with positive expected trace `CM = ∑ b, p b * (Hhat b).trace > 0`. -/
theorem batch_finite_rank_expectation_ratio {m K n B : ℕ}
    (hm : 1 ≤ m) (hK : 1 ≤ K) (hn : 1 ≤ n) (hnm : n ≤ m)
    {σ : ℝ} (hσ : 0 < σ)
    (p : Fin B → ℝ) (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b : Fin B, p b = 1)
    (Hhat : Fin B → Matrix (Fin m) (Fin m) ℝ)
    (hH_psd : ∀ b, (Hhat b).PosSemidef)
    (hH_rk : ∀ b, (Hhat b).rank ≤ n)
    (hCM : 0 < ∑ b : Fin B, p b * (Hhat b).trace) :
    let q := min K m
    let lam := (K : ℝ) / σ ^ 2
    let CM := ∑ b : Fin B, p b * (Hhat b).trace
    let blind := CM * ((q : ℝ) / (m : ℝ)) * (lam / ((q : ℝ) + lam))
    let expVal := ∑ b : Fin B, p b * waterValue q lam (eigs (Hhat b))
    (n ≤ q → expVal / blind ≥ ((m : ℝ) * ((q : ℝ) + lam)) / ((q : ℝ) * ((n : ℝ) + lam))) ∧
    (q ≤ n → expVal / blind ≥ (m : ℝ) / (n : ℝ)) := by
  intro q lam CM blind expVal
  let _ := hp_sum
  set t : ℕ := min n q
  have hq_pos : 1 ≤ q := le_min hK hm
  have hlam_pos : 0 < lam := by positivity
  have hexp_ge : expVal ≥ CM * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam)) := by
    calc CM * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam))
      = (∑ b : Fin B, p b * (Hhat b).trace) * (((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam))) := by
          dsimp [CM]; ring
      _ = ∑ b : Fin B, p b * ((Hhat b).trace * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ ∑ b : Fin B, p b * waterValue q lam (eigs (Hhat b)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact mul_le_mul_of_nonneg_left
            (waterValue_ge_of_rank_le hm hq_pos hn hnm hlam_pos.le (hH_psd b) (hH_rk b))
            (hp_nonneg b)
  have hblind_pos : 0 < blind := by
    dsimp [blind]
    positivity
  have hdiv : expVal / blind ≥ (CM * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam))) / blind :=
    div_le_div_of_nonneg_right hexp_ge hblind_pos.le
  refine ⟨?_, ?_⟩
  · intro hnq
    have ht_eq : t = n := min_eq_left hnq
    have hsimp : (CM * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam))) / blind =
        ((m : ℝ) * ((q : ℝ) + lam)) / ((q : ℝ) * ((n : ℝ) + lam)) := by
      rw [ht_eq]
      dsimp [blind]
      have hCM_ne : CM ≠ 0 := hCM.ne'
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'
      have h1 : (q : ℝ) + lam ≠ 0 := by positivity
      have h2 : (n : ℝ) + lam ≠ 0 := by positivity
      field_simp
    linarith
  · intro hqn
    have ht_eq : t = q := min_eq_right hqn
    have hsimp : (CM * ((t : ℝ) / (n : ℝ)) * (lam / ((t : ℝ) + lam))) / blind =
        (m : ℝ) / (n : ℝ) := by
      rw [ht_eq]
      dsimp [blind]
      have hCM_ne : CM ≠ 0 := hCM.ne'
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'
      have h1 : (q : ℝ) + lam ≠ 0 := by positivity
      field_simp
    linarith

/-- **Theorem 6 (`batch_strict_non_scalar`)**: For `m ≥ 2`, `K ≥ 1`, `σ > 0`, and ANY PSD
matrix `Hhat` that is not a scalar multiple of the identity (`∀ c : ℝ, Hhat ≠ c • 1`),
rank-truncated water-filling strictly outperforms the equal-trace isotropic blind baseline:
`waterValue q lam (eigs Hhat) > (Hhat.trace / m) * q * f (lam / q)`. -/
theorem batch_strict_non_scalar {m K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K)
    {σ : ℝ} (hσ : 0 < σ)
    (Hhat : Matrix (Fin m) (Fin m) ℝ) (hH : Hhat.PosSemidef)
    (hNonScalar : ∀ c : ℝ, Hhat ≠ c • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    let q := min K m
    let lam := (K : ℝ) / σ ^ 2
    waterValue q lam (eigs Hhat) > (Hhat.trace / (m : ℝ)) * (q : ℝ) * f (lam / (q : ℝ)) := by
  intro q lam
  let d : Fin m → ℝ := eigs Hhat
  let i0 : Fin m := ⟨0, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hij : i0 ≠ ilast := fun h => by
    have hval := congrArg (@Fin.val m) h
    dsimp [i0, ilast] at hval
    omega
  have hanti : Antitone d := eigs_antitone Hhat
  have hd_nonneg : ∀ i : Fin m, 0 ≤ d i := eigs_nonneg hH
  have hgap : d ilast < d i0 := by
    by_contra hle
    have hle' : d i0 ≤ d ilast := le_of_not_gt hle
    have hconst : ∀ i : Fin m, d i = d i0 := by
      intro i
      have hi1 : i0 ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le _)
      have hi2 : i ≤ ilast := Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt)
      linarith [hanti hi1, hanti hi2]
    have hdiag : Matrix.diagonal d = (d i0) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext r c
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs with hrc
      · rw [hconst r]; ring
      · ring
    have hU := sortedU_spectral Hhat hH.isHermitian
    have hUU := sortedU_mul_transpose_self Hhat hH.isHermitian
    have hscalar : Hhat = (d i0) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      calc Hhat
        = sortedU Hhat hH.isHermitian * Matrix.diagonal d * (sortedU Hhat hH.isHermitian)ᵀ := hU
        _ = sortedU Hhat hH.isHermitian * ((d i0) • (1 : Matrix (Fin m) (Fin m) ℝ)) *
              (sortedU Hhat hH.isHermitian)ᵀ := by rw [hdiag]
        _ = (d i0) • (sortedU Hhat hH.isHermitian * (sortedU Hhat hH.isHermitian)ᵀ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = (d i0) • (1 : Matrix (Fin m) (Fin m) ℝ) := by rw [hUU]
    exact hNonScalar (d i0) hscalar
  have hq_pos : 1 ≤ q := le_min hK (by omega)
  have hqm : q ≤ m := min_le_right K m
  have hlam_pos : 0 < lam := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by positivity
  rcases lt_or_eq_of_le hqm with hq_lt | hq_eq
  · -- Case 1: `q < m`
    let I_lt : Fin m → ℝ := fun i => if (i : ℕ) < q then 1 else 0
    let I_ge : Fin m → ℝ := fun j => if q ≤ (j : ℕ) then 1 else 0
    let S_q : ℝ := ∑ i : Fin m, if (i : ℕ) < q then d i else 0
    have hI_lt_sum : ∑ i : Fin m, I_lt i = (q : ℝ) := sum_ite_lt_one_of_le hqm
    have hI_add : ∀ j : Fin m, I_lt j + I_ge j = 1 := fun j => by
      dsimp [I_lt, I_ge]
      by_cases hj : (j : ℕ) < q
      · have hj' : ¬(q ≤ (j : ℕ)) := by omega
        simp [hj, hj']
      · have hj' : q ≤ (j : ℕ) := by omega
        simp [hj, hj']
    have hI_ge_sum : ∑ j : Fin m, I_ge j = (m : ℝ) - (q : ℝ) := by
      have htot : ∑ j : Fin m, (I_lt j + I_ge j) = (m : ℝ) := by
        simp only [hI_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      rw [Finset.sum_add_distrib, hI_lt_sum] at htot
      linarith
    have hS_q_eq : ∑ i : Fin m, I_lt i * d i = S_q := by
      refine Finset.sum_congr rfl fun i _ => by dsimp [I_lt]; split_ifs <;> ring
    have hge_d_sum : ∑ j : Fin m, I_ge j * d j = Hhat.trace - S_q := by
      rw [trace_eq_sum_eigs Hhat, ← hS_q_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [I_lt, I_ge]
      by_cases hj : (j : ℕ) < q
      · have hj' : ¬(q ≤ (j : ℕ)) := by omega
        simp [hj, hj', d]
      · have hj' : q ≤ (j : ℕ) := by omega
        simp [hj, hj', d]
    have hdouble_eq : ∑ i : Fin m, ∑ j : Fin m, I_lt i * I_ge j * (d i - d j) =
        (m : ℝ) * S_q - (q : ℝ) * Hhat.trace := by
      calc ∑ i : Fin m, ∑ j : Fin m, I_lt i * I_ge j * (d i - d j)
        = ∑ i : Fin m, ∑ j : Fin m, ((I_lt i * d i) * I_ge j - I_lt i * (I_ge j * d j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin m, ((I_lt i * d i) * (∑ j : Fin m, I_ge j) -
              I_lt i * (∑ j : Fin m, I_ge j * d j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (∑ i : Fin m, I_lt i * d i) * (∑ j : Fin m, I_ge j) -
              (∑ i : Fin m, I_lt i) * (∑ j : Fin m, I_ge j * d j) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = S_q * ((m : ℝ) - (q : ℝ)) - (q : ℝ) * (Hhat.trace - S_q) := by
            rw [hS_q_eq, hI_ge_sum, hI_lt_sum, hge_d_sum]
        _ = (m : ℝ) * S_q - (q : ℝ) * Hhat.trace := by ring
    have hterm_nn : ∀ i j : Fin m, 0 ≤ I_lt i * I_ge j * (d i - d j) := fun i j => by
      dsimp [I_lt, I_ge]
      split_ifs with hi hj
      · have hij_le : i ≤ j := Fin.mk_le_mk.mpr (le_trans hi.le hj)
        have : 0 ≤ d i - d j := sub_nonneg.mpr (hanti hij_le)
        linarith
      · ring_nf; norm_num
      · ring_nf; norm_num
      · ring_nf; norm_num
    have hterm_pos : 0 < I_lt i0 * I_ge ilast * (d i0 - d ilast) := by
      have h0q : (i0 : ℕ) < q := by dsimp [i0]; exact hq_pos
      have hql : q ≤ (ilast : ℕ) := by dsimp [ilast]; omega
      simp only [I_lt, I_ge, h0q, hql, ↓reduceIte]
      linarith
    have hdouble_pos : 0 < (m : ℝ) * S_q - (q : ℝ) * Hhat.trace := by
      rw [← hdouble_eq]
      have h1 : I_lt i0 * I_ge ilast * (d i0 - d ilast) ≤
          ∑ j : Fin m, I_lt i0 * I_ge j * (d i0 - d j) :=
        Finset.single_le_sum (fun j _ => hterm_nn i0 j) (Finset.mem_univ ilast)
      have h2 : ∑ j : Fin m, I_lt i0 * I_ge j * (d i0 - d j) ≤
          ∑ i : Fin m, ∑ j : Fin m, I_lt i * I_ge j * (d i - d j) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)
          (Finset.mem_univ i0)
      linarith
    have hSq_gt : (Hhat.trace / (m : ℝ)) * (q : ℝ) < S_q := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      rw [show (Hhat.trace / (m : ℝ)) * (q : ℝ) = ((q : ℝ) * Hhat.trace) / (m : ℝ) by ring]
      rw [div_lt_iff₀ hm_pos]
      linarith
    have hf_pos : 0 < f (lam / (q : ℝ)) := f_pos (by positivity)
    have hstrict_mul : (Hhat.trace / (m : ℝ)) * (q : ℝ) * f (lam / (q : ℝ)) <
        S_q * f (lam / (q : ℝ)) :=
      mul_lt_mul_of_pos_right hSq_gt hf_pos
    let s_trial : Fin m → ℝ := fun i => if (i : ℕ) < q then lam / (q : ℝ) else 0
    have hs_nn : ∀ i, 0 ≤ s_trial i := fun i => by dsimp [s_trial]; split_ifs <;> positivity
    have hs_sum : ∑ i : Fin m, s_trial i ≤ lam := by
      have hsum_eq : ∑ i : Fin m, s_trial i =
          (∑ i : Fin m, if (i : ℕ) < q then (1 : ℝ) else 0) * (lam / (q : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by dsimp [s_trial]; split_ifs <;> ring
      rw [hsum_eq, sum_ite_lt_one_of_le hqm]
      have hq_ne : (q : ℝ) ≠ 0 := hq_rpos.ne'
      rw [show (q : ℝ) * (lam / (q : ℝ)) = lam by field_simp]
    have hs_trunc : ∀ i : Fin m, q ≤ (i : ℕ) → s_trial i = 0 := fun i hi => by
      dsimp [s_trial]
      have hnot : ¬((i : ℕ) < q) := by omega
      simp [hnot]
    have hopt := waterAlloc_optimal q hlam_pos.le hanti hd_nonneg hs_nn hs_sum hs_trunc
    have hsum_trial : ∑ i : Fin m, d i * f (s_trial i) = S_q * f (lam / (q : ℝ)) := by
      dsimp [S_q]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [s_trial]
      split_ifs
      · rfl
      · simp [f_zero]
    linarith
  · -- Case 2: `q = m`
    let δ : ℝ := lam / (m : ℝ)
    have hδ_pos : 0 < δ := by positivity
    let a : ℝ := d i0
    let b : ℝ := d ilast
    have hab_sub : 0 < a - b := sub_pos.mpr hgap
    have hab_add : 0 < a + b := by
      have hb_nn : 0 ≤ b := hd_nonneg ilast
      linarith
    let ε : ℝ := min (δ / 2) (((a - b) * (1 + δ)) / (2 * (a + b)))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hε_le1 : ε ≤ δ / 2 := min_le_left _ _
    have hε_le2 : ε ≤ ((a - b) * (1 + δ)) / (2 * (a + b)) := min_le_right _ _
    have hδmε_nn : 0 ≤ δ - ε := by linarith
    have h1δ_pos : 0 < 1 + δ := by positivity
    have h1δp_pos : 0 < 1 + δ + ε := by positivity
    have h1δm_pos : 0 < 1 + δ - ε := by linarith
    have hnum_pos : 0 < (a - b) * (1 + δ) - (a + b) * ε := by
      have h2mul : 2 * (a + b) * ε ≤ (a - b) * (1 + δ) := by
        have := (le_div_iff₀ (show 0 < 2 * (a + b) by positivity)).1 hε_le2
        linarith
      have hmul_pos : 0 < (a + b) * ε := mul_pos hab_add hε_pos
      linarith
    let s_trial : Fin m → ℝ := fun i =>
      if i = i0 then δ + ε else if i = ilast then δ - ε else δ
    have hs_nn : ∀ i : Fin m, 0 ≤ s_trial i := fun i => by
      dsimp [s_trial]
      split_ifs <;> linarith
    have hs_sum : ∑ i : Fin m, s_trial i ≤ lam := by
      have hdecomp : ∑ i : Fin m, s_trial i =
          (∑ _i : Fin m, δ) + ∑ i : Fin m, (if i = i0 then ε else if i = ilast then -ε else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [s_trial]
        split_ifs <;> ring
      have hpair : ∑ i : Fin m, (if i = i0 then ε else if i = ilast then -ε else 0) = 0 := by
        rw [sum_pair_support hij _ (fun r hr0 hrl => by simp [hr0, hrl])]
        simp [hij.symm]
      rw [hdecomp, hpair, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      dsimp [δ]
      rw [show (m : ℝ) * (lam / (m : ℝ)) = lam by field_simp]
    have hs_trunc : ∀ i : Fin m, q ≤ (i : ℕ) → s_trial i = 0 := fun i hi => by
      exfalso
      have : (i : ℕ) < m := i.isLt
      omega
    have hopt := waterAlloc_optimal q hlam_pos.le hanti hd_nonneg hs_nn hs_sum hs_trunc
    have hbase : (Hhat.trace / (m : ℝ)) * (q : ℝ) * f (lam / (q : ℝ)) =
        ∑ i : Fin m, d i * f δ := by
      rw [hq_eq]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have htr_f : (Hhat.trace / (m : ℝ)) * (m : ℝ) * f (lam / (m : ℝ)) = Hhat.trace * f δ := by
        dsimp [δ]; field_simp
      rw [htr_f, trace_eq_sum_eigs Hhat, Finset.sum_mul]
    have hdiff_sum : (∑ i : Fin m, d i * f (s_trial i)) - (∑ i : Fin m, d i * f δ) =
        a * (f (δ + ε) - f δ) + b * (f (δ - ε) - f δ) := by
      rw [← Finset.sum_sub_distrib]
      rw [sum_pair_support hij _ (fun r hr0 hrl => by
        dsimp [s_trial]; simp [hr0, hrl])]
      have hi0_s : s_trial i0 = δ + ε := by simp [s_trial]
      have hil_s : s_trial ilast = δ - ε := by simp [s_trial, hij.symm]
      rw [hi0_s, hil_s]
      dsimp [a, b]
      ring
    have hdiff_alg : a * (f (δ + ε) - f δ) + b * (f (δ - ε) - f δ) =
        (ε * ((a - b) * (1 + δ) - (a + b) * ε)) /
          ((1 + δ) * (1 + δ + ε) * (1 + δ - ε)) := by
      unfold f
      have h1 : 1 + δ ≠ 0 := h1δ_pos.ne'
      have h2 : 1 + (δ + ε) ≠ 0 := by linarith
      have h3 : 1 + (δ - ε) ≠ 0 := by linarith
      have h4 : 1 + δ + ε ≠ 0 := h1δp_pos.ne'
      have h5 : 1 + δ - ε ≠ 0 := h1δm_pos.ne'
      field_simp
      ring
    have hdiff_pos : 0 < (∑ i : Fin m, d i * f (s_trial i)) - (∑ i : Fin m, d i * f δ) := by
      rw [hdiff_sum, hdiff_alg]
      exact div_pos (mul_pos hε_pos hnum_pos) (mul_pos (mul_pos h1δ_pos h1δp_pos) h1δm_pos)
    linarith

/-- **Theorem 7 (`direction_mismatch_exact`)**: Rank-1 probe steering along `u = h_tilde / ‖h_tilde‖`
for any `h_tilde ≠ 0` yields unit-norm columns `A`, precision `G = lam • vecMulVec u u`, exact
resolvent `1 - (1 + G)⁻¹ = f lam • vecMulVec u u`, exact excess risk
`(h ⬝ᵥ h) * f lam - h ⬝ᵥ ((1 - (1 + G)⁻¹) *ᵥ h) = f lam * (h ⬝ᵥ h - (h ⬝ᵥ u) ^ 2)`,
and `0` excess risk whenever `h_tilde = κ • h` for any `κ ≠ 0`. -/
theorem direction_mismatch_exact {m K : ℕ} (hK : 1 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    (h h_tilde : Fin m → ℝ) (ht : h_tilde ≠ 0) :
    let lam := (K : ℝ) / σ ^ 2
    let u : Fin m → ℝ := (Real.sqrt (h_tilde ⬝ᵥ h_tilde))⁻¹ • h_tilde
    let A : Matrix (Fin m) (Fin K) ℝ := Matrix.of fun i _ => u i
    let G : Matrix (Fin m) (Fin m) ℝ := (1 / σ ^ 2) • (A * Aᵀ)
    (∀ t : Fin K, ∑ i : Fin m, (A i t) ^ 2 = 1) ∧
    G = lam • vecMulVec u u ∧
    (1 - (1 + G)⁻¹) = f lam • vecMulVec u u ∧
    ((h ⬝ᵥ h) * f lam - h ⬝ᵥ ((1 - (1 + G)⁻¹) *ᵥ h) =
      f lam * (h ⬝ᵥ h - (h ⬝ᵥ u) ^ 2)) ∧
    (∀ κ : ℝ, κ ≠ 0 → h_tilde = κ • h →
      (h ⬝ᵥ h) * f lam - h ⬝ᵥ ((1 - (1 + G)⁻¹) *ᵥ h) = 0) := by
  intro lam u A G
  let _ := hK
  have htt_nn : 0 ≤ h_tilde ⬝ᵥ h_tilde :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (h_tilde i)
  have htt_pos : 0 < h_tilde ⬝ᵥ h_tilde :=
    lt_of_le_of_ne htt_nn (Ne.symm fun h0 => ht (dotProduct_self_eq_zero.mp h0))
  set nrm : ℝ := Real.sqrt (h_tilde ⬝ᵥ h_tilde)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr htt_pos
  have hnrm_ne : nrm ≠ 0 := hnrm_pos.ne'
  have hsq : nrm ^ 2 = h_tilde ⬝ᵥ h_tilde := Real.sq_sqrt htt_pos.le
  have hu_dot : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    calc nrm⁻¹ * (nrm⁻¹ * (h_tilde ⬝ᵥ h_tilde))
      = nrm⁻¹ * (nrm⁻¹ * nrm ^ 2) := by rw [hsq]
      _ = 1 := by field_simp
  have hcol : ∀ t : Fin K, ∑ i : Fin m, (A i t) ^ 2 = 1 := fun _ => by
    simpa [A, dotProduct, sq] using hu_dot
  have hG_eq : G = lam • vecMulVec u u := by
    ext i j
    simp only [G, lam, A, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  set P : Matrix (Fin m) (Fin m) ℝ := vecMulVec u u
  have hPP : P * P = P := by
    simp only [P, Matrix.vecMulVec_mul_vecMulVec, hu_dot, one_smul]
  let W : Matrix (Fin m) (Fin m) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ) - f lam • P
  have h1lam : 1 + lam ≠ 0 := by positivity
  have hmul : (1 + G) * W = 1 := by
    rw [hG_eq]
    have hcalc : (1 + lam • P) * (1 - f lam • P) =
        1 + (lam - f lam - lam * f lam) • P := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hPP]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hcoeff : lam - f lam - lam * f lam = 0 := by
      unfold f
      field_simp
      ring
    rw [hcalc, hcoeff, zero_smul, add_zero]
  have hinv : (1 + G)⁻¹ = W := Matrix.inv_eq_right_inv hmul
  have hsub_eq : 1 - (1 + G)⁻¹ = f lam • P := by
    rw [hinv]
    exact sub_sub_cancel 1 (f lam • P)
  have h_exact : (h ⬝ᵥ h) * f lam - h ⬝ᵥ ((1 - (1 + G)⁻¹) *ᵥ h) =
      f lam * (h ⬝ᵥ h - (h ⬝ᵥ u) ^ 2) := by
    rw [hsub_eq]
    have hmv : (f lam • P) *ᵥ h = (f lam * (u ⬝ᵥ h)) • u := by
      ext i
      simp only [P, Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply,
        dotProduct, smul_eq_mul, Pi.smul_apply]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmv, dotProduct_smul, smul_eq_mul, dotProduct_comm u h]
    ring
  have h_zero : ∀ κ : ℝ, κ ≠ 0 → h_tilde = κ • h →
      (h ⬝ᵥ h) * f lam - h ⬝ᵥ ((1 - (1 + G)⁻¹) *ᵥ h) = 0 := by
    intro κ hκ hκh
    let _ := hκ
    rw [h_exact]
    have hu_def : u = nrm⁻¹ • h_tilde := rfl
    have hhu : h ⬝ᵥ u = nrm⁻¹ * κ * (h ⬝ᵥ h) := by
      rw [hu_def, hκh, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hnorm_sq : nrm ^ 2 = κ ^ 2 * (h ⬝ᵥ h) := by
      rw [hsq, hκh]
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have hn2 : nrm ^ 2 ≠ 0 := pow_ne_zero 2 hnrm_ne
    have hinv_sq : (nrm⁻¹) ^ 2 * κ ^ 2 * (h ⬝ᵥ h) = 1 := by
      calc (nrm⁻¹) ^ 2 * κ ^ 2 * (h ⬝ᵥ h)
        = (κ ^ 2 * (h ⬝ᵥ h)) / nrm ^ 2 := by ring
        _ = nrm ^ 2 / nrm ^ 2 := by rw [← hnorm_sq]
        _ = 1 := div_self hn2
    rw [hhu]
    have hdiff : h ⬝ᵥ h - (nrm⁻¹ * κ * (h ⬝ᵥ h)) ^ 2 = 0 := by
      calc h ⬝ᵥ h - (nrm⁻¹ * κ * (h ⬝ᵥ h)) ^ 2
        = h ⬝ᵥ h * (1 - (nrm⁻¹) ^ 2 * κ ^ 2 * (h ⬝ᵥ h)) := by ring
        _ = h ⬝ᵥ h * (1 - 1) := by rw [hinv_sq]
        _ = 0 := by ring
    rw [hdiff, mul_zero]
  exact ⟨hcol, hG_eq, hsub_eq, h_exact, h_zero⟩

end Stage7.RankTraceBatch

#print axioms Stage7.RankTraceBatch.gram_realizable
#print axioms Stage7.RankTraceBatch.truncated_water_max_attained
#print axioms Stage7.RankTraceBatch.measurable_water_policy
#print axioms Stage7.RankTraceBatch.adaptive_isotropic_ratio
#print axioms Stage7.RankTraceBatch.batch_finite_rank_bound
#print axioms Stage7.RankTraceBatch.batch_finite_rank_expectation_ratio
#print axioms Stage7.RankTraceBatch.batch_strict_non_scalar
#print axioms Stage7.RankTraceBatch.direction_mismatch_exact
