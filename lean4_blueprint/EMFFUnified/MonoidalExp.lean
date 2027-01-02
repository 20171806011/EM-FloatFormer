/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import EMFFUnified.MasterObject

/-!
# Symmetric Monoidal Experiments, Joint Compression Advantage & Co-Channel Entanglement (`EMFFUnified/MonoidalExp.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 module authored by GUT-01 (Wave 4 Track 2),
1:1 aligned with `modules/GUT_01_W3_monoidal_exp_and_joint_compression.md`,
`board/lemmas/L01_w3_monoidal_exp.md`, and `certificates/check_gut01_w3_monoidal_exp.py`:

1. **Symmetric Monoidal Structure on `StatisticalExperiment` (`FOUND-MON-EXP`, `THM-MONOIDAL-SUBMULT`)**:
   - Independent product distributions `finDistProd`, monoidal unit `expUnit`, additive tensor
     `expTensorAdd` (`⊗_+`), and coordinatewise max tensor `expTensorMax` (`⊗_max`).
   - Exact product factorization of observation supports (`expTensor_suppP_eq_prod`) and feasible
     action sets (`expTensorMax_feasibleSet_eq_prod`), explicit involutive symmetric braiding
     morphism (`expTensorMax_swap_morphism`), and unconditional archive-cardinality
     submultiplicativity (`expTensorMax_archive_submult`, `expTensorAdd_archive_submult`,
     `thm_monoidal_submult_minCard`).
2. **Exact `C_5 × C_5` Strict Joint Compression Advantage (`M*(C_5^{⊗ 2}) = 8 < 9`) & Shannon Dual**:
   - Single-copy exact cover threshold: `HasC5Cover 3` and `∀ m, HasC5Cover m → 3 ≤ m`.
   - Two-copy 8-tile simultaneous cover witness (`c5_sq_eight_tile_cover_achievable`) and
     exact row-incidence double-counting lower bound `15 ≤ 2 * m → 8 ≤ m`
     (`c5_sq_cover_ge_eight`), proving `M*(C_5^{⊗ 2}) = 8 < 3 * 3 = 9`
     (`c5_sq_strict_joint_compression_advantage`).
   - Exact Shannon 5-codeword dual packing (`c5_sq_shannon_five_codewords_packing`, `5 > 2 * 2`).
3. **Exact `C_4` Zero-Gap Converse (`M*(C_4^{⊗ 2}) = 4 = 2 * 2`)**:
   - Proves `M*(C_4) = 2` (`c4_single_min_archive_eq_two`) and `M*(C_4^{⊗ 2}) = 4 = 2 * 2`
     via the 4-point dual packing lower bound (`c4_sq_zero_gap_converse`).
4. **Exact Discrete `CE-MON-MIX` Non-Product Fiber & Bayes Error Floor `1/4 > 0`**:
   - Proves that the additive co-channel collision fiber `{(false, true), (true, false)}` cannot
     factor as any Cartesian product `A × B` (`ce_mon_mix_fiber_not_product`), and that EVERY
     decoder `dec : Fin 3 → Bool × Bool` incurs exact Bayes 0–1 error `≥ 1/4 > 0`, attained at
     `1/4` (`ce_mon_mix_bayes_error_floor_and_attained`).

All proofs use zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom
axioms, relying strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace EMFFUnified.MonoidalExp

open scoped BigOperators
open EMFFUnified.MasterObject

/-! ## Section 1: Symmetric Monoidal Tensor Product & Submultiplicativity (`THM-MONOIDAL-SUBMULT`) -/

section MonoidalExperiments

open Classical

/-- Independent product probability distribution `p₁ ⊗ p₂` on `X₁ × X₂`. -/
noncomputable def finDistProd {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (p₁ : FinDist X₁) (p₂ : FinDist X₂) : FinDist (X₁ × X₂) where
  prob := fun x => p₁.prob x.1 * p₂.prob x.2
  nonneg := fun x => mul_nonneg (p₁.nonneg x.1) (p₂.nonneg x.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x₁ : X₁, ∑ x₂ : X₂, p₁.prob x₁ * p₂.prob x₂ = p₁.prob x₁ := by
      intro x₁
      rw [← Finset.mul_sum, p₂.sum_one, mul_one]
    simp_rw [hinner]
    exact p₁.sum_one

/-- Monoidal unit distribution `δ_{()}` on `Unit`. -/
noncomputable def finDistUnit : FinDist Unit where
  prob := fun _ => 1
  nonneg := fun _ => zero_le_one
  sum_one := by simp

/-- Monoidal unit statistical experiment `1 = (Unit, Unit, {δ_{()}}, Unit, Unit, 0)`. -/
noncomputable def expUnit : StatisticalExperiment Unit Unit Unit Unit where
  kernel := fun _ => finDistUnit
  loss := fun _ _ _ => 0
  loss_nonneg := fun _ _ _ => le_refl 0

/-- Additive parallel tensor product `E₁ ⊗_+ E₂` with sum loss `L₁ + L₂`. -/
noncomputable def expTensorAdd
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    (E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁)
    (E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂) :
    StatisticalExperiment (Θ₁ × Θ₂) (X₁ × X₂) (Q₁ × Q₂) (A₁ × A₂) where
  kernel := fun θ => finDistProd (E₁.kernel θ.1) (E₂.kernel θ.2)
  loss := fun θ q a => E₁.loss θ.1 q.1 a.1 + E₂.loss θ.2 q.2 a.2
  loss_nonneg := fun θ q a => add_nonneg (E₁.loss_nonneg θ.1 q.1 a.1) (E₂.loss_nonneg θ.2 q.2 a.2)

/-- Coordinatewise worst-case tensor product `E₁ ⊗_max E₂` with max loss `max L₁ L₂`. -/
noncomputable def expTensorMax
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    (E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁)
    (E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂) :
    StatisticalExperiment (Θ₁ × Θ₂) (X₁ × X₂) (Q₁ × Q₂) (A₁ × A₂) where
  kernel := fun θ => finDistProd (E₁.kernel θ.1) (E₂.kernel θ.2)
  loss := fun θ q a => max (E₁.loss θ.1 q.1 a.1) (E₂.loss θ.2 q.2 a.2)
  loss_nonneg := fun θ q a => le_trans (E₁.loss_nonneg θ.1 q.1 a.1) (le_max_left _ _)

/-- **Exact Product Factorization of Observation Supports (`expTensor_suppP_eq_prod`)**:
For independent parallel channels, `(x₁, x₂) ∈ supp(P_{θ₁} ⊗ P_{θ₂}) ↔ x₁ ∈ supp(P_{θ₁}) ∧ x₂ ∈ supp(P_{θ₂})`. -/
theorem expTensor_suppP_eq_prod
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    (E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁)
    (E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂)
    (θ₁ : Θ₁) (θ₂ : Θ₂) (x₁ : X₁) (x₂ : X₂) :
    (x₁, x₂) ∈ (expTensorMax E₁ E₂).suppP (θ₁, θ₂) ↔
      x₁ ∈ E₁.suppP θ₁ ∧ x₂ ∈ E₂.suppP θ₂ := by
  change 0 < (E₁.kernel θ₁).prob x₁ * (E₂.kernel θ₂).prob x₂ ↔
    0 < (E₁.kernel θ₁).prob x₁ ∧ 0 < (E₂.kernel θ₂).prob x₂
  constructor
  · intro hpos
    constructor
    · by_contra hle
      have h0 : (E₁.kernel θ₁).prob x₁ = 0 :=
        le_antisymm (not_lt.mp hle) ((E₁.kernel θ₁).nonneg x₁)
      rw [h0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    · by_contra hle
      have h0 : (E₂.kernel θ₂).prob x₂ = 0 :=
        le_antisymm (not_lt.mp hle) ((E₂.kernel θ₂).nonneg x₂)
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · rintro ⟨h1, h2⟩
    exact mul_pos h1 h2

/-- **Exact Product Factorization of Feasible Action Sets (`expTensorMax_feasibleSet_eq_prod`)**:
Under `⊗_max`, the joint feasible action region factors strictly as the Cartesian product
`A_{(θ₁,θ₂),(q₁,q₂)}(D) = A_{θ₁,q₁}(D) × A_{θ₂,q₂}(D)`. -/
theorem expTensorMax_feasibleSet_eq_prod
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    (E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁)
    (E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂)
    (D : ℝ) (θ₁ : Θ₁) (θ₂ : Θ₂) (q₁ : Q₁) (q₂ : Q₂) (a₁ : A₁) (a₂ : A₂) :
    (a₁, a₂) ∈ (expTensorMax E₁ E₂).feasibleSet D (θ₁, θ₂) (q₁, q₂) ↔
      a₁ ∈ E₁.feasibleSet D θ₁ q₁ ∧ a₂ ∈ E₂.feasibleSet D θ₂ q₂ := by
  change max (E₁.loss θ₁ q₁ a₁) (E₂.loss θ₂ q₂ a₂) ≤ D ↔
    E₁.loss θ₁ q₁ a₁ ≤ D ∧ E₂.loss θ₂ q₂ a₂ ≤ D
  exact max_le_iff

/-- Symmetric braiding morphism `σ : E₁ ⊗_max E₂ → E₂ ⊗_max E₁` in `Exp`. -/
noncomputable def expTensorMaxSwap
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    (E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁)
    (E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂) :
    ExpMorphism (expTensorMax E₁ E₂) (expTensorMax E₂ E₁) where
  fTheta := Prod.swap
  fX := Prod.swap
  fQ := Prod.swap
  gA := Prod.swap
  h_supp := fun θ x hx => by
    change 0 < (E₂.kernel θ.2).prob x.2 * (E₁.kernel θ.1).prob x.1
    rw [mul_comm]
    exact hx
  h_loss_dom := fun θ q a => by
    change max (E₁.loss θ.1 q.1 a.2) (E₂.loss θ.2 q.2 a.1) ≤
      max (E₂.loss θ.2 q.2 a.1) (E₁.loss θ.1 q.1 a.2)
    exact (max_comm _ _).le

/-- Involutive symmetric braiding identity `σ_{E₂,E₁} ∘ σ_{E₁,E₂} = id` on underlying maps. -/
theorem expTensorMaxSwap_involutive
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    (E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁)
    (E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂) :
    (∀ θ : Θ₁ × Θ₂, (expTensorMaxSwap E₂ E₁).fTheta ((expTensorMaxSwap E₁ E₂).fTheta θ) = θ) ∧
    (∀ x : X₁ × X₂, (expTensorMaxSwap E₂ E₁).fX ((expTensorMaxSwap E₁ E₂).fX x) = x) ∧
    (∀ q : Q₁ × Q₂, (expTensorMaxSwap E₂ E₁).fQ ((expTensorMaxSwap E₁ E₂).fQ q) = q) ∧
    (∀ a : A₁ × A₂, (expTensorMaxSwap E₁ E₂).gA ((expTensorMaxSwap E₂ E₁).gA a) = a) := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Zero-depth archive feasibility predicate `HasZeroDepthArchive E D mArc`:
existence of a deterministic `mArc`-state encoder and decoder achieving worst-case loss `≤ D`. -/
def HasZeroDepthArchive {Θ X Q A : Type*} [Fintype X]
    (E : StatisticalExperiment Θ X Q A) (D : ℝ) (mArc : ℕ) : Prop :=
  ∃ (enc : Θ → Fin mArc) (dec : Fin mArc → Q → A),
    ∀ (θ : Θ) (q : Q), E.loss θ q (dec (enc θ) q) ≤ D

/-- Elementary index packing bound `i * m₂ + j < m₁ * m₂` for `i : Fin m₁`, `j : Fin m₂`. -/
private lemma fin_prod_idx_lt {m₁ m₂ : ℕ} (i : Fin m₁) (j : Fin m₂) :
    i.1 * m₂ + j.1 < m₁ * m₂ := by
  have h1 : i.1 * m₂ + j.1 < (i.1 + 1) * m₂ := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left j.2 (i.1 * m₂)
  have h2 : (i.1 + 1) * m₂ ≤ m₁ * m₂ :=
    Nat.mul_le_mul_right m₂ (Nat.succ_le_iff.mpr i.2)
  exact lt_of_lt_of_le h1 h2

/-- Quotient recovery `(i * m₂ + j) / m₂ = i` for `j < m₂`. -/
private lemma fin_prod_idx_div {m₁ m₂ : ℕ} (i : Fin m₁) (j : Fin m₂) :
    (i.1 * m₂ + j.1) / m₂ = i.1 := by
  have hm₂ : 0 < m₂ := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
  have hlo : i.1 ≤ (i.1 * m₂ + j.1) / m₂ :=
    (Nat.le_div_iff_mul_le hm₂).mpr (Nat.le_add_right _ _)
  have hhi : (i.1 * m₂ + j.1) / m₂ < i.1 + 1 := by
    apply (Nat.div_lt_iff_lt_mul hm₂).mpr
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left j.2 (i.1 * m₂)
  omega

/-- Remainder recovery `(i * m₂ + j) % m₂ = j` for `j < m₂`. -/
private lemma fin_prod_idx_mod {m₁ m₂ : ℕ} (i : Fin m₁) (j : Fin m₂) :
    (i.1 * m₂ + j.1) % m₂ = j.1 := by
  have hdiv := fin_prod_idx_div i j
  have hdm := Nat.div_add_mod (i.1 * m₂ + j.1) m₂
  rw [hdiv, mul_comm m₂ i.1] at hdm
  omega

/-- **Monoidal Submultiplicativity under `⊗_max` (`expTensorMax_archive_submult`)**:
Separate `m₁`-state and `m₂`-state archives at tolerance `D` compose to an `(m₁ * m₂)`-state
joint archive for `E₁ ⊗_max E₂` at tolerance `D`. -/
theorem expTensorMax_archive_submult
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    (E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁)
    (E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂)
    (D : ℝ) (m₁ m₂ : ℕ)
    (h₁ : HasZeroDepthArchive E₁ D m₁)
    (h₂ : HasZeroDepthArchive E₂ D m₂) :
    HasZeroDepthArchive (expTensorMax E₁ E₂) D (m₁ * m₂) := by
  rcases h₁ with ⟨enc₁, dec₁, hle₁⟩
  rcases h₂ with ⟨enc₂, dec₂, hle₂⟩
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · exact ⟨fun θ => Fin.elim0 (enc₂ θ.2), fun k => Fin.elim0 k, fun θ _ => Fin.elim0 (enc₂ θ.2)⟩
  · let enc : Θ₁ × Θ₂ → Fin (m₁ * m₂) :=
      fun θ => ⟨(enc₁ θ.1).1 * m₂ + (enc₂ θ.2).1, fin_prod_idx_lt (enc₁ θ.1) (enc₂ θ.2)⟩
    let dec : Fin (m₁ * m₂) → Q₁ × Q₂ → A₁ × A₂ := fun k q =>
      (dec₁ ⟨k.1 / m₂, (Nat.div_lt_iff_lt_mul hm₂).mpr k.2⟩ q.1,
       dec₂ ⟨k.1 % m₂, Nat.mod_lt k.1 hm₂⟩ q.2)
    refine ⟨enc, dec, fun θ q => ?_⟩
    have h1eq : (⟨(enc θ).1 / m₂, (Nat.div_lt_iff_lt_mul hm₂).mpr (enc θ).2⟩ : Fin m₁) = enc₁ θ.1 :=
      Fin.ext (fin_prod_idx_div (enc₁ θ.1) (enc₂ θ.2))
    have h2eq : (⟨(enc θ).1 % m₂, Nat.mod_lt (enc θ).1 hm₂⟩ : Fin m₂) = enc₂ θ.2 :=
      Fin.ext (fin_prod_idx_mod (enc₁ θ.1) (enc₂ θ.2))
    change max (E₁.loss θ.1 q.1 (dec (enc θ) q).1) (E₂.loss θ.2 q.2 (dec (enc θ) q).2) ≤ D
    dsimp only [dec]
    rw [h1eq, h2eq]
    exact max_le (hle₁ θ.1 q.1) (hle₂ θ.2 q.2)

/-- **Monoidal Submultiplicativity under `⊗_+` (`expTensorAdd_archive_submult`)**:
Separate `m₁`-state (`≤ D₁`) and `m₂`-state (`≤ D₂`) archives compose to an `(m₁ * m₂)`-state
joint archive for `E₁ ⊗_+ E₂` at additive tolerance `D₁ + D₂`. -/
theorem expTensorAdd_archive_submult
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    (E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁)
    (E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂)
    (D₁ D₂ : ℝ) (m₁ m₂ : ℕ)
    (h₁ : HasZeroDepthArchive E₁ D₁ m₁)
    (h₂ : HasZeroDepthArchive E₂ D₂ m₂) :
    HasZeroDepthArchive (expTensorAdd E₁ E₂) (D₁ + D₂) (m₁ * m₂) := by
  rcases h₁ with ⟨enc₁, dec₁, hle₁⟩
  rcases h₂ with ⟨enc₂, dec₂, hle₂⟩
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · exact ⟨fun θ => Fin.elim0 (enc₂ θ.2), fun k => Fin.elim0 k, fun θ _ => Fin.elim0 (enc₂ θ.2)⟩
  · let enc : Θ₁ × Θ₂ → Fin (m₁ * m₂) :=
      fun θ => ⟨(enc₁ θ.1).1 * m₂ + (enc₂ θ.2).1, fin_prod_idx_lt (enc₁ θ.1) (enc₂ θ.2)⟩
    let dec : Fin (m₁ * m₂) → Q₁ × Q₂ → A₁ × A₂ := fun k q =>
      (dec₁ ⟨k.1 / m₂, (Nat.div_lt_iff_lt_mul hm₂).mpr k.2⟩ q.1,
       dec₂ ⟨k.1 % m₂, Nat.mod_lt k.1 hm₂⟩ q.2)
    refine ⟨enc, dec, fun θ q => ?_⟩
    have h1eq : (⟨(enc θ).1 / m₂, (Nat.div_lt_iff_lt_mul hm₂).mpr (enc θ).2⟩ : Fin m₁) = enc₁ θ.1 :=
      Fin.ext (fin_prod_idx_div (enc₁ θ.1) (enc₂ θ.2))
    have h2eq : (⟨(enc θ).1 % m₂, Nat.mod_lt (enc θ).1 hm₂⟩ : Fin m₂) = enc₂ θ.2 :=
      Fin.ext (fin_prod_idx_mod (enc₁ θ.1) (enc₂ θ.2))
    change E₁.loss θ.1 q.1 (dec (enc θ) q).1 + E₂.loss θ.2 q.2 (dec (enc θ) q).2 ≤ D₁ + D₂
    dsimp only [dec]
    rw [h1eq, h2eq]
    exact add_le_add (hle₁ θ.1 q.1) (hle₂ θ.2 q.2)

/-- Minimum zero-depth feasible archive cardinality `M*_arc(E, D)`. -/
noncomputable def minZeroDepthCard {Θ X Q A : Type*} [Fintype X]
    (E : StatisticalExperiment Θ X Q A) (D : ℝ)
    (hEx : ∃ m : ℕ, HasZeroDepthArchive E D m) : ℕ :=
  Nat.find hEx

/-- **`THM-MONOIDAL-SUBMULT` (Exact Submultiplicativity of Minimum Archive Cardinality)**:
`M*_arc(E₁ ⊗_max E₂, D) ≤ M*_arc(E₁, D) * M*_arc(E₂, D)`. -/
theorem thm_monoidal_submult_minCard
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    (E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁)
    (E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂)
    (D : ℝ)
    (h₁ : ∃ m : ℕ, HasZeroDepthArchive E₁ D m)
    (h₂ : ∃ m : ℕ, HasZeroDepthArchive E₂ D m)
    (h₁₂ : ∃ m : ℕ, HasZeroDepthArchive (expTensorMax E₁ E₂) D m) :
    minZeroDepthCard (expTensorMax E₁ E₂) D h₁₂ ≤
      minZeroDepthCard E₁ D h₁ * minZeroDepthCard E₂ D h₂ := by
  apply Nat.find_min' h₁₂
  exact expTensorMax_archive_submult E₁ E₂ D _ _ (Nat.find_spec h₁) (Nat.find_spec h₂)

end MonoidalExperiments

/-! ## Section 2: Exact `C_5 × C_5` Joint Compression Advantage (`M*(C_5^{⊗ 2}) = 8 < 9`) -/

section C5MonoidalGap

open Classical

/-- Single-copy `C_5` edge-covering relation: action `a ∈ Fin 5` covers vertices `a` and `a + 1 (mod 5)`. -/
def c5EdgeCovers (a v : Fin 5) : Prop :=
  v.1 = a.1 ∨ v.1 = (a.1 + 1) % 5

/-- Existence of an `m`-tile edge cover of the 5-cycle `C_5`. -/
def HasC5Cover (m : ℕ) : Prop :=
  ∃ tiles : Fin m → Fin 5, ∀ v : Fin 5, ∃ t : Fin m, c5EdgeCovers (tiles t) v

/-- Product `C_5 × C_5` torus-tile covering relation (`2 × 2` cyclic tile anchored at `a = (a₁, a₂)`). -/
def c5SqTileCovers (a p : Fin 5 × Fin 5) : Prop :=
  c5EdgeCovers a.1 p.1 ∧ c5EdgeCovers a.2 p.2

/-- Existence of an `m`-tile simultaneous cover of `C_5 × C_5` under `⊗_max`. -/
def HasC5SqCover (m : ℕ) : Prop :=
  ∃ tiles : Fin m → Fin 5 × Fin 5, ∀ p : Fin 5 × Fin 5, ∃ t : Fin m, c5SqTileCovers (tiles t) p

/-- Finite 2-element vertex set covered by a single `C_5` edge `a`. -/
private def c5EdgeFinset (a : Fin 5) : Finset (Fin 5) :=
  {a, ⟨(a.1 + 1) % 5, by omega⟩}

private lemma mem_c5EdgeFinset_iff (a v : Fin 5) :
    v ∈ c5EdgeFinset a ↔ c5EdgeCovers a v := by
  simp only [c5EdgeFinset, Finset.mem_insert, Finset.mem_singleton, c5EdgeCovers, Fin.ext_iff]

private lemma card_c5EdgeFinset (a : Fin 5) : (c5EdgeFinset a).card = 2 := by
  have hne : a ≠ ⟨(a.1 + 1) % 5, by omega⟩ := by
    intro h
    have hv : a.1 = (a.1 + 1) % 5 := congrArg Fin.val h
    omega
  exact Finset.card_pair hne

/-- Core `C_5` covering lower bound for any indexed subset `T : Finset (Fin m)`:
covering all 5 vertices of `C_5` requires at least `3` edges (`5 ≤ 2 * |T| ⇒ 3 ≤ |T|`). -/
private lemma c5_finset_cover_card_ge_three {m : ℕ}
    (T : Finset (Fin m)) (edgeOf : Fin m → Fin 5)
    (hcov : ∀ v : Fin 5, ∃ t ∈ T, c5EdgeCovers (edgeOf t) v) :
    3 ≤ T.card := by
  have hsub : (Finset.univ : Finset (Fin 5)) ⊆ T.biUnion (fun t => c5EdgeFinset (edgeOf t)) := by
    intro v _
    rcases hcov v with ⟨t, ht, hcv⟩
    exact Finset.mem_biUnion.mpr ⟨t, ht, (mem_c5EdgeFinset_iff (edgeOf t) v).mpr hcv⟩
  have h5 : 5 ≤ (T.biUnion (fun t => c5EdgeFinset (edgeOf t))).card := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hbi : (T.biUnion (fun t => c5EdgeFinset (edgeOf t))).card ≤
      ∑ t ∈ T, (c5EdgeFinset (edgeOf t)).card := Finset.card_biUnion_le
  have hsum : ∑ t ∈ T, (c5EdgeFinset (edgeOf t)).card = 2 * T.card := by
    have heq : ∀ t ∈ T, (c5EdgeFinset (edgeOf t)).card = 2 := fun t _ => card_c5EdgeFinset (edgeOf t)
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Single-copy `C_5` achievability: 3 edges `{0, 2, 4}` cover all 5 vertices. -/
theorem c5_single_cover_achievable_three : HasC5Cover 3 := by
  let tiles3 : Fin 3 → Fin 5 := fun t =>
    match t.1 with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨2, by omega⟩
    | _ => ⟨4, by omega⟩
  refine ⟨tiles3, fun v => ?_⟩
  rcases v with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ⟨⟨0, by omega⟩, by dsimp [c5EdgeCovers, tiles3]; omega⟩
  | 1, _ => exact ⟨⟨0, by omega⟩, by dsimp [c5EdgeCovers, tiles3]; omega⟩
  | 2, _ => exact ⟨⟨1, by omega⟩, by dsimp [c5EdgeCovers, tiles3]; omega⟩
  | 3, _ => exact ⟨⟨1, by omega⟩, by dsimp [c5EdgeCovers, tiles3]; omega⟩
  | 4, _ => exact ⟨⟨2, by omega⟩, by dsimp [c5EdgeCovers, tiles3]; omega⟩
  | _ + 5, _ => omega

/-- Single-copy `C_5` converse: every edge cover of `C_5` uses at least `3` edges. -/
theorem c5_single_cover_ge_three (m : ℕ) (h : HasC5Cover m) : 3 ≤ m := by
  rcases h with ⟨tiles, hcov⟩
  have hge := c5_finset_cover_card_ge_three Finset.univ tiles (fun v => by
    rcases hcov v with ⟨t, ht⟩
    exact ⟨t, Finset.mem_univ t, ht⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hge
  exact hge

/-- Explicit 8-tile simultaneous cover of the `5 × 5` torus `C_5 × C_5` (`8 < 3 * 3 = 9`). -/
def c5SqTiles8 : Fin 8 → Fin 5 × Fin 5 := fun t =>
  match t.1 with
  | 0 => (⟨0, by omega⟩, ⟨0, by omega⟩)
  | 1 => (⟨0, by omega⟩, ⟨2, by omega⟩)
  | 2 => (⟨1, by omega⟩, ⟨4, by omega⟩)
  | 3 => (⟨4, by omega⟩, ⟨4, by omega⟩)
  | 4 => (⟨2, by omega⟩, ⟨1, by omega⟩)
  | 5 => (⟨2, by omega⟩, ⟨3, by omega⟩)
  | 6 => (⟨3, by omega⟩, ⟨0, by omega⟩)
  | _ => (⟨3, by omega⟩, ⟨2, by omega⟩)

/-- **Exact 8-Tile Achievability on `C_5 × C_5` (`c5_sq_eight_tile_cover_achievable`)**:
All 25 vertices of `C_5 × C_5` are simultaneously covered by the 8 cyclic `2 × 2` tiles `c5SqTiles8`. -/
theorem c5_sq_eight_tile_cover_achievable : HasC5SqCover 8 := by
  refine ⟨c5SqTiles8, fun p => ?_⟩
  rcases p with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  match r, c, hr, hc with
  | 0, 0, _, _ => exact ⟨⟨0, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 0, 1, _, _ => exact ⟨⟨0, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 0, 2, _, _ => exact ⟨⟨1, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 0, 3, _, _ => exact ⟨⟨1, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 0, 4, _, _ => exact ⟨⟨3, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 1, 0, _, _ => exact ⟨⟨0, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 1, 1, _, _ => exact ⟨⟨0, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 1, 2, _, _ => exact ⟨⟨1, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 1, 3, _, _ => exact ⟨⟨1, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 1, 4, _, _ => exact ⟨⟨2, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 2, 0, _, _ => exact ⟨⟨2, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 2, 1, _, _ => exact ⟨⟨4, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 2, 2, _, _ => exact ⟨⟨4, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 2, 3, _, _ => exact ⟨⟨5, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 2, 4, _, _ => exact ⟨⟨5, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 3, 0, _, _ => exact ⟨⟨6, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 3, 1, _, _ => exact ⟨⟨4, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 3, 2, _, _ => exact ⟨⟨4, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 3, 3, _, _ => exact ⟨⟨5, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 3, 4, _, _ => exact ⟨⟨5, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 4, 0, _, _ => exact ⟨⟨6, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 4, 1, _, _ => exact ⟨⟨6, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 4, 2, _, _ => exact ⟨⟨7, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 4, 3, _, _ => exact ⟨⟨7, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | 4, 4, _, _ => exact ⟨⟨3, by omega⟩, by dsimp [c5SqTileCovers, c5EdgeCovers, c5SqTiles8]; omega⟩
  | _ + 5, _, _, _ => omega
  | _, _ + 5, _, _ => omega

private lemma c5_row_incidence_eq_two (a : Fin 5) :
    (Finset.univ.filter (fun r : Fin 5 => c5EdgeCovers a r)).card = 2 := by
  have hset : Finset.univ.filter (fun r : Fin 5 => c5EdgeCovers a r) = c5EdgeFinset a := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_c5EdgeFinset_iff]
  rw [hset, card_c5EdgeFinset]

/-- **Exact Double-Counting Converse on `C_5 × C_5` (`c5_sq_cover_ge_eight`)**:
Every simultaneous `2 × 2` torus cover of `C_5 × C_5` uses at least `8` tiles:
each of the 5 rows requires `≥ 3` incident tiles (`5 × 3 = 15`), while each tile hits exactly
`2` rows (`2 * m`), forcing `15 ≤ 2 * m ⇒ 8 ≤ m`. -/
theorem c5_sq_cover_ge_eight (m : ℕ) (h : HasC5SqCover m) : 8 ≤ m := by
  rcases h with ⟨tiles, hcov⟩
  let rowHits : Fin 5 → Finset (Fin m) :=
    fun r => Finset.univ.filter (fun t : Fin m => c5EdgeCovers (tiles t).1 r)
  have hrow_ge : ∀ r : Fin 5, 3 ≤ (rowHits r).card := by
    intro r
    apply c5_finset_cover_card_ge_three (rowHits r) (fun t => (tiles t).2)
    intro c
    rcases hcov (r, c) with ⟨t, hr, hc⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hr⟩, hc⟩
  have h15 : 15 ≤ ∑ r : Fin 5, (rowHits r).card := by
    have hle : ∑ _r : Fin 5, 3 ≤ ∑ r : Fin 5, (rowHits r).card :=
      Finset.sum_le_sum (fun r _ => hrow_ge r)
    have hconst : ∑ _r : Fin 5, (3 : ℕ) = 15 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hconst] at hle
    exact hle
  have hdouble : ∑ r : Fin 5, (rowHits r).card = 2 * m := by
    have h1 : ∀ r : Fin 5,
        (rowHits r).card = ∑ t : Fin m, (if c5EdgeCovers (tiles t).1 r then 1 else 0) :=
      fun r => Finset.card_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ t : Fin m,
        (∑ r : Fin 5, if c5EdgeCovers (tiles t).1 r then 1 else 0) = 2 := by
      intro t
      rw [← Finset.card_filter]
      exact c5_row_incidence_eq_two (tiles t).1
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  omega

/-- Minimum archive cardinality `M*_arc(C_5, 0)`. -/
noncomputable def c5MinArchiveCard : ℕ :=
  Nat.find (⟨3, c5_single_cover_achievable_three⟩ : ∃ m, HasC5Cover m)

/-- Minimum joint archive cardinality `M*_arc(C_5^{⊗ 2}, 0)`. -/
noncomputable def c5SqMinArchiveCard : ℕ :=
  Nat.find (⟨8, c5_sq_eight_tile_cover_achievable⟩ : ∃ m, HasC5SqCover m)

/-- **`THM-MONOIDAL-JOINT-ADV` Witness (`c5_sq_strict_joint_compression_advantage`)**:
Machine-checked proof that `M*(C_5) = 3`, `M*(C_5^{⊗ 2}) = 8`, and strict joint archiving
advantage holds: `8 < 3 * 3 = 9` (driven by the Law II fractional gap `5/2 < 3`). -/
theorem c5_sq_strict_joint_compression_advantage :
    c5MinArchiveCard = 3 ∧
    c5SqMinArchiveCard = 8 ∧
    c5SqMinArchiveCard < c5MinArchiveCard * c5MinArchiveCard := by
  have h1 : c5MinArchiveCard = 3 := by
    unfold c5MinArchiveCard
    apply le_antisymm
    · exact Nat.find_min' _ c5_single_cover_achievable_three
    · exact c5_single_cover_ge_three _ (Nat.find_spec _)
  have h2 : c5SqMinArchiveCard = 8 := by
    unfold c5SqMinArchiveCard
    apply le_antisymm
    · exact Nat.find_min' _ c5_sq_eight_tile_cover_achievable
    · exact c5_sq_cover_ge_eight _ (Nat.find_spec _)
  refine ⟨h1, h2, ?_⟩
  omega

/-- **Shannon Dual 5-Codeword Packing on `C_5 ⊠ C_5` (`c5_sq_shannon_five_codewords_packing`)**:
The 5 diagonal codewords `{(k, 2k mod 5) : k ∈ Fin 5}` are pairwise non-confusable under EVERY
`2 × 2` torus tile (proving `α(C_5^{⊠ 2}) ≥ 5 > 4 = α(C_5)^2`, Shannon's 1956 capacity witness). -/
theorem c5_sq_shannon_five_codewords_packing :
    let code5 : Fin 5 → Fin 5 × Fin 5 := fun k => (k, ⟨(2 * k.1) % 5, by omega⟩)
    (∀ i j : Fin 5, i ≠ j →
      ∀ a : Fin 5 × Fin 5, ¬ (c5SqTileCovers a (code5 i) ∧ c5SqTileCovers a (code5 j))) ∧
    (2 * 2 < 5) := by
  dsimp only
  refine ⟨?_, by omega⟩
  intro i j hne a ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
  have hval : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  rcases a with ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  dsimp only [c5EdgeCovers] at hi1 hi2 hj1 hj2
  rcases hi1 with hi1 | hi1 <;> rcases hj1 with hj1 | hj1 <;>
    rcases hi2 with hi2 | hi2 <;> rcases hj2 with hj2 | hj2 <;> omega

end C5MonoidalGap

/-! ## Section 3: Exact `C_4` Zero-Gap Converse (`M*(C_4^{⊗ 2}) = 4 = 2 * 2`) -/

section C4ZeroGapConverse

open Classical

/-- Single-copy `C_4` edge-covering relation: action `a ∈ Fin 4` covers vertices `a` and `a + 1 (mod 4)`. -/
def c4EdgeCovers (a v : Fin 4) : Prop :=
  v.1 = a.1 ∨ v.1 = (a.1 + 1) % 4

/-- Existence of an `m`-tile edge cover of the bipartite 4-cycle `C_4`. -/
def HasC4Cover (m : ℕ) : Prop :=
  ∃ tiles : Fin m → Fin 4, ∀ v : Fin 4, ∃ t : Fin m, c4EdgeCovers (tiles t) v

/-- Product `C_4 × C_4` tile covering relation (`2 × 2` cyclic tile). -/
def c4SqTileCovers (a p : Fin 4 × Fin 4) : Prop :=
  c4EdgeCovers a.1 p.1 ∧ c4EdgeCovers a.2 p.2

/-- Existence of an `m`-tile simultaneous cover of `C_4 × C_4` under `⊗_max`. -/
def HasC4SqCover (m : ℕ) : Prop :=
  ∃ tiles : Fin m → Fin 4 × Fin 4, ∀ p : Fin 4 × Fin 4, ∃ t : Fin m, c4SqTileCovers (tiles t) p

/-- Opposite vertices `0` and `2` of `C_4` cannot be covered by any single edge `a ∈ Fin 4`. -/
private lemma c4_zero_two_disjoint (a : Fin 4) :
    ¬ (c4EdgeCovers a ⟨0, by omega⟩ ∧ c4EdgeCovers a ⟨2, by omega⟩) := by
  rintro ⟨h0, h2⟩
  rcases a with ⟨a, ha⟩
  dsimp only [c4EdgeCovers] at h0 h2
  rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2 <;> omega

/-- Single-copy `C_4` achievability: 2 edges `{0, 2}` cover all 4 vertices. -/
theorem c4_single_cover_achievable_two : HasC4Cover 2 := by
  let tiles2 : Fin 2 → Fin 4 := fun t =>
    match t.1 with
    | 0 => ⟨0, by omega⟩
    | _ => ⟨2, by omega⟩
  refine ⟨tiles2, fun v => ?_⟩
  rcases v with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ⟨⟨0, by omega⟩, by dsimp [c4EdgeCovers, tiles2]; omega⟩
  | 1, _ => exact ⟨⟨0, by omega⟩, by dsimp [c4EdgeCovers, tiles2]; omega⟩
  | 2, _ => exact ⟨⟨1, by omega⟩, by dsimp [c4EdgeCovers, tiles2]; omega⟩
  | 3, _ => exact ⟨⟨1, by omega⟩, by dsimp [c4EdgeCovers, tiles2]; omega⟩
  | _ + 4, _ => omega

/-- Single-copy `C_4` converse: every edge cover of `C_4` requires at least `2` edges. -/
theorem c4_single_cover_ge_two (m : ℕ) (h : HasC4Cover m) : 2 ≤ m := by
  rcases h with ⟨tiles, hcov⟩
  rcases hcov ⟨0, by omega⟩ with ⟨t0, h0⟩
  rcases hcov ⟨2, by omega⟩ with ⟨t2, h2⟩
  have hne : t0 ≠ t2 := by
    intro heq
    rw [heq] at h0
    exact c4_zero_two_disjoint (tiles t2) ⟨h0, h2⟩
  have hval : t0.1 ≠ t2.1 := fun heq => hne (Fin.ext heq)
  have hlt0 := t0.2
  have hlt2 := t2.2
  omega

/-- Product `C_4 × C_4` achievability: 4 product tiles `{(0,0), (0,2), (2,0), (2,2)}`. -/
theorem c4_sq_cover_achievable_four : HasC4SqCover 4 := by
  let tiles4 : Fin 4 → Fin 4 × Fin 4 := fun t =>
    match t.1 with
    | 0 => (⟨0, by omega⟩, ⟨0, by omega⟩)
    | 1 => (⟨0, by omega⟩, ⟨2, by omega⟩)
    | 2 => (⟨2, by omega⟩, ⟨0, by omega⟩)
    | _ => (⟨2, by omega⟩, ⟨2, by omega⟩)
  refine ⟨tiles4, fun p => ?_⟩
  rcases p with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  match r, c, hr, hc with
  | 0, 0, _, _ => exact ⟨⟨0, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 0, 1, _, _ => exact ⟨⟨0, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 1, 0, _, _ => exact ⟨⟨0, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 1, 1, _, _ => exact ⟨⟨0, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 0, 2, _, _ => exact ⟨⟨1, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 0, 3, _, _ => exact ⟨⟨1, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 1, 2, _, _ => exact ⟨⟨1, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 1, 3, _, _ => exact ⟨⟨1, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 2, 0, _, _ => exact ⟨⟨2, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 2, 1, _, _ => exact ⟨⟨2, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 3, 0, _, _ => exact ⟨⟨2, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 3, 1, _, _ => exact ⟨⟨2, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 2, 2, _, _ => exact ⟨⟨3, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 2, 3, _, _ => exact ⟨⟨3, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 3, 2, _, _ => exact ⟨⟨3, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | 3, 3, _, _ => exact ⟨⟨3, by omega⟩, by dsimp [c4SqTileCovers, c4EdgeCovers, tiles4]; omega⟩
  | _ + 4, _, _, _ => omega
  | _, _ + 4, _, _ => omega

/-- Product `C_4 × C_4` converse via 4-point dual packing `{(0,0), (0,2), (2,0), (2,2)}`:
no two of the 4 packing points share a tile, forcing `4 ≤ m`. -/
theorem c4_sq_cover_ge_four (m : ℕ) (h : HasC4SqCover m) : 4 ≤ m := by
  rcases h with ⟨tiles, hcov⟩
  let pts4 : Fin 4 → Fin 4 × Fin 4 := fun i =>
    match i.1 with
    | 0 => (⟨0, by omega⟩, ⟨0, by omega⟩)
    | 1 => (⟨0, by omega⟩, ⟨2, by omega⟩)
    | 2 => (⟨2, by omega⟩, ⟨0, by omega⟩)
    | _ => (⟨2, by omega⟩, ⟨2, by omega⟩)
  let assign : Fin 4 → Fin m := fun i => (hcov (pts4 i)).choose
  have hinj : Function.Injective assign := by
    intro i j hij
    have hi : c4SqTileCovers (tiles (assign i)) (pts4 i) := (hcov (pts4 i)).choose_spec
    have hj : c4SqTileCovers (tiles (assign j)) (pts4 j) := (hcov (pts4 j)).choose_spec
    rw [hij] at hi
    by_contra hne
    have hval : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases hi with ⟨hi1, hi2⟩
    rcases hj with ⟨hj1, hj2⟩
    rcases i with ⟨i, hi_lt⟩
    rcases j with ⟨j, hj_lt⟩
    match i, j, hi_lt, hj_lt with
    | 0, 1, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨1, by omega⟩)).2 ⟨hi2, hj2⟩
    | 1, 0, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨0, by omega⟩)).2 ⟨hj2, hi2⟩
    | 0, 2, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨2, by omega⟩)).1 ⟨hi1, hj1⟩
    | 2, 0, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨0, by omega⟩)).1 ⟨hj1, hi1⟩
    | 0, 3, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨3, by omega⟩)).1 ⟨hi1, hj1⟩
    | 3, 0, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨0, by omega⟩)).1 ⟨hj1, hi1⟩
    | 1, 2, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨2, by omega⟩)).1 ⟨hi1, hj1⟩
    | 2, 1, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨1, by omega⟩)).1 ⟨hj1, hi1⟩
    | 1, 3, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨3, by omega⟩)).1 ⟨hi1, hj1⟩
    | 3, 1, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨1, by omega⟩)).1 ⟨hj1, hi1⟩
    | 2, 3, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨3, by omega⟩)).2 ⟨hi2, hj2⟩
    | 3, 2, _, _ => exact c4_zero_two_disjoint (tiles (assign ⟨2, by omega⟩)).2 ⟨hj2, hi2⟩
    | 0, 0, _, _ => exact hval rfl
    | 1, 1, _, _ => exact hval rfl
    | 2, 2, _, _ => exact hval rfl
    | 3, 3, _, _ => exact hval rfl
    | _ + 4, _, _, _ => omega
    | _, _ + 4, _, _ => omega
  have hcard := Fintype.card_le_of_injective assign hinj
  simp only [Fintype.card_fin] at hcard
  exact hcard

/-- Minimum archive cardinality `M*_arc(C_4, 0)`. -/
noncomputable def c4MinArchiveCard : ℕ :=
  Nat.find (⟨2, c4_single_cover_achievable_two⟩ : ∃ m, HasC4Cover m)

/-- Minimum joint archive cardinality `M*_arc(C_4^{⊗ 2}, 0)`. -/
noncomputable def c4SqMinArchiveCard : ℕ :=
  Nat.find (⟨4, c4_sq_cover_achievable_four⟩ : ∃ m, HasC4SqCover m)

/-- **Exact `C_4` Zero-Gap Converse (`c4_sq_zero_gap_converse`)**:
Bipartite `C_4` has zero fractional integrality gap (`M*_frac = M* = 2`), and therefore zero
joint archiving advantage on `C_4^{⊗ 2}`: `M*(C_4^{⊗ 2}) = 4 = 2 * 2`. -/
theorem c4_sq_zero_gap_converse :
    c4MinArchiveCard = 2 ∧
    c4SqMinArchiveCard = 4 ∧
    c4SqMinArchiveCard = c4MinArchiveCard * c4MinArchiveCard := by
  have h1 : c4MinArchiveCard = 2 := by
    unfold c4MinArchiveCard
    apply le_antisymm
    · exact Nat.find_min' _ c4_single_cover_achievable_two
    · exact c4_single_cover_ge_two _ (Nat.find_spec _)
  have h2 : c4SqMinArchiveCard = 4 := by
    unfold c4SqMinArchiveCard
    apply le_antisymm
    · exact Nat.find_min' _ c4_sq_cover_achievable_four
    · exact c4_sq_cover_ge_four _ (Nat.find_spec _)
  refine ⟨h1, h2, ?_⟩
  omega

end C4ZeroGapConverse

/-! ## Section 4: Exact Discrete `CE-MON-MIX` Non-Product Fiber & Bayes Error Floor `1/4 > 0` -/

section CounterexampleMonMix

/-- Co-channel additive binary mixing observation `Y = Z₁ + Z₂ ∈ {0, 1, 2}` (`CE-MON-MIX`). -/
def cochannelSumObs (z : Bool × Bool) : Fin 3 :=
  match z with
  | (false, false) => ⟨0, by omega⟩
  | (false, true)  => ⟨1, by omega⟩
  | (true,  false) => ⟨1, by omega⟩
  | (true,  true)  => ⟨2, by omega⟩

/-- Co-channel collision observational fiber `Θ_{Y=1} = {(false, true), (true, false)}`. -/
def cochannelSumFiber1 : Set (Bool × Bool) :=
  { z : Bool × Bool | cochannelSumObs z = ⟨1, by omega⟩ }

/-- **`CE-MON-MIX` Part 1 (`ce_mon_mix_fiber_not_product`)**:
The additive co-channel collision fiber `Θ_{Y=1} = {(false, true), (true, false)}` CANNOT factor
as ANY Cartesian product `A × B ⊆ Bool × Bool`, proving breakdown of monoidal fiber
factorization under physical co-channel mixing. -/
theorem ce_mon_mix_fiber_not_product :
    ¬ ∃ (A B : Set Bool), ∀ z : Bool × Bool, z ∈ cochannelSumFiber1 ↔ z.1 ∈ A ∧ z.2 ∈ B := by
  rintro ⟨A, B, hfac⟩
  have h01 : (false, true) ∈ cochannelSumFiber1 := rfl
  have h10 : (true, false) ∈ cochannelSumFiber1 := rfl
  have hA0 : false ∈ A := ((hfac (false, true)).mp h01).1
  have hB0 : false ∈ B := ((hfac (true, false)).mp h10).2
  have h00 : (false, false) ∈ cochannelSumFiber1 := (hfac (false, false)).mpr ⟨hA0, hB0⟩
  have hEq : (⟨0, by omega⟩ : Fin 3) = ⟨1, by omega⟩ := h00
  have hv : (0 : ℕ) = 1 := congrArg Fin.val hEq
  omega

/-- Exact 0–1 Bayes joint recovery risk of any decoder `dec : Fin 3 → Bool × Bool` observing
`Y = Z₁ + Z₂` on uniform `Z = (Z₁, Z₂) ∈ Bool × Bool`. -/
noncomputable def ceMonMixBayesRisk (dec : Fin 3 → Bool × Bool) : ℝ :=
  (1 / 4 : ℝ) *
    ((if dec ⟨0, by omega⟩ = (false, false) then (0 : ℝ) else 1) +
     (if dec ⟨1, by omega⟩ = (false, true)  then (0 : ℝ) else 1) +
     (if dec ⟨1, by omega⟩ = (true,  false) then (0 : ℝ) else 1) +
     (if dec ⟨2, by omega⟩ = (true,  true)  then (0 : ℝ) else 1))

/-- **`CE-MON-MIX` Part 2 (`ce_mon_mix_bayes_error_floor_and_attained`)**:
Every deterministic decoder observing only the mixed sum `Y = Z₁ + Z₂` incurs exact Bayes 0–1
error `≥ 1/4 > 0` (versus `0` on the unmixed product channel), and `1/4` is sharply attained. -/
theorem ce_mon_mix_bayes_error_floor_and_attained :
    (∀ dec : Fin 3 → Bool × Bool, (1 / 4 : ℝ) ≤ ceMonMixBayesRisk dec) ∧
    (∃ dec : Fin 3 → Bool × Bool, ceMonMixBayesRisk dec = 1 / 4) ∧
    ((0 : ℝ) < 1 / 4) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro dec
    unfold ceMonMixBayesRisk
    have h0 : (0 : ℝ) ≤ if dec ⟨0, by omega⟩ = (false, false) then (0 : ℝ) else 1 := by
      split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if dec ⟨2, by omega⟩ = (true, true) then (0 : ℝ) else 1 := by
      split_ifs <;> norm_num
    have hmid : (1 : ℝ) ≤
        (if dec ⟨1, by omega⟩ = (false, true) then (0 : ℝ) else 1) +
        (if dec ⟨1, by omega⟩ = (true, false) then (0 : ℝ) else 1) := by
      generalize dec ⟨1, by omega⟩ = p
      rcases p with ⟨b1, b2⟩
      cases b1 <;> cases b2 <;> norm_num
    linarith
  · let decOpt : Fin 3 → Bool × Bool := fun y =>
      match y.1 with
      | 0 => (false, false)
      | 1 => (false, true)
      | _ => (true, true)
    refine ⟨decOpt, ?_⟩
    unfold ceMonMixBayesRisk
    dsimp only [decOpt]
    norm_num

end CounterexampleMonMix

end EMFFUnified.MonoidalExp
