/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import EMFFUnified.MasterObject

/-!
# Theorem U-Cont Metric Sharpness, Right-Continuity & Necessity Counterexamples (`EMFFUnified/TheoremUContFiniteAndMetric.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 module authored by GUT-01 extending
`EMFFUnified.MasterObject` (1:1 aligned with `modules/GUT_01_master_object_theorem_u_cont.md`,
`board/lemmas/L01_theorem_u_cont.md`, and `certificates/verify_theorem_u_cont.py`):

1. **Category Laws for `ExpMorphism` (`FOUND-E`, Prop. 2.3)**:
   Identity, contravariant composition, associativity, unit laws, and worst-case support-risk
   functorial pullback (`expMorphism_support_risk_pullback`).
2. **Exact Metric Covering-Number Sharpness (`THM-U-CONT` Part II-c)**:
   Proves `HasMetricArchive M r mArc ↔ HasExtBallCover M r mArc` and exact equality
   `minMetricArchiveCard = extCoveringNumber`, antitone tolerance scaling, and the exact
   1D unit-interval covering theorem (`unitInterval_exact_cover_achievable` &
   `unitInterval_exact_cover_converse`, establishing `M*_arc(r, 0) = ⌈1 / (2r)⌉`).
3. **Exact Right-Continuity of Monotone `ℕ`-Valued Step Functions & Finite Cover Minimums
   (`THM-U-CONT` Part III-b / `LEM-L01-3`)**:
   Proves bounded antitone `ℕ`-valued functions are eventually constant from the right
   (`antitone_nat_eventually_const_right`), derives exact right-continuity for any
   limit-closed feasibility family (`minCard_right_continuous_of_closed_limit`), and proves
   the concrete right-continuity / left-jump witness at `D₀ = 1/4` on `[0, 1]`
   (`unitInterval_right_continuity_and_left_jump_at_quarter`).
4. **Machine-Checked Proofs of Necessity Counterexamples `CE-U1`, `CE-U2`, `CE-U3`, `CE-U4`,
   and `CE-U5` (Compact-Domain Quantifier Split)**:
   - `ce_u1_a_lsc_failure_compact`: Failure of `a`-l.s.c. on compact `[0, 1]`.
   - `ce_u2_action_noncompact_failure`: Failure of `A`-compactness via `L(a) = 1 / (1 + a)` on `[0, ∞)`.
   - `ce_u3_theta_noncompact_failure`: Failure of `Θ`-total boundedness on `Θ = ℝ` (unbounded loss
     for every finite archive `mArc`).
   - `ce_u4_compact_unit_interval_usc_failure`: Failure of `θ`-u.s.c. on the **compact** unit
     interval `{θ : ℝ // 0 ≤ θ ∧ θ ≤ 1}` despite joint l.s.c. (`L = 1_{θ ≠ a}`).
   - `ce_u5_compact_theta_noncompact_query_split`: Strict quantifier split on compact `Θ = [0, 1]`
     and noncompact continuous ramp queries `Q = {(c, η) | 0 < η}`:
     `sup_q inf_{E,d} sup_θ L = 0 < 1/2 ≤ inf_{E,d} sup_q sup_θ L`.

All proofs use zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom
axioms, relying strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace EMFFUnified.TheoremUCont

open EMFFUnified.MasterObject

/-! ## Section 1: Category Laws & Risk Functoriality for `ExpMorphism` (`FOUND-E`) -/

section ExpCategory

/-- Identity morphism `id_E : E → E` in the core experiment category `Exp`. -/
def expMorphismId {Θ X Q A : Type*} [Fintype X]
    (E : StatisticalExperiment Θ X Q A) : ExpMorphism E E where
  fTheta := id
  fX := id
  fQ := id
  gA := id
  h_supp := fun _ _ h => h
  h_loss_dom := fun _ _ _ => le_refl _

/-- Composition `ψ ∘ φ : E₁ → E₃` in `Exp` (covariant on `Θ, X, Q`, contravariant on `A`). -/
def expMorphismComp {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ Θ₃ X₃ Q₃ A₃ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype X₃]
    {E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁}
    {E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂}
    {E₃ : StatisticalExperiment Θ₃ X₃ Q₃ A₃}
    (psi : ExpMorphism E₂ E₃) (phi : ExpMorphism E₁ E₂) : ExpMorphism E₁ E₃ where
  fTheta := fun θ₁ => psi.fTheta (phi.fTheta θ₁)
  fX := fun x₁ => psi.fX (phi.fX x₁)
  fQ := fun q₁ => psi.fQ (phi.fQ q₁)
  gA := fun a₃ => phi.gA (psi.gA a₃)
  h_supp := fun θ₁ x₁ hx₁ => psi.h_supp (phi.fTheta θ₁) (phi.fX x₁) (phi.h_supp θ₁ x₁ hx₁)
  h_loss_dom := fun θ₁ q₁ a₃ =>
    le_trans (phi.h_loss_dom θ₁ q₁ (psi.gA a₃))
      (psi.h_loss_dom (phi.fTheta θ₁) (phi.fQ q₁) a₃)

/-- Left identity law `id ∘ φ = φ` in `Exp`. -/
theorem expMorphism_id_comp {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*}
    [Fintype X₁] [Fintype X₂]
    {E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁}
    {E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂}
    (phi : ExpMorphism E₁ E₂) :
    expMorphismComp (expMorphismId E₂) phi = phi := rfl

/-- Right identity law `φ ∘ id = φ` in `Exp`. -/
theorem expMorphism_comp_id {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*}
    [Fintype X₁] [Fintype X₂]
    {E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁}
    {E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂}
    (phi : ExpMorphism E₁ E₂) :
    expMorphismComp phi (expMorphismId E₁) = phi := rfl

/-- Associativity `(χ ∘ ψ) ∘ φ = χ ∘ (ψ ∘ φ)` in `Exp`. -/
theorem expMorphism_comp_assoc
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ Θ₃ X₃ Q₃ A₃ Θ₄ X₄ Q₄ A₄ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [Fintype X₄]
    {E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁}
    {E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂}
    {E₃ : StatisticalExperiment Θ₃ X₃ Q₃ A₃}
    {E₄ : StatisticalExperiment Θ₄ X₄ Q₄ A₄}
    (chi : ExpMorphism E₃ E₄) (psi : ExpMorphism E₂ E₃) (phi : ExpMorphism E₁ E₂) :
    expMorphismComp (expMorphismComp chi psi) phi =
      expMorphismComp chi (expMorphismComp psi phi) := rfl

/-- **GUT-01 Proposition 2.3 (Part 2 — Monotone Support-Risk Functor)**:
If `φ : E₁ → E₂` is a morphism in `Exp` and `dec₂ : X₂ → Q₂ → A₂` achieves support worst-case
loss `≤ D` on `E₂`, then the pulled-back decoder `x₁ q₁ ↦ φ.gA (dec₂ (φ.fX x₁) (φ.fQ q₁))`
achieves support worst-case loss `≤ D` on `E₁`. -/
theorem expMorphism_support_risk_pullback
    {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    {E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁}
    {E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂}
    (phi : ExpMorphism E₁ E₂) (D : ℝ)
    (dec₂ : X₂ → Q₂ → A₂)
    (hdec₂ : ∀ θ₂ x₂ q₂, x₂ ∈ E₂.suppP θ₂ → E₂.loss θ₂ q₂ (dec₂ x₂ q₂) ≤ D) :
    ∃ dec₁ : X₁ → Q₁ → A₁,
      ∀ θ₁ x₁ q₁, x₁ ∈ E₁.suppP θ₁ → E₁.loss θ₁ q₁ (dec₁ x₁ q₁) ≤ D := by
  refine ⟨fun x₁ q₁ => phi.gA (dec₂ (phi.fX x₁) (phi.fQ q₁)), fun θ₁ x₁ q₁ hx₁ => ?_⟩
  have hx₂ : phi.fX x₁ ∈ E₂.suppP (phi.fTheta θ₁) := phi.h_supp θ₁ x₁ hx₁
  exact le_trans (phi.h_loss_dom θ₁ q₁ (dec₂ (phi.fX x₁) (phi.fQ q₁)))
    (hdec₂ (phi.fTheta θ₁) (phi.fX x₁) (phi.fQ q₁) hx₂)

end ExpCategory

/-! ## Section 2: Exact Metric Covering-Number Sharpness (`THM-U-CONT` Part II-c) -/

section MetricCoveringSharpness

/-- Metric-distortion operational target `(Θ, A, d)` where `d : Θ → A → ℝ` measures distortion
between a source state `θ ∈ Θ` and an external reconstruction action `a ∈ A`. -/
structure MetricTargetSpace (Θ A : Type*) where
  /-- Distortion distance `d(θ, a) ≥ 0`. -/
  dist : Θ → A → ℝ
  /-- Pointwise nonnegativity of distortion. -/
  dist_nonneg : ∀ θ a, 0 ≤ dist θ a

/-- Existence of a deterministic `mArc`-state archive `(enc, dec)` at depth `k_read = 0` achieving
uniform worst-case distortion `≤ r`. -/
def HasMetricArchive {Θ A : Type*} (M : MetricTargetSpace Θ A) (r : ℝ) (mArc : ℕ) : Prop :=
  ∃ (enc : Θ → Fin mArc) (dec : Fin mArc → A), ∀ θ : Θ, M.dist θ (dec (enc θ)) ≤ r

/-- Existence of an external closed `r`-ball cover of `Θ` by `mArc` centers in `A`. -/
def HasExtBallCover {Θ A : Type*} (M : MetricTargetSpace Θ A) (r : ℝ) (mArc : ℕ) : Prop :=
  ∃ centers : Fin mArc → A, ∀ θ : Θ, ∃ m : Fin mArc, M.dist θ (centers m) ≤ r

/-- **`THM-U-CONT` Part II-c Equivalence (`metric_archive_iff_ext_ball_cover`)**:
At adaptive depth `k_read = 0`, an `mArc`-symbol metric archive with worst-case distortion `≤ r`
exists **if and only if** `Θ` is covered by `mArc` closed `r`-balls centered in `A`. -/
theorem metric_archive_iff_ext_ball_cover {Θ A : Type*}
    (M : MetricTargetSpace Θ A) (r : ℝ) (mArc : ℕ) :
    HasMetricArchive M r mArc ↔ HasExtBallCover M r mArc := by
  constructor
  · rintro ⟨enc, dec, hle⟩
    exact ⟨dec, fun θ => ⟨enc θ, hle θ⟩⟩
  · rintro ⟨centers, hcov⟩
    classical
    exact ⟨fun θ => (hcov θ).choose, centers, fun θ => (hcov θ).choose_spec⟩

/-- Minimum feasible archive cardinality `M*_arc(r, 0)` for a metric target space. -/
noncomputable def minMetricArchiveCard {Θ A : Type*}
    (M : MetricTargetSpace Θ A) (r : ℝ)
    (hEx : ∃ m : ℕ, HasMetricArchive M r m) : ℕ :=
  Nat.find hEx

/-- Exact external metric covering number `N_ext(Θ, d, r)` by closed `r`-balls centered in `A`. -/
noncomputable def extCoveringNumber {Θ A : Type*}
    (M : MetricTargetSpace Θ A) (r : ℝ)
    (hEx : ∃ m : ℕ, HasExtBallCover M r m) : ℕ :=
  Nat.find hEx

/-- **`THM-U-CONT` Part II-c Sharpness Equality (`theorem_u_cont_metric_covering_sharpness`)**:
Exact equality `M*_arc(r, 0) = N_ext(Θ, d, r)` for every metric-distortion target space. -/
theorem theorem_u_cont_metric_covering_sharpness {Θ A : Type*}
    (M : MetricTargetSpace Θ A) (r : ℝ)
    (hArch : ∃ m : ℕ, HasMetricArchive M r m)
    (hCov : ∃ m : ℕ, HasExtBallCover M r m) :
    minMetricArchiveCard M r hArch = extCoveringNumber M r hCov := by
  apply le_antisymm
  · apply Nat.find_min' hArch
    exact (metric_archive_iff_ext_ball_cover M r (Nat.find hCov)).mpr (Nat.find_spec hCov)
  · apply Nat.find_min' hCov
    exact (metric_archive_iff_ext_ball_cover M r (Nat.find hArch)).mp (Nat.find_spec hArch)

/-- Monotonicity of `HasExtBallCover` in the covering radius `r`. -/
lemma hasExtBallCover_mono {Θ A : Type*} (M : MetricTargetSpace Θ A)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (m : ℕ) (h : HasExtBallCover M r₁ m) :
    HasExtBallCover M r₂ m := by
  rcases h with ⟨centers, hcov⟩
  refine ⟨centers, fun θ => ?_⟩
  rcases hcov θ with ⟨idx, hle⟩
  exact ⟨idx, le_trans hle hr⟩

/-- Antitone monotonicity of `extCoveringNumber` in radius `r`: looser distortion never requires
more covering balls. -/
theorem extCoveringNumber_antitone {Θ A : Type*} (M : MetricTargetSpace Θ A)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (h₁ : ∃ m : ℕ, HasExtBallCover M r₁ m)
    (h₂ : ∃ m : ℕ, HasExtBallCover M r₂ m) :
    extCoveringNumber M r₂ h₂ ≤ extCoveringNumber M r₁ h₁ := by
  apply Nat.find_min' h₂
  exact hasExtBallCover_mono M hr (Nat.find h₁) (Nat.find_spec h₁)

/-- Compact unit interval `[0, 1]` subtype. -/
abbrev UnitInterval : Type := { θ : ℝ // 0 ≤ θ ∧ θ ≤ 1 }

/-- Canonical 1D compact metric target space `([0, 1], [0, 1], |θ - a|)`. -/
def unitIntervalMetric : MetricTargetSpace UnitInterval UnitInterval where
  dist := fun θ a => |θ.1 - a.1|
  dist_nonneg := fun _ _ => abs_nonneg _

/-- Elementary integer-binning lemma without external floor imports: every `x ∈ [0, n]` (`n ≥ 1`)
lies in some unit bin `[k, k + 1]` with `k < n`. -/
private lemma exists_nat_bin_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx0 : 0 ≤ x) (hxn : x ≤ (n : ℝ)) :
    ∃ k : ℕ, k < n ∧ (k : ℝ) ≤ x ∧ x ≤ (k : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨0, by omega, ?_, ?_⟩
      · simpa using hx0
      · simpa using hxn
    | succ m' =>
      by_cases hle : x ≤ ((m' + 1 : ℕ) : ℝ)
      · rcases ih (by omega) hle with ⟨k, hkm, hkx, hxk⟩
        exact ⟨k, by omega, hkx, hxk⟩
      · refine ⟨m' + 1, by omega, ?_, ?_⟩
        · linarith
        · rw [Nat.cast_add, Nat.cast_one] at hxn ⊢
          linarith

/-- **1D Exact Achievability (`unitInterval_exact_cover_achievable`)**:
For any `m ≥ 1` and radius `r ≥ 1 / (2 * m)`, the compact unit interval `[0, 1]` admits an exact
`m`-ball cover with uniform centers `c_k = (2k + 1) / (2m) ∈ [0, 1]`. -/
theorem unitInterval_exact_cover_achievable (m : ℕ) (hm : 1 ≤ m) (r : ℝ)
    (hr : 1 / (2 * (m : ℝ)) ≤ r) :
    HasExtBallCover unitIntervalMetric r m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let centers : Fin m → UnitInterval := fun k =>
    ⟨(2 * (k.1 : ℝ) + 1) / (2 * (m : ℝ)), by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        have hk : (k.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.2
        linarith⟩
  refine ⟨centers, fun θ => ?_⟩
  have hxm : θ.1 * (m : ℝ) ≤ (m : ℝ) := by
    have := mul_le_mul_of_nonneg_right θ.2.2 hm_pos.le
    simpa using this
  rcases exists_nat_bin_le hm (θ.1 * (m : ℝ)) (mul_nonneg θ.2.1 hm_pos.le) hxm with
    ⟨k, hkm, hkx, hxk⟩
  refine ⟨⟨k, hkm⟩, ?_⟩
  change |θ.1 - (2 * (k : ℝ) + 1) / (2 * (m : ℝ))| ≤ r
  have hhalf : |θ.1 - (2 * (k : ℝ) + 1) / (2 * (m : ℝ))| ≤ 1 / (2 * (m : ℝ)) := by
    rw [abs_le]
    have h1 : (k : ℝ) / (m : ℝ) ≤ θ.1 := (div_le_iff₀ hm_pos).mpr hkx
    have h2 : θ.1 ≤ ((k : ℝ) + 1) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hxk
    have hlo : (2 * (k : ℝ) + 1) / (2 * (m : ℝ)) - 1 / (2 * (m : ℝ)) = (k : ℝ) / (m : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    have hhi : (2 * (k : ℝ) + 1) / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = ((k : ℝ) + 1) / (m : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    constructor <;> linarith
  exact le_trans hhalf hr

/-- **1D Exact Converse (`unitInterval_exact_cover_converse`)**:
For any `m ≥ 1` and radius `r < 1 / (2 * m)`, NO `m`-center cover of `[0, 1]` exists (proved via
exact pigeonhole on the `m + 1` equally spaced points `{i / m : i = 0, ..., m}`). -/
theorem unitInterval_exact_cover_converse (m : ℕ) (hm : 1 ≤ m) (r : ℝ)
    (hr : r < 1 / (2 * (m : ℝ))) :
    ¬ HasExtBallCover unitIntervalMetric r m := by
  rintro ⟨centers, hcov⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let pts : Fin (m + 1) → UnitInterval := fun i =>
    ⟨(i.1 : ℝ) / (m : ℝ), by
      constructor
      · positivity
      · rw [div_le_one hm_pos]
        exact_mod_cast (Nat.lt_succ_iff.mp i.2)⟩
  classical
  let assign : Fin (m + 1) → Fin m := fun i => (hcov (pts i)).choose
  have hnotinj : ¬ Function.Injective assign := by
    intro hinj
    have hle := Fintype.card_le_of_injective assign hinj
    simp only [Fintype.card_fin] at hle
    omega
  have hpair : ∃ i j : Fin (m + 1), assign i = assign j ∧ i ≠ j := by
    by_contra hnone
    apply hnotinj
    intro i j hij
    by_contra hne
    exact hnone ⟨i, j, hij, hne⟩
  rcases hpair with ⟨i, j, heq, hne⟩
  have hi_le : |(pts i).1 - (centers (assign i)).1| ≤ r := (hcov (pts i)).choose_spec
  have hj_le : |(pts j).1 - (centers (assign j)).1| ≤ r := (hcov (pts j)).choose_spec
  rw [← heq] at hj_le
  have htri : |(pts i).1 - (pts j).1| ≤ 2 * r := by
    have hi' := abs_le.mp hi_le
    have hj' := abs_le.mp hj_le
    rw [abs_le]
    constructor <;> linarith
  have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  have hsep : 1 / (m : ℝ) ≤ |(pts i).1 - (pts j).1| := by
    change 1 / (m : ℝ) ≤ |(i.1 : ℝ) / (m : ℝ) - (j.1 : ℝ) / (m : ℝ)|
    rcases lt_or_gt_of_ne hval_ne with hij | hji
    · have hge : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
      have hneg : (i.1 : ℝ) / (m : ℝ) - (j.1 : ℝ) / (m : ℝ) ≤ -(1 / (m : ℝ)) := by
        rw [← sub_div]
        have : -1 / (m : ℝ) = -(1 / (m : ℝ)) := by ring
        rw [← this]
        exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
      have habs := neg_le_abs ((i.1 : ℝ) / (m : ℝ) - (j.1 : ℝ) / (m : ℝ))
      linarith
    · have hge : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hji
      have hpos : 1 / (m : ℝ) ≤ (i.1 : ℝ) / (m : ℝ) - (j.1 : ℝ) / (m : ℝ) := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
      exact le_trans hpos (le_abs_self _)
  have h2r : 2 * r < 1 / (m : ℝ) := by
    have : 2 * (1 / (2 * (m : ℝ))) = 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    linarith
  linarith

/-- Any positive radius `r > 0` admits a finite external cover of `[0, 1]`. -/
theorem unitInterval_exists_finite_cover (r : ℝ) (hr : 0 < r) :
    ∃ m : ℕ, HasExtBallCover unitIntervalMetric r m := by
  rcases exists_nat_gt (1 / (2 * r)) with ⟨n, hn⟩
  refine ⟨n + 1, unitInterval_exact_cover_achievable (n + 1) (by omega) r ?_⟩
  have hn1 : (1 : ℝ) / (2 * r) < ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hpos : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hmul := mul_lt_mul_of_pos_right hn1 (show (0 : ℝ) < 2 * r by positivity)
  have hlhs : 1 / (2 * r) * (2 * r) = 1 := by
    have h2r_ne : (2 * r : ℝ) ≠ 0 := by positivity
    exact one_div_mul_cancel h2r_ne
  rw [hlhs] at hmul
  have hcomm : r * (2 * ((n + 1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) * (2 * r) := by ring
  linarith

end MetricCoveringSharpness

/-! ## Section 3: Exact Right-Continuity of Monotone `ℕ`-Valued Functions (`THM-U-CONT` Part III-b) -/

section RightContinuity

/-- Elementary finite-ceiling maximizer lemma on `ℕ`: any nonempty bounded predicate `P : ℕ → Prop`
attains a maximum `m₀ ≤ B`. -/
private lemma exists_max_nat_le (P : ℕ → Prop) :
    ∀ B : ℕ, (∃ n : ℕ, n ≤ B ∧ P n) → ∃ m₀ : ℕ, m₀ ≤ B ∧ P m₀ ∧ ∀ n : ℕ, n ≤ B → P n → n ≤ m₀ := by
  intro B
  induction B with
  | zero =>
    rintro ⟨n, hn, hP⟩
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨0, le_refl 0, hP, fun k hk _ => by omega⟩
  | succ b ih =>
    rintro ⟨n, hn, hP⟩
    by_cases htop : P (b + 1)
    · exact ⟨b + 1, le_refl _, htop, fun k hk _ => hk⟩
    · have hne : n ≠ b + 1 := fun h => htop (h ▸ hP)
      rcases ih ⟨n, by omega, hP⟩ with ⟨m₀, hm₀, hPm₀, hmax⟩
      refine ⟨m₀, by omega, hPm₀, fun k hk hPk => ?_⟩
      have hkne : k ≠ b + 1 := fun h => htop (h ▸ hPk)
      exact hmax k (by omega) hPk

/-- **Step-Function Right-Stabilization Lemma (`antitone_nat_eventually_const_right`)**:
Every antitone function `f : ℝ → ℕ` that is bounded above on `(D, ∞)` is eventually constant on
some right neighborhood `(D, D + ε₀]` (attaining its exact right limit `M₀`). -/
theorem antitone_nat_eventually_const_right (f : ℝ → ℕ) (D : ℝ) (B : ℕ)
    (hanti : ∀ x y : ℝ, D < x → x ≤ y → f y ≤ f x)
    (hbound : ∀ eps : ℝ, 0 < eps → f (D + eps) ≤ B) :
    ∃ (M₀ : ℕ) (eps₀ : ℝ), 0 < eps₀ ∧
      (∀ eps : ℝ, 0 < eps → eps ≤ eps₀ → f (D + eps) = M₀) ∧
      (∀ eps : ℝ, 0 < eps → f (D + eps) ≤ M₀) := by
  let P : ℕ → Prop := fun n => ∃ eps : ℝ, 0 < eps ∧ f (D + eps) = n
  have hex : ∃ n : ℕ, n ≤ B ∧ P n := ⟨f (D + 1), hbound 1 zero_lt_one, ⟨1, zero_lt_one, rfl⟩⟩
  rcases exists_max_nat_le P B hex with ⟨M₀, _hM₀B, ⟨eps₀, heps₀, hfeps₀⟩, hmax⟩
  refine ⟨M₀, eps₀, heps₀, ?_, ?_⟩
  · intro eps heps hle
    have hge : M₀ ≤ f (D + eps) := by
      rw [← hfeps₀]
      exact hanti (D + eps) (D + eps₀) (by linarith) (by linarith)
    have hle_max : f (D + eps) ≤ M₀ :=
      hmax (f (D + eps)) (hbound eps heps) ⟨eps, heps, rfl⟩
    exact le_antisymm hle_max hge
  · intro eps heps
    exact hmax (f (D + eps)) (hbound eps heps) ⟨eps, heps, rfl⟩

/-- **`THM-U-CONT` Part III-b Algebraic Right-Continuity Theorem
(`minCard_right_continuous_of_closed_limit`)**:
For any monotone feasibility predicate `Feasible : ℝ → ℕ → Prop` obeying the compact limit-closure
property `(∀ ε > 0, Feasible (D + ε) M) → Feasible D M`, the minimum cardinality function
`M*(r) = Nat.find` is **strictly right-continuous** at `D`: `∃ ε₀ > 0, ∀ ε ∈ (0, ε₀], M*(D + ε) = M*(D)`. -/
theorem minCard_right_continuous_of_closed_limit
    (Feasible : ℝ → ℕ → Prop) (D : ℝ)
    (hmono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → ∀ M : ℕ, Feasible r₁ M → Feasible r₂ M)
    (hclosed : ∀ M : ℕ, (∀ eps : ℝ, 0 < eps → Feasible (D + eps) M) → Feasible D M)
    (hEx : ∀ r : ℝ, D ≤ r → ∃ M : ℕ, Feasible r M) :
    ∃ eps₀ : ℝ, 0 < eps₀ ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ eps₀ →
        Nat.find (hEx (D + eps) (by linarith)) = Nat.find (hEx D (le_refl D)) := by
  classical
  let f : ℝ → ℕ := fun r =>
    if hr : D ≤ r then Nat.find (hEx r hr) else 0
  have hf_eq : ∀ r (hr : D ≤ r), f r = Nat.find (hEx r hr) := by
    intro r hr
    change (if hr' : D ≤ r then Nat.find (hEx r hr') else 0) = Nat.find (hEx r hr)
    split_ifs with hr'
    · rfl
    · exact absurd hr hr'
  have hanti : ∀ x y : ℝ, D < x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    have hx' : D ≤ x := hx.le
    have hy' : D ≤ y := le_trans hx' hxy
    rw [hf_eq x hx', hf_eq y hy']
    exact Nat.find_min' (hEx y hy') (hmono x y hxy _ (Nat.find_spec (hEx x hx')))
  have hbound : ∀ eps : ℝ, 0 < eps → f (D + eps) ≤ Nat.find (hEx D (le_refl D)) := by
    intro eps heps
    rw [hf_eq (D + eps) (by linarith)]
    exact Nat.find_min' (hEx (D + eps) (by linarith))
      (hmono D (D + eps) (by linarith) _ (Nat.find_spec (hEx D (le_refl D))))
  rcases antitone_nat_eventually_const_right f D (Nat.find (hEx D (le_refl D))) hanti hbound with
    ⟨M₀, eps₀, heps₀, hconst, _hmax⟩
  have hfeasD : Feasible D M₀ := by
    apply hclosed M₀
    intro eps heps
    let eps' : ℝ := min eps eps₀
    have heps'_pos : 0 < eps' := lt_min heps heps₀
    have heps'_le : eps' ≤ eps₀ := min_le_right eps eps₀
    have hval : Nat.find (hEx (D + eps') (by linarith)) = M₀ := by
      rw [← hf_eq (D + eps') (by linarith)]
      exact hconst eps' heps'_pos heps'_le
    have hspec : Feasible (D + eps') M₀ := by
      rw [← hval]
      exact Nat.find_spec (hEx (D + eps') (by linarith))
    exact hmono (D + eps') (D + eps) (by linarith [min_le_left eps eps₀]) M₀ hspec
  have hM0_eq : M₀ = Nat.find (hEx D (le_refl D)) := by
    apply le_antisymm
    · have h1 := hbound eps₀ heps₀
      rw [hconst eps₀ heps₀ (le_refl eps₀)] at h1
      exact h1
    · exact Nat.find_min' (hEx D (le_refl D)) hfeasD
  refine ⟨eps₀, heps₀, fun eps heps hle => ?_⟩
  rw [← hf_eq (D + eps) (by linarith), hconst eps heps hle, hM0_eq]

/-- **Concrete 1D Right-Continuity & Left-Jump Witness at `D₀ = 1/4` (`Case A1`)**:
For `unitIntervalMetric`, `extCoveringNumber(1/4) = 2`, `extCoveringNumber(1/4 + ε) = 2` for
every `0 < ε < 1/4` (right-continuous), whereas `extCoveringNumber(1/4 - ε) = 3` for every
`0 < ε < 1/12` (strict left jump). -/
theorem unitInterval_right_continuity_and_left_jump_at_quarter :
    (extCoveringNumber unitIntervalMetric (1 / 4 : ℝ)
      (unitInterval_exists_finite_cover (1 / 4 : ℝ) (by norm_num)) = 2) ∧
    (∀ eps : ℝ, 0 < eps → eps < 1 / 4 →
      extCoveringNumber unitIntervalMetric (1 / 4 + eps)
        (unitInterval_exists_finite_cover (1 / 4 + eps) (by linarith)) = 2) ∧
    (∀ eps : ℝ, 0 < eps → eps < 1 / 12 →
      extCoveringNumber unitIntervalMetric (1 / 4 - eps)
        (unitInterval_exists_finite_cover (1 / 4 - eps) (by linarith)) = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · have hEx := unitInterval_exists_finite_cover (1 / 4 : ℝ) (by norm_num)
    change Nat.find hEx = 2
    apply le_antisymm
    · exact Nat.find_min' hEx (unitInterval_exact_cover_achievable 2 (by omega) (1 / 4) (by norm_num))
    · have hspec : HasExtBallCover unitIntervalMetric (1 / 4 : ℝ) (Nat.find hEx) := Nat.find_spec hEx
      by_contra hlt
      have hlt' : Nat.find hEx < 2 := Nat.lt_of_not_ge hlt
      match hm : Nat.find hEx with
      | 0 =>
        rw [hm] at hspec
        rcases hspec with ⟨_, hcov⟩
        rcases hcov ⟨0, le_refl 0, zero_le_one⟩ with ⟨idx, _⟩
        exact Fin.elim0 idx
      | 1 =>
        rw [hm] at hspec
        exact unitInterval_exact_cover_converse 1 (by omega) (1 / 4) (by norm_num) hspec
      | k + 2 =>
        omega
  · intro eps heps1 heps2
    have hEx := unitInterval_exists_finite_cover (1 / 4 + eps) (by linarith)
    change Nat.find hEx = 2
    apply le_antisymm
    · exact Nat.find_min' hEx
        (unitInterval_exact_cover_achievable 2 (by omega) (1 / 4 + eps) (by norm_num; linarith))
    · have hspec : HasExtBallCover unitIntervalMetric (1 / 4 + eps) (Nat.find hEx) := Nat.find_spec hEx
      by_contra hlt
      have hlt' : Nat.find hEx < 2 := Nat.lt_of_not_ge hlt
      match hm : Nat.find hEx with
      | 0 =>
        rw [hm] at hspec
        rcases hspec with ⟨_, hcov⟩
        rcases hcov ⟨0, le_refl 0, zero_le_one⟩ with ⟨idx, _⟩
        exact Fin.elim0 idx
      | 1 =>
        rw [hm] at hspec
        exact unitInterval_exact_cover_converse 1 (by omega) (1 / 4 + eps)
          (by norm_num; linarith) hspec
      | k + 2 =>
        omega
  · intro eps heps1 heps2
    have hEx := unitInterval_exists_finite_cover (1 / 4 - eps) (by linarith)
    change Nat.find hEx = 3
    apply le_antisymm
    · exact Nat.find_min' hEx
        (unitInterval_exact_cover_achievable 3 (by omega) (1 / 4 - eps) (by norm_num; linarith))
    · have hspec : HasExtBallCover unitIntervalMetric (1 / 4 - eps) (Nat.find hEx) := Nat.find_spec hEx
      by_contra hlt
      have hlt' : Nat.find hEx < 3 := Nat.lt_of_not_ge hlt
      match hm : Nat.find hEx with
      | 0 =>
        rw [hm] at hspec
        rcases hspec with ⟨_, hcov⟩
        rcases hcov ⟨0, le_refl 0, zero_le_one⟩ with ⟨idx, _⟩
        exact Fin.elim0 idx
      | 1 =>
        rw [hm] at hspec
        exact unitInterval_exact_cover_converse 1 (by omega) (1 / 4 - eps)
          (by norm_num; linarith) hspec
      | 2 =>
        rw [hm] at hspec
        exact unitInterval_exact_cover_converse 2 (by omega) (1 / 4 - eps)
          (by norm_num; linarith) hspec
      | k + 3 =>
        omega

end RightContinuity

/-! ## Section 4: Machine-Checked Necessity Counterexamples (`CE-U1` through `CE-U5`) -/

section NecessityCounterexamples

/-- **Necessity Counterexample `CE-U1` (`ce_u1_a_lsc_failure_compact`)**:
Dropping lower semicontinuity in `a` on compact `Θ = Unit`, `A = [0, 1]` yields
`∀ ε > 0, ∃ a ∈ [0, 1], L(a) ≤ ε` while `A(0) = ∅`. -/
theorem ce_u1_a_lsc_failure_compact :
    let L : UnitInterval → ℝ := fun a => if a.1 = 0 then 1 else a.1
    (∀ eps : ℝ, 0 < eps → ∃ a : UnitInterval, L a ≤ eps) ∧
    (∀ a : UnitInterval, ¬ (L a ≤ 0)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro eps heps
    refine ⟨⟨min eps 1, le_min heps.le zero_le_one, min_le_right eps 1⟩, ?_⟩
    have hpos : 0 < min eps 1 := lt_min heps zero_lt_one
    simp only [if_neg hpos.ne']
    exact min_le_left eps 1
  · intro a hle
    by_cases h0 : a.1 = 0
    · simp only [if_pos h0] at hle
      linarith
    · simp only [if_neg h0] at hle
      have hpos : 0 < a.1 := lt_of_le_of_ne a.2.1 (Ne.symm h0)
      linarith

/-- **Necessity Counterexample `CE-U2` (`ce_u2_action_noncompact_failure`)**:
Dropping compactness / inf-compactness of `A` (`A = [0, ∞)` with smooth strictly convex
`L(a) = 1 / (1 + a)`) yields `∀ ε > 0, ∃ a ≥ 0, L(a) ≤ ε` yet `∀ a ≥ 0, 0 < L(a)` (`A(0) = ∅`). -/
theorem ce_u2_action_noncompact_failure :
    let L : ℝ → ℝ := fun a => 1 / (1 + a)
    (∀ eps : ℝ, 0 < eps → ∃ a : ℝ, 0 ≤ a ∧ L a ≤ eps) ∧
    (∀ a : ℝ, 0 ≤ a → 0 < L a) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro eps heps
    refine ⟨max 0 (1 / eps - 1), le_max_left 0 _, ?_⟩
    have hden_ge : 1 / eps ≤ 1 + max 0 (1 / eps - 1) := by
      have := le_max_right (0 : ℝ) (1 / eps - 1)
      linarith
    have hden_pos : 0 < 1 + max 0 (1 / eps - 1) := lt_of_lt_of_le (by positivity) hden_ge
    rw [div_le_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hden_ge heps.le
    have hlhs : eps * (1 / eps) = 1 := mul_one_div_cancel heps.ne'
    linarith
  · intro a ha
    have hpos : 0 < 1 + a := by linarith
    positivity

/-- **Necessity Counterexample `CE-U3` (`ce_u3_theta_noncompact_failure`)**:
Dropping total boundedness of `Θ` (`Θ = ℝ`, `A = ℝ`, 1-Lipschitz convex coercive `L(θ, a) = |θ - a|`):
for EVERY finite archive size `mArc`, encoder `enc : ℝ → Fin mArc`, decoder `dec : Fin mArc → ℝ`,
and arbitrary loss cap `B : ℝ`, there exists `θ : ℝ` with `B < |θ - dec (enc θ)|`
(so worst-case loss is `+∞`). -/
theorem ce_u3_theta_noncompact_failure (mArc : ℕ) (enc : ℝ → Fin mArc) (dec : Fin mArc → ℝ)
    (B : ℝ) :
    ∃ θ : ℝ, B < |θ - dec (enc θ)| := by
  by_cases hm : mArc = 0
  · subst hm
    exact Fin.elim0 (enc 0)
  · let S : ℝ := max 1 (2 * |B| + 2)
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hS_ge : 2 * |B| + 2 ≤ S := le_max_right 1 _
    let pts : Fin (mArc + 1) → ℝ := fun i => (i.1 : ℝ) * S
    have hnotinj : ¬ Function.Injective (fun i : Fin (mArc + 1) => enc (pts i)) := by
      intro hinj
      have hle := Fintype.card_le_of_injective (fun i : Fin (mArc + 1) => enc (pts i)) hinj
      simp only [Fintype.card_fin] at hle
      omega
    classical
    have hpair : ∃ i j : Fin (mArc + 1), enc (pts i) = enc (pts j) ∧ i ≠ j := by
      by_contra hnone
      apply hnotinj
      intro i j hij
      by_contra hne
      exact hnone ⟨i, j, hij, hne⟩
    rcases hpair with ⟨i, j, heq, hne⟩
    have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    have hsep : S ≤ |pts i - pts j| := by
      rcases lt_or_gt_of_ne hval_ne with hij | hji
      · have hge : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hij
        have hdiff : pts i - pts j ≤ -S := by
          change (i.1 : ℝ) * S - (j.1 : ℝ) * S ≤ -S
          nlinarith
        have := neg_le_abs (pts i - pts j)
        linarith
      · have hge : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hji
        have hdiff : S ≤ pts i - pts j := by
          change S ≤ (i.1 : ℝ) * S - (j.1 : ℝ) * S
          nlinarith
        exact le_trans hdiff (le_abs_self _)
    let a : ℝ := dec (enc (pts i))
    have htri : |pts i - pts j| ≤ |pts i - a| + |pts j - a| := by
      have hi' := abs_le.mp (le_refl |pts i - a|)
      have hj' := abs_le.mp (le_refl |pts j - a|)
      rw [abs_le]
      constructor <;> linarith
    have hsum : 2 * |B| + 2 ≤ |pts i - a| + |pts j - a| := le_trans hS_ge (le_trans hsep htri)
    have hBle : B ≤ |B| := le_abs_self B
    by_cases hi : B < |pts i - a|
    · exact ⟨pts i, hi⟩
    · refine ⟨pts j, ?_⟩
      change B < |pts j - dec (enc (pts j))|
      rw [← heq]
      linarith

/-- **Necessity Counterexample `CE-U4` on Compact `[0, 1]` (`ce_u4_compact_unit_interval_usc_failure`)**:
Even when BOTH `Θ = [0, 1]` and `A = [0, 1]` are compact and `L(θ, a) = 1_{θ ≠ a}` is jointly
lower semicontinuous (with pointwise `D = 0` feasibility `L(θ, θ) = 0`), dropping upper
semicontinuity in `θ` forces every finite archive `enc : [0, 1] → Fin mArc` and decoder
`dec : Fin mArc → [0, 1]` to suffer worst-case loss `1`. -/
theorem ce_u4_compact_unit_interval_usc_failure (mArc : ℕ)
    (enc : UnitInterval → Fin mArc) (dec : Fin mArc → UnitInterval) :
    (∀ θ : UnitInterval, (if θ.1 = θ.1 then (0 : ℝ) else 1) = 0) ∧
    (∃ θ : UnitInterval, (if θ.1 = (dec (enc θ)).1 then (0 : ℝ) else 1) = 1) := by
  refine ⟨fun _ => by simp only [ite_true], ?_⟩
  by_cases hm : mArc = 0
  · subst hm
    exact Fin.elim0 (enc ⟨0, le_refl 0, zero_le_one⟩)
  · have hden_pos : (0 : ℝ) < (mArc : ℝ) + 1 := by positivity
    let pts : Fin (mArc + 1) → UnitInterval := fun i =>
      ⟨(i.1 : ℝ) / ((mArc : ℝ) + 1), by
        constructor
        · positivity
        · rw [div_le_one hden_pos]
          have hi : (i.1 : ℝ) ≤ (mArc : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp i.2)
          linarith⟩
    have hnotinj : ¬ Function.Injective (fun i : Fin (mArc + 1) => enc (pts i)) := by
      intro hinj
      have hle := Fintype.card_le_of_injective (fun i : Fin (mArc + 1) => enc (pts i)) hinj
      simp only [Fintype.card_fin] at hle
      omega
    classical
    have hpair : ∃ i j : Fin (mArc + 1), enc (pts i) = enc (pts j) ∧ i ≠ j := by
      by_contra hnone
      apply hnotinj
      intro i j hij
      by_contra hne
      exact hnone ⟨i, j, hij, hne⟩
    rcases hpair with ⟨i, j, heq, hne⟩
    have hpts_ne : (pts i).1 ≠ (pts j).1 := by
      intro hEq
      change (i.1 : ℝ) / ((mArc : ℝ) + 1) = (j.1 : ℝ) / ((mArc : ℝ) + 1) at hEq
      have hmul := congrArg (fun t : ℝ => t * ((mArc : ℝ) + 1)) hEq
      dsimp only at hmul
      rw [div_mul_cancel₀ _ hden_pos.ne', div_mul_cancel₀ _ hden_pos.ne'] at hmul
      have hnat : i.1 = j.1 := Nat.cast_injective hmul
      exact hne (Fin.ext hnat)
    by_cases hi : (pts i).1 = (dec (enc (pts i))).1
    · refine ⟨pts j, ?_⟩
      have hj : (pts j).1 ≠ (dec (enc (pts j))).1 := by
        rw [← heq, ← hi]
        exact hpts_ne.symm
      rw [if_neg hj]
    · refine ⟨pts i, ?_⟩
      rw [if_neg hi]

/-- Continuous noncompact ramp-query space `Q = {(c, η) ∈ ℝ × ℝ | 0 < η}` for `CE-U5`. -/
abbrev RampQuery : Type := { p : ℝ × ℝ // 0 < p.2 }

/-- Clamped affine ramp feature `g_{(c, η)}(θ) = max(0, min(1, (θ - c) / η)) ∈ [0, 1]`. -/
noncomputable def rampFeature (q : RampQuery) (θ : UnitInterval) : ℝ :=
  max 0 (min 1 ((θ.1 - q.1.1) / q.1.2))

/-- Elementary Lipschitz bound for clamped ramp features: `|g_q(θ₁) - g_q(θ₂)| ≤ |θ₁ - θ₂| / η`. -/
private lemma rampFeature_lipschitz (q : RampQuery) (θ₁ θ₂ : UnitInterval) :
    |rampFeature q θ₁ - rampFeature q θ₂| ≤ |θ₁.1 - θ₂.1| / q.1.2 := by
  have heta : 0 < q.1.2 := q.2
  have h1 : ∀ x y : ℝ, |max (0 : ℝ) x - max 0 y| ≤ |x - y| := by
    intro x y
    have hxy := abs_le.mp (le_refl |x - y|)
    rw [abs_le]
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]; exact hxy
    · rw [max_eq_right hx, max_eq_left hy]; constructor <;> linarith
    · rw [max_eq_left hx, max_eq_right hy]; constructor <;> linarith
    · rw [max_eq_left hx, max_eq_left hy]; constructor <;> linarith
  have h2 : ∀ x y : ℝ, |min (1 : ℝ) x - min 1 y| ≤ |x - y| := by
    intro x y
    have hxy := abs_le.mp (le_refl |x - y|)
    rw [abs_le]
    rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy
    · rw [min_eq_left hx, min_eq_left hy]; constructor <;> linarith
    · rw [min_eq_left hx, min_eq_right hy]; constructor <;> linarith
    · rw [min_eq_right hx, min_eq_left hy]; constructor <;> linarith
    · rw [min_eq_right hx, min_eq_right hy]; exact hxy
  have h3 : |((θ₁.1 - q.1.1) / q.1.2) - ((θ₂.1 - q.1.1) / q.1.2)| = |θ₁.1 - θ₂.1| / q.1.2 := by
    have hsub : (θ₁.1 - q.1.1) / q.1.2 - (θ₂.1 - q.1.1) / q.1.2 = (θ₁.1 - θ₂.1) / q.1.2 := by
      ring
    rw [hsub, abs_div, abs_of_pos heta]
  calc
    |rampFeature q θ₁ - rampFeature q θ₂|
        ≤ |min 1 ((θ₁.1 - q.1.1) / q.1.2) - min 1 ((θ₂.1 - q.1.1) / q.1.2)| := h1 _ _
    _ ≤ |(θ₁.1 - q.1.1) / q.1.2 - (θ₂.1 - q.1.1) / q.1.2| := h2 _ _
    _ = |θ₁.1 - θ₂.1| / q.1.2 := h3

/-- **Necessity Counterexample `CE-U5` (`ce_u5_compact_theta_noncompact_query_split`)**:
On **compact** `Θ = [0, 1]` and **compact** `A = [0, 1]` with **noncompact** continuous ramp
queries `Q = {(c, η) | 0 < η}` and jointly continuous loss `L(θ, q, a) = |g_q(θ) - a|`:
1. (`sup_q inf_E = 0`) For EVERY fixed query `q` and EVERY `ε > 0`, there exists a finite archive
   achieving uniform loss `≤ ε` across all `θ ∈ [0, 1]`.
2. (`inf_E sup_q ≥ 1/2`) For EVERY finite archive size `mArc`, encoder `enc : [0, 1] → Fin mArc`,
   and decoder `dec : Fin mArc → Q → [0, 1]`, there exist `q ∈ Q` and `θ ∈ [0, 1]` with
   `1 / 2 ≤ |g_q(θ) - (dec (enc θ) q).1|`. -/
theorem ce_u5_compact_theta_noncompact_query_split :
    (∀ (q : RampQuery) (eps : ℝ), 0 < eps →
      ∃ (mArc : ℕ) (enc : UnitInterval → Fin mArc) (dec : Fin mArc → UnitInterval),
        ∀ θ : UnitInterval, |rampFeature q θ - (dec (enc θ)).1| ≤ eps) ∧
    (∀ (mArc : ℕ) (enc : UnitInterval → Fin mArc) (dec : Fin mArc → RampQuery → UnitInterval),
      ∃ (q : RampQuery) (θ : UnitInterval), 1 / 2 ≤ |rampFeature q θ - (dec (enc θ) q).1|) := by
  refine ⟨?_, ?_⟩
  · intro q eps heps
    have hr_pos : 0 < eps * q.1.2 := mul_pos heps q.2
    rcases unitInterval_exists_finite_cover (eps * q.1.2) hr_pos with ⟨mArc, hcov⟩
    rcases (metric_archive_iff_ext_ball_cover unitIntervalMetric (eps * q.1.2) mArc).mpr hcov with
      ⟨enc, centers, hball⟩
    let dec : Fin mArc → UnitInterval := fun m =>
      ⟨rampFeature q (centers m), by
        constructor
        · exact le_max_left 0 _
        · exact max_le zero_le_one (min_le_left 1 _)⟩
    refine ⟨mArc, enc, dec, fun θ => ?_⟩
    have hlip := rampFeature_lipschitz q θ (centers (enc θ))
    have hdist : |θ.1 - (centers (enc θ)).1| ≤ eps * q.1.2 := hball θ
    have hdiv : |θ.1 - (centers (enc θ)).1| / q.1.2 ≤ eps :=
      (div_le_iff₀ q.2).mpr hdist
    exact le_trans hlip hdiv
  · intro mArc enc dec
    by_cases hm : mArc = 0
    · subst hm
      exact Fin.elim0 (enc ⟨0, le_refl 0, zero_le_one⟩)
    · have hden_pos : (0 : ℝ) < (mArc : ℝ) + 1 := by positivity
      let pts : Fin (mArc + 1) → UnitInterval := fun i =>
        ⟨(i.1 : ℝ) / ((mArc : ℝ) + 1), by
          constructor
          · positivity
          · rw [div_le_one hden_pos]
            have hi : (i.1 : ℝ) ≤ (mArc : ℝ) := by exact_mod_cast (Nat.lt_succ_iff.mp i.2)
            linarith⟩
      have hnotinj : ¬ Function.Injective (fun i : Fin (mArc + 1) => enc (pts i)) := by
        intro hinj
        have hle := Fintype.card_le_of_injective (fun i : Fin (mArc + 1) => enc (pts i)) hinj
        simp only [Fintype.card_fin] at hle
        omega
      classical
      have hpair : ∃ i j : Fin (mArc + 1), enc (pts i) = enc (pts j) ∧ i ≠ j := by
        by_contra hnone
        apply hnotinj
        intro i j hij
        by_contra hne
        exact hnone ⟨i, j, hij, hne⟩
      rcases hpair with ⟨i, j, heq, hne⟩
      have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      -- Order the colliding pair as θ_lo < θ_hi
      have hordered : ∃ θ₁ θ₂ : UnitInterval, enc θ₁ = enc θ₂ ∧ θ₁.1 < θ₂.1 := by
        rcases lt_or_gt_of_ne hval_ne with hij | hji
        · refine ⟨pts i, pts j, heq, ?_⟩
          change (i.1 : ℝ) / ((mArc : ℝ) + 1) < (j.1 : ℝ) / ((mArc : ℝ) + 1)
          exact div_lt_div_of_pos_right (by exact_mod_cast hij) hden_pos
        · refine ⟨pts j, pts i, heq.symm, ?_⟩
          change (j.1 : ℝ) / ((mArc : ℝ) + 1) < (i.1 : ℝ) / ((mArc : ℝ) + 1)
          exact div_lt_div_of_pos_right (by exact_mod_cast hji) hden_pos
      rcases hordered with ⟨θ₁, θ₂, hsame, hlt⟩
      let qStar : RampQuery := ⟨(θ₁.1, θ₂.1 - θ₁.1), sub_pos.mpr hlt⟩
      have hg1 : rampFeature qStar θ₁ = 0 := by
        change max 0 (min 1 ((θ₁.1 - θ₁.1) / (θ₂.1 - θ₁.1))) = 0
        rw [sub_self, zero_div]
        norm_num
      have hg2 : rampFeature qStar θ₂ = 1 := by
        change max 0 (min 1 ((θ₂.1 - θ₁.1) / (θ₂.1 - θ₁.1))) = 1
        rw [div_self (sub_pos.mpr hlt).ne']
        norm_num
      let a : ℝ := (dec (enc θ₁) qStar).1
      have ha0 : 0 ≤ a := (dec (enc θ₁) qStar).2.1
      have ha1 : a ≤ 1 := (dec (enc θ₁) qStar).2.2
      by_cases ha : (1 / 2 : ℝ) ≤ a
      · refine ⟨qStar, θ₁, ?_⟩
        rw [hg1]
        have habs : |0 - a| = a := by
          rw [zero_sub, abs_neg, abs_of_nonneg ha0]
        change 1 / 2 ≤ |0 - a|
        rw [habs]
        exact ha
      · refine ⟨qStar, θ₂, ?_⟩
        rw [hg2]
        change 1 / 2 ≤ |1 - (dec (enc θ₂) qStar).1|
        rw [← hsame]
        have habs : |1 - a| = 1 - a := abs_of_nonneg (by linarith)
        rw [habs]
        linarith

end NecessityCounterexamples

end EMFFUnified.TheoremUCont
