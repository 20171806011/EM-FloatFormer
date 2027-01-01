/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch04_ArithmeticHierarchyAndS
public import UMT2.Ch05_BinaryLiftAndTwoPrices
public import UMT2.Ch06_MetricAndBandwidth
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Field
public import UMT2.Ch07_P1_PositiveAndMetric
public import UMT2.Ch07_P2_GibbsConverse

/-!
# UMT-2 Chapter 7: Fixed-Cutpoint vs. Input-Cutpoint Separation Below `L` (§21.5)

Formalizes the flagship §21.5 separation theorem on two-price metric class `M_{L,H}^{metr}`
(`0 < D < L < H < 2 * L`, `H ≤ 1`):
1. Unconditional positive side (no `S`):
   - `one_price_lower_bound_below_L`, `uniform_cloning_slope_divergence`
   - `dedup_questions_preserves_R_J`, `M_star`, `fixed_cutpoint_decidable_below_L`
   - `d_zero_input_cutpoint_decidable`
2. Asymmetric two-scale metric embedding (`(21.6)`) and `(21.5)–(21.9)` algebra:
   - `buildTwoScaleMetric`, `two_scale_metric_is_InMetricClassLH`
   - `step2_exact_quadratic_identity_21_5`, `step3_parameter_consistency`
   - `step4_yes_achievability_21_7`, `step5_phi_positivity_and_ceiling_slack`
   - Conditional on `(hS : BCVIIPromise C)` (via pre-metric `Step2ConvexSource`):
     `step6_yes_no_gap_and_input_completeness_cond`, `input_cut_lt_Sigma01_complete_below_L`,
     `input_cut_ge_Pi01_complete_below_L`, `input_cut_const_error_0prime_hard_below_L`.
3. Explicit excluded boundaries & regression witnesses:
   - `boundary_H_eq_2L_forces_neg_cM`, `nonmetric_zero_offdiag_fixed_cut_hard_note`,
     `witness_check_cutpoint_separation`.
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Section 5: Input-Cutpoint `Σ⁰₁` / `Π⁰₁` Completeness and `0'`-Hardness below `L` -/

section InputCutpointCompleteness

/-- Input-cutpoint `<` language on encoded metric tables in `M_{L,H}^{metr}`. -/
def MetricRatLt (L H D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ (T : MetricLossTable) (r : ℚ),
    InMetricClassLH L H T ∧
    x = Nat.pair (encodeMetricTable T) (encodeRat r) ∧
    R_J T.toLossTable D hD0 < (r : ℝ)

/-- Input-cutpoint `≥` language on encoded metric tables in `M_{L,H}^{metr}`. -/
def MetricRatGe (L H D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ (T : MetricLossTable) (r : ℚ),
    InMetricClassLH L H T ∧
    x = Nat.pair (encodeMetricTable T) (encodeRat r) ∧
    (r : ℝ) ≤ R_J T.toLossTable D hD0

/-- Decidable check verifying decoded `LossTableData` represents `InMetricClassLH L H`. -/
def checkMetricDataLH (L H : ℚ) (d : LossTableData) : Bool :=
  let Lrep := ratToRatRep L
  let Hrep := ratToRatRep H
  decide (0 < L ∧ L < H ∧ H ≤ 2 * L) &&
  decide (d.1 = d.2.2.1) &&
  allRange d.2.1 (fun q =>
    allRange d.1 (fun x => ratRepEq (tableDataCost d x q x) (false, 0, 1))) &&
  allRange d.2.1 (fun q =>
    allRange d.1 (fun x =>
      allRange d.1 (fun y =>
        ratRepEq (tableDataCost d x q y) (tableDataCost d y q x)))) &&
  allRange d.2.1 (fun q =>
    allRange d.1 (fun x =>
      allRange d.1 (fun y =>
        allRange d.1 (fun z =>
          ratRepLe (tableDataCost d x q z)
            (ratRepAdd (tableDataCost d x q y) (tableDataCost d y q z)))))) &&
  allRange d.2.1 (fun q =>
    allRange d.1 (fun x =>
      allRange d.1 (fun y =>
        decide (x = y) ||
        (ratRepEq (tableDataCost d x q y) Lrep ||
          ratRepEq (tableDataCost d x q y) Hrep))))

private lemma ch07_primrec_tableDataCost {α : Type*} [Primcodable α]
    {fd : α → LossTableData} {fx fq fa : α → ℕ}
    (hd : Primrec fd) (hx : Primrec fx) (hq : Primrec fq) (ha : Primrec fa) :
    Primrec (fun a => tableDataCost (fd a) (fx a) (fq a) (fa a)) :=
  primrec_tableDataCost.comp (Primrec.pair hd (Primrec.pair hx (Primrec.pair hq ha)))

private lemma ch07_primrec_ratRepEq {α : Type*} [Primcodable α] {fa fb : α → RatRep}
    (ha : Primrec fa) (hb : Primrec fb) :
    Primrec (fun a => ratRepEq (fa a) (fb a)) :=
  Primrec₂.comp primrec_ratRepEq ha hb

private lemma ch07_primrec_ratRepAdd {α : Type*} [Primcodable α] {fa fb : α → RatRep}
    (ha : Primrec fa) (hb : Primrec fb) :
    Primrec (fun a => ratRepAdd (fa a) (fb a)) :=
  Primrec₂.comp primrec_ratRepAdd ha hb

private lemma ch07_primrec_ratRepSub {α : Type*} [Primcodable α] {fa fb : α → RatRep}
    (ha : Primrec fa) (hb : Primrec fb) :
    Primrec (fun a => ratRepSub (fa a) (fb a)) :=
  Primrec₂.comp primrec_ratRepSub ha hb

private lemma ch07_primrec_ratRepMul {α : Type*} [Primcodable α] {fa fb : α → RatRep}
    (ha : Primrec fa) (hb : Primrec fb) :
    Primrec (fun a => ratRepMul (fa a) (fb a)) :=
  Primrec₂.comp primrec_ratRepMul ha hb

private lemma ch07_primrec_ratRepDiv {α : Type*} [Primcodable α] {fa fb : α → RatRep}
    (ha : Primrec fa) (hb : Primrec fb) :
    Primrec (fun a => ratRepDiv (fa a) (fb a)) :=
  Primrec₂.comp primrec_ratRepDiv ha hb

private lemma ch07_primrec_ratRepLe {α : Type*} [Primcodable α] {fa fb : α → RatRep}
    (ha : Primrec fa) (hb : Primrec fb) :
    Primrec (fun a => ratRepLe (fa a) (fb a)) :=
  Primrec₂.comp primrec_ratRepLe ha hb

private lemma primrec_checkMetricDiag :
    Primrec (fun d : LossTableData =>
      allRange d.2.1 (fun q =>
        allRange d.1 (fun x => ratRepEq (tableDataCost d x q x) (false, 0, 1)))) := by
  have hdQ : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
  have hp1 : Primrec₂ (fun (d : LossTableData) (q : ℕ) =>
      allRange d.1 (fun x => ratRepEq (tableDataCost d x q x) (false, 0, 1))) := by
    refine Primrec₂.mk ?_
    have hdX : Primrec (fun u : LossTableData × ℕ => u.1.1) := Primrec.fst.comp Primrec.fst
    have hp2 : Primrec₂ (fun (u : LossTableData × ℕ) (x : ℕ) =>
        ratRepEq (tableDataCost u.1 x u.2 x) (false, 0, 1)) := by
      refine Primrec₂.mk ?_
      have sd : Primrec (fun w : (LossTableData × ℕ) × ℕ => w.1.1) :=
        Primrec.fst.comp Primrec.fst
      have sq : Primrec (fun w : (LossTableData × ℕ) × ℕ => w.1.2) :=
        Primrec.snd.comp Primrec.fst
      exact ch07_primrec_ratRepEq
        (ch07_primrec_tableDataCost sd Primrec.snd sq Primrec.snd)
        (Primrec.const (false, 0, 1))
    exact primrec_allRange hdX hp2
  exact primrec_allRange hdQ hp1

private lemma primrec_checkMetricSymm :
    Primrec (fun d : LossTableData =>
      allRange d.2.1 (fun q => allRange d.1 (fun x => allRange d.1 (fun y =>
        ratRepEq (tableDataCost d x q y) (tableDataCost d y q x))))) := by
  have hdQ : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
  have hp1 : Primrec₂ (fun (d : LossTableData) (q : ℕ) =>
      allRange d.1 (fun x => allRange d.1 (fun y =>
        ratRepEq (tableDataCost d x q y) (tableDataCost d y q x)))) := by
    refine Primrec₂.mk ?_
    have hdX1 : Primrec (fun u : LossTableData × ℕ => u.1.1) := Primrec.fst.comp Primrec.fst
    have hp2 : Primrec₂ (fun (u : LossTableData × ℕ) (x : ℕ) =>
        allRange u.1.1 (fun y =>
          ratRepEq (tableDataCost u.1 x u.2 y) (tableDataCost u.1 y u.2 x))) := by
      refine Primrec₂.mk ?_
      have hdX2 : Primrec (fun v : (LossTableData × ℕ) × ℕ => v.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
      have hp3 : Primrec₂ (fun (v : (LossTableData × ℕ) × ℕ) (y : ℕ) =>
          ratRepEq (tableDataCost v.1.1 v.2 v.1.2 y) (tableDataCost v.1.1 y v.1.2 v.2)) := by
        refine Primrec₂.mk ?_
        let W := ((LossTableData × ℕ) × ℕ) × ℕ
        have sd : Primrec (fun w : W => w.1.1.1) :=
          Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
        have sq : Primrec (fun w : W => w.1.1.2) :=
          Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
        have sx : Primrec (fun w : W => w.1.2) := Primrec.snd.comp Primrec.fst
        exact ch07_primrec_ratRepEq
          (ch07_primrec_tableDataCost sd sx sq Primrec.snd)
          (ch07_primrec_tableDataCost sd Primrec.snd sq sx)
      exact primrec_allRange hdX2 hp3
    exact primrec_allRange hdX1 hp2
  exact primrec_allRange hdQ hp1

private lemma primrec_checkMetricTri :
    Primrec (fun d : LossTableData =>
      allRange d.2.1 (fun q => allRange d.1 (fun x => allRange d.1 (fun y =>
        allRange d.1 (fun z => ratRepLe (tableDataCost d x q z)
          (ratRepAdd (tableDataCost d x q y) (tableDataCost d y q z))))))) := by
  have hdQ : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
  have hp1 : Primrec₂ (fun (d : LossTableData) (q : ℕ) =>
      allRange d.1 (fun x => allRange d.1 (fun y =>
        allRange d.1 (fun z => ratRepLe (tableDataCost d x q z)
          (ratRepAdd (tableDataCost d x q y) (tableDataCost d y q z)))))) := by
    refine Primrec₂.mk ?_
    have hdX1 : Primrec (fun u : LossTableData × ℕ => u.1.1) := Primrec.fst.comp Primrec.fst
    have hp2 : Primrec₂ (fun (u : LossTableData × ℕ) (x : ℕ) =>
        allRange u.1.1 (fun y => allRange u.1.1 (fun z =>
          ratRepLe (tableDataCost u.1 x u.2 z)
            (ratRepAdd (tableDataCost u.1 x u.2 y) (tableDataCost u.1 y u.2 z))))) := by
      refine Primrec₂.mk ?_
      have hdX2 : Primrec (fun v : (LossTableData × ℕ) × ℕ => v.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
      have hp3 : Primrec₂ (fun (v : (LossTableData × ℕ) × ℕ) (y : ℕ) =>
          allRange v.1.1.1 (fun z => ratRepLe (tableDataCost v.1.1 v.2 v.1.2 z)
            (ratRepAdd (tableDataCost v.1.1 v.2 v.1.2 y)
              (tableDataCost v.1.1 y v.1.2 z)))) := by
        refine Primrec₂.mk ?_
        have hdX3 : Primrec (fun w : ((LossTableData × ℕ) × ℕ) × ℕ => w.1.1.1.1) :=
          Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        have hp4 : Primrec₂ (fun (w : ((LossTableData × ℕ) × ℕ) × ℕ) (z : ℕ) =>
            ratRepLe (tableDataCost w.1.1.1 w.1.2 w.1.1.2 z)
              (ratRepAdd (tableDataCost w.1.1.1 w.1.2 w.1.1.2 w.2)
                (tableDataCost w.1.1.1 w.2 w.1.1.2 z))) := by
          refine Primrec₂.mk ?_
          let T := (((LossTableData × ℕ) × ℕ) × ℕ) × ℕ
          have sd : Primrec (fun t : T => t.1.1.1.1) :=
            Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          have sq : Primrec (fun t : T => t.1.1.1.2) :=
            Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          have sx : Primrec (fun t : T => t.1.1.2) :=
            Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
          have sy : Primrec (fun t : T => t.1.2) := Primrec.snd.comp Primrec.fst
          exact ch07_primrec_ratRepLe
            (ch07_primrec_tableDataCost sd sx sq Primrec.snd)
            (ch07_primrec_ratRepAdd
              (ch07_primrec_tableDataCost sd sx sq sy)
              (ch07_primrec_tableDataCost sd sy sq Primrec.snd))
        exact primrec_allRange hdX3 hp4
      exact primrec_allRange hdX2 hp3
    exact primrec_allRange hdX1 hp2
  exact primrec_allRange hdQ hp1

private lemma primrec_checkMetricTwoPrice (Lrep Hrep : RatRep) :
    Primrec (fun d : LossTableData =>
      allRange d.2.1 (fun q => allRange d.1 (fun x => allRange d.1 (fun y =>
        decide (x = y) ||
        (ratRepEq (tableDataCost d x q y) Lrep ||
          ratRepEq (tableDataCost d x q y) Hrep))))) := by
  have hdQ : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
  have hp1 : Primrec₂ (fun (d : LossTableData) (q : ℕ) =>
      allRange d.1 (fun x => allRange d.1 (fun y =>
        decide (x = y) ||
        (ratRepEq (tableDataCost d x q y) Lrep ||
          ratRepEq (tableDataCost d x q y) Hrep)))) := by
    refine Primrec₂.mk ?_
    have hdX1 : Primrec (fun u : LossTableData × ℕ => u.1.1) := Primrec.fst.comp Primrec.fst
    have hp2 : Primrec₂ (fun (u : LossTableData × ℕ) (x : ℕ) =>
        allRange u.1.1 (fun y =>
          decide (x = y) ||
          (ratRepEq (tableDataCost u.1 x u.2 y) Lrep ||
            ratRepEq (tableDataCost u.1 x u.2 y) Hrep))) := by
      refine Primrec₂.mk ?_
      have hdX2 : Primrec (fun v : (LossTableData × ℕ) × ℕ => v.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
      have hp3 : Primrec₂ (fun (v : (LossTableData × ℕ) × ℕ) (y : ℕ) =>
          decide (v.2 = y) ||
          (ratRepEq (tableDataCost v.1.1 v.2 v.1.2 y) Lrep ||
            ratRepEq (tableDataCost v.1.1 v.2 v.1.2 y) Hrep)) := by
        refine Primrec₂.mk ?_
        let W := ((LossTableData × ℕ) × ℕ) × ℕ
        have sd : Primrec (fun w : W => w.1.1.1) :=
          Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
        have sq : Primrec (fun w : W => w.1.1.2) :=
          Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
        have sx : Primrec (fun w : W => w.1.2) := Primrec.snd.comp Primrec.fst
        have c_xy := ch07_primrec_tableDataCost sd sx sq Primrec.snd
        exact Primrec.or.comp
          ((PrimrecRel.decide Primrec.eq).comp sx Primrec.snd)
          (Primrec.or.comp (ch07_primrec_ratRepEq c_xy (Primrec.const Lrep))
            (ch07_primrec_ratRepEq c_xy (Primrec.const Hrep)))
      exact primrec_allRange hdX2 hp3
    exact primrec_allRange hdX1 hp2
  exact primrec_allRange hdQ hp1

lemma primrec_checkMetricDataLH (L H : ℚ) : Primrec (checkMetricDataLH L H) := by
  have hdX : Primrec (fun d : LossTableData => d.1) := Primrec.fst
  have hdA : Primrec (fun d : LossTableData => d.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h1 : Primrec (fun _ : LossTableData => decide (0 < L ∧ L < H ∧ H ≤ 2 * L)) :=
    Primrec.const _
  have h2 : Primrec (fun d : LossTableData => decide (d.1 = d.2.2.1)) :=
    (PrimrecRel.decide Primrec.eq).comp hdX hdA
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp h1 h2) primrec_checkMetricDiag)
    primrec_checkMetricSymm) primrec_checkMetricTri)
    (primrec_checkMetricTwoPrice (ratToRatRep L) (ratToRatRep H))).of_eq (fun d => by
      dsimp only [checkMetricDataLH]; rfl)

lemma checkMetricDataLH_encodeMetricTable (L H : ℚ) (T : MetricLossTable)
    (hT : InMetricClassLH L H T) {d : LossTableData}
    (hdec : decodeLossTableData (encodeMetricTable T) = some d) :
    checkMetricDataLH L H d = true := by
  obtain ⟨T', hT', hdX, hdQ, hdA, hcost⟩ := decodeLossTableData_some_imp _ d hdec
  have hTeq : T' = T.toLossTable := encodeLossTable_injective hT'.symm
  subst hTeq
  rcases hT with ⟨hL0, hLH, hH2L, h2p⟩
  unfold checkMetricDataLH
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, allRange_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hL0, hLH, hH2L⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hdX, hdA]; exact T.eq_dim.symm
  · intro q hq x hx
    rw [ratRepEq_iff]; rw [hdQ] at hq; rw [hdX] at hx
    rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨x, Nat.lt_of_lt_of_eq hx T.eq_dim⟩, T.diag_zero]
    have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
    exact h0.symm
  · intro q hq x hx y hy
    rw [ratRepEq_iff]; rw [hdQ] at hq; rw [hdX] at hx hy
    rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨y, Nat.lt_of_lt_of_eq hy T.eq_dim⟩,
      hcost ⟨y, hy⟩ ⟨q, hq⟩ ⟨x, Nat.lt_of_lt_of_eq hx T.eq_dim⟩]
    exact T.symm ⟨x, hx⟩ ⟨y, hy⟩ ⟨q, hq⟩
  · intro q hq x hx y hy z hz
    rw [ratRepLe_iff, ratRepToRat_add]; rw [hdQ] at hq; rw [hdX] at hx hy hz
    rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨z, Nat.lt_of_lt_of_eq hz T.eq_dim⟩,
      hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨y, Nat.lt_of_lt_of_eq hy T.eq_dim⟩,
      hcost ⟨y, hy⟩ ⟨q, hq⟩ ⟨z, Nat.lt_of_lt_of_eq hz T.eq_dim⟩]
    exact T.tri ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨q, hq⟩
  · intro q hq x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      rw [ratRepEq_iff, ratRepEq_iff, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
      rw [hdQ] at hq; rw [hdX] at hx hy
      rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨y, Nat.lt_of_lt_of_eq hy T.eq_dim⟩]
      exact h2p ⟨x, hx⟩ ⟨y, hy⟩ ⟨q, hq⟩ hxy

lemma exists_metric_of_checkMetricDataLH (L H : ℚ) (c : ℕ) (d : LossTableData)
    (hdec : decodeLossTableData c = some d) (hchk : checkMetricDataLH L H d = true) :
    ∃ T : MetricLossTable, InMetricClassLH L H T ∧ encodeMetricTable T = c := by
  obtain ⟨T0, hc, hdX, hdQ, hdA, hcost⟩ := decodeLossTableData_some_imp c d hdec
  unfold checkMetricDataLH at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, allRange_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hL0, hLH, hH2L⟩, hXA⟩, hdiag⟩, hsymm⟩, htri⟩, h2p⟩
  have heq_dim : T0.A = T0.X := hdA.symm.trans (hXA.symm.trans hdX)
  let T : MetricLossTable :=
    { toLossTable := T0
      eq_dim := heq_dim
      diag_zero := fun x q => by
        have h1 := (ratRepEq_iff _ _).mp
          (hdiag q.1 (Nat.lt_of_lt_of_eq q.2 hdQ.symm) x.1 (Nat.lt_of_lt_of_eq x.2 hdX.symm))
        rw [← hcost x q ⟨x.1, Nat.lt_of_lt_of_eq x.2 heq_dim.symm⟩]
        have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
        exact h1.trans h0
      symm := fun x y q => by
        have h1 := (ratRepEq_iff _ _).mp
          (hsymm q.1 (Nat.lt_of_lt_of_eq q.2 hdQ.symm) x.1 (Nat.lt_of_lt_of_eq x.2 hdX.symm)
            y.1 (Nat.lt_of_lt_of_eq y.2 hdX.symm))
        rw [← hcost x q ⟨y.1, Nat.lt_of_lt_of_eq y.2 heq_dim.symm⟩,
          ← hcost y q ⟨x.1, Nat.lt_of_lt_of_eq x.2 heq_dim.symm⟩]
        exact h1
      tri := fun x y z q => by
        have h1 := (ratRepLe_iff _ _).mp
          (htri q.1 (Nat.lt_of_lt_of_eq q.2 hdQ.symm) x.1 (Nat.lt_of_lt_of_eq x.2 hdX.symm)
            y.1 (Nat.lt_of_lt_of_eq y.2 hdX.symm) z.1 (Nat.lt_of_lt_of_eq z.2 hdX.symm))
        rw [ratRepToRat_add] at h1
        rw [← hcost x q ⟨z.1, Nat.lt_of_lt_of_eq z.2 heq_dim.symm⟩,
          ← hcost x q ⟨y.1, Nat.lt_of_lt_of_eq y.2 heq_dim.symm⟩,
          ← hcost y q ⟨z.1, Nat.lt_of_lt_of_eq z.2 heq_dim.symm⟩]
        exact h1 }
  refine ⟨T, ⟨hL0, hLH, hH2L, fun x y q hne => ?_⟩, hc.symm⟩
  rcases h2p q.1 (Nat.lt_of_lt_of_eq q.2 hdQ.symm) x.1 (Nat.lt_of_lt_of_eq x.2 hdX.symm)
      y.1 (Nat.lt_of_lt_of_eq y.2 hdX.symm) with hxy | hLH'
  · exact absurd hxy hne
  · rw [← hcost x q ⟨y.1, Nat.lt_of_lt_of_eq y.2 heq_dim.symm⟩]
    rcases hLH' with hL' | hH'
    · rw [ratRepEq_iff, ratRepToRat_ratToRatRep] at hL'; exact Or.inl hL'
    · rw [ratRepEq_iff, ratRepToRat_ratToRatRep] at hH'; exact Or.inr hH'

/-- Unconditional `Σ⁰₁` membership of `MetricRatLt L H D`. -/
theorem metric_rat_lt_in_Sigma01 (L H D : ℚ)
    (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH1 : H ≤ 1) :
    Sigma01 mathlibComputableModel (MetricRatLt L H D hD0.le) := by
  have hD1 : D ≤ 1 := le_trans hDL.le (le_trans hLH.le hH1)
  let R_m : ℕ → ℕ → Bool := fun x w =>
    let p := Nat.unpair x
    match decodeLossTableData p.1, decodeRatRep p.2 with
    | some d, some r => checkMetricDataLH L H d && checkRatJCover d (ratToRatRep D) r w
    | _, _ => false
  have hR_prim : Primrec₂ R_m := by
    have h1 := primrec_decodeLossTableData.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    have h2 := primrec_decodeRatRep.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
    have hinner : Primrec₂ (fun (p : (ℕ × ℕ) × LossTableData) (r : RatRep) =>
        checkMetricDataLH L H p.2 && checkRatJCover p.2 (ratToRatRep D) r p.1.2) := by
      refine Primrec₂.mk ?_
      exact Primrec.and.comp
        ((primrec_checkMetricDataLH L H).comp (Primrec.snd.comp Primrec.fst))
        (primrec_checkRatJCover.comp (Primrec.pair
          (Primrec.pair (Primrec.snd.comp Primrec.fst)
            (Primrec.pair (Primrec.const (ratToRatRep D)) Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    have houter : Primrec₂ (fun (pw : ℕ × ℕ) (d : LossTableData) =>
        Option.casesOn (decodeRatRep (Nat.unpair pw.1).2) false (fun r =>
          checkMetricDataLH L H d && checkRatJCover d (ratToRatRep D) r pw.2)) := by
      refine Primrec₂.mk ?_
      exact Primrec.option_casesOn (σ := Bool) (h2.comp Primrec.fst)
        (Primrec.const false) hinner
    have hR_core : Primrec (fun pw : ℕ × ℕ =>
        Option.casesOn (decodeLossTableData (Nat.unpair pw.1).1) false (fun d =>
          Option.casesOn (decodeRatRep (Nat.unpair pw.1).2) false (fun r =>
            checkMetricDataLH L H d && checkRatJCover d (ratToRatRep D) r pw.2))) :=
      Primrec.option_casesOn (σ := Bool) h1 (Primrec.const false) houter
    refine Primrec₂.mk (hR_core.of_eq (fun pw => by
      dsimp [R_m]
      cases decodeLossTableData (Nat.unpair pw.1).1 <;>
        cases decodeRatRep (Nat.unpair pw.1).2 <;> rfl))
  refine ⟨R_m, primrec_to_compPred2 hR_prim, fun x => ?_⟩
  constructor
  · rintro ⟨T, r, hT, rfl, hlt⟩
    obtain ⟨_, hdec, _⟩ := decodeLossTableData_encodeLossTable T.toLossTable
    have hchk := checkMetricDataLH_encodeMetricTable L H T hT hdec
    obtain ⟨w, hw⟩ := (R_J_lt_iff_exists_ratJCover T.toLossTable D hD0 hD1 r _ hdec).mp hlt
    refine ⟨w, ?_⟩
    dsimp [R_m]; rw [Nat.unpair_pair, hdec, decodeRatRep_encodeRat]; simp [hchk, hw]
  · rintro ⟨w, hw⟩
    dsimp [R_m] at hw
    cases hd : decodeLossTableData (Nat.unpair x).1 with
    | none => simp [hd] at hw
    | some d =>
      cases hr : decodeRatRep (Nat.unpair x).2 with
      | none => simp [hd, hr] at hw
      | some rRep =>
        simp only [hd, hr, Bool.and_eq_true] at hw
        obtain ⟨T, hT_class, hT_enc⟩ := exists_metric_of_checkMetricDataLH L H _ d hd hw.1
        obtain ⟨_, r, hr_eq, rfl⟩ := (decodeRatRep_some_iff _ rRep).mp hr
        have hx : x = Nat.pair (encodeMetricTable T) (encodeRat r) := by
          rw [hT_enc, ← hr_eq, Nat.pair_unpair]
        have hdec_T : decodeLossTableData (encodeLossTable T.toLossTable) = some d := by
          change decodeLossTableData (encodeMetricTable T) = some d; rw [hT_enc]; exact hd
        exact ⟨T, r, hT_class, hx,
          (R_J_lt_iff_exists_ratJCover T.toLossTable D hD0 hD1 r d hdec_T).mpr ⟨w, hw.2⟩⟩

/-- Unconditional `Π⁰₁` membership of `MetricRatGe L H D`. -/
theorem metric_rat_ge_in_Pi01 (L H D : ℚ)
    (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH1 : H ≤ 1) :
    Pi01 mathlibComputableModel (MetricRatGe L H D hD0.le) := by
  obtain ⟨R_lt, hR_lt_comp, hR_lt_spec⟩ := metric_rat_lt_in_Sigma01 L H D hD0 hDL hLH hH1
  let validMetricPair : ℕ → Bool := fun x =>
    let p := Nat.unpair x
    match decodeLossTableData p.1, decodeRatRep p.2 with
    | some d, some _ => checkMetricDataLH L H d
    | _, _ => false
  have hval_prim : Primrec validMetricPair := by
    have h1 := primrec_decodeLossTableData.comp (Primrec.fst.comp Primrec.unpair)
    have h2 := primrec_decodeRatRep.comp (Primrec.snd.comp Primrec.unpair)
    have hinner : Primrec₂ (fun (p : ℕ × LossTableData) (_ : RatRep) =>
        checkMetricDataLH L H p.2) := by
      refine Primrec₂.mk ?_
      exact (primrec_checkMetricDataLH L H).comp (Primrec.snd.comp Primrec.fst)
    have houter : Primrec₂ (fun (x : ℕ) (d : LossTableData) =>
        Option.casesOn (decodeRatRep (Nat.unpair x).2) false (fun _ =>
          checkMetricDataLH L H d)) := by
      refine Primrec₂.mk ?_
      exact Primrec.option_casesOn (σ := Bool) (h2.comp Primrec.fst)
        (Primrec.const false) hinner
    have hval_core : Primrec (fun x : ℕ =>
        Option.casesOn (decodeLossTableData (Nat.unpair x).1) false (fun d =>
          Option.casesOn (decodeRatRep (Nat.unpair x).2) false (fun _ =>
            checkMetricDataLH L H d))) :=
      Primrec.option_casesOn (σ := Bool) h1 (Primrec.const false) houter
    exact hval_core.of_eq (fun x => by
      dsimp [validMetricPair]
      cases decodeLossTableData (Nat.unpair x).1 <;>
        cases decodeRatRep (Nat.unpair x).2 <;> rfl)
  let R_ge : ℕ → ℕ → Bool := fun x w => validMetricPair x && !(R_lt x w)
  have hR_ge_comp : mathlibComputableModel.ComputablePred2 R_ge :=
    (Computable₂.comp Primrec.and.to_comp (hval_prim.to_comp.comp Computable.fst)
      (Primrec.not.to_comp.comp hR_lt_comp)).of_eq (fun _ => rfl)
  refine ⟨R_ge, hR_ge_comp, fun x => ?_⟩
  constructor
  · rintro ⟨T, r, hT, rfl, hge⟩ w
    obtain ⟨_, hdec, _⟩ := decodeLossTableData_encodeLossTable T.toLossTable
    have hchk := checkMetricDataLH_encodeMetricTable L H T hT hdec
    have hv : validMetricPair (Nat.pair (encodeMetricTable T) (encodeRat r)) = true := by
      dsimp [validMetricPair]; rw [Nat.unpair_pair, hdec, decodeRatRep_encodeRat]; exact hchk
    have hn : R_lt (Nat.pair (encodeMetricTable T) (encodeRat r)) w = false := by
      by_contra h
      have h' : R_lt (Nat.pair (encodeMetricTable T) (encodeRat r)) w = true :=
        Bool.eq_true_of_not_eq_false h
      obtain ⟨T', r', _, heq, hlt⟩ := (hR_lt_spec _).mp ⟨w, h'⟩
      have hp := Nat.pair_eq_pair.mp heq
      have hTeq : T'.toLossTable = T.toLossTable := encodeLossTable_injective hp.1
      have hreq := encodeRat_injective hp.2
      rw [hTeq, hreq] at hlt
      linarith
    simp [R_ge, hv, hn]
  · intro hw
    have h0 := hw 0
    dsimp [R_ge] at h0
    simp only [Bool.and_eq_true] at h0
    have hv := h0.1
    dsimp [validMetricPair] at hv
    cases hd : decodeLossTableData (Nat.unpair x).1 with
    | none => simp [hd] at hv
    | some d =>
      cases hr : decodeRatRep (Nat.unpair x).2 with
      | none => simp [hd, hr] at hv
      | some rRep =>
        simp only [hd, hr] at hv
        obtain ⟨T, hT_class, hT_enc⟩ := exists_metric_of_checkMetricDataLH L H _ d hd hv
        obtain ⟨_, r, hr_eq, _⟩ := (decodeRatRep_some_iff _ rRep).mp hr
        have hx : x = Nat.pair (encodeMetricTable T) (encodeRat r) := by
          rw [hT_enc, ← hr_eq, Nat.pair_unpair]
        refine ⟨T, r, hT_class, hx, ?_⟩
        by_contra hlt_not
        obtain ⟨w, hRw⟩ := (hR_lt_spec x).mp ⟨T, r, hT_class, hx, lt_of_not_ge hlt_not⟩
        have hww := hw w
        dsimp [R_ge] at hww
        rw [hRw] at hww
        simp at hww

/-- Smallest `k < N` satisfying `p k = true` (returning `N` if none). -/
def minNatBelow (N : ℕ) (p : ℕ → Bool) : ℕ :=
  (List.range N).foldr (fun k acc => if p k = true then k else acc) N

lemma primrec_minNatBelow {α : Type*} [Primcodable α] {fn : α → ℕ} {p : α → ℕ → Bool}
    (hfn : Primrec fn) (hp : Primrec₂ p) :
    Primrec (fun a => minNatBelow (fn a) (p a)) := by
  have hstep : Primrec₂ (fun (a : α) (ka : ℕ × ℕ) =>
      if p a ka.1 = true then ka.1 else ka.2) := by
    refine Primrec₂.mk ?_
    exact Primrec.ite
      (Primrec.eq.comp (Primrec₂.comp hp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.const true))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr (Primrec.list_range.comp hfn) hfn hstep).of_eq (fun _ => rfl)

lemma foldr_min_aux (N : ℕ) (p : ℕ → Bool) :
    ∀ l : List ℕ, List.Pairwise (· < ·) l → (∃ x ∈ l, p x = true) →
      let y := l.foldr (fun k acc => if p k = true then k else acc) N
      y ∈ l ∧ p y = true ∧ ∀ z ∈ l, z < y → p z = false := by
  intro l hpw hex
  induction l with
  | nil => rcases hex with ⟨x, hx, _⟩; simp at hx
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw; dsimp
    cases ha : p a
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      have hex_t : ∃ x ∈ t, p x = true := by
        obtain ⟨x, hx, hpx⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hxt
        · rw [ha] at hpx; simp at hpx
        · exact ⟨x, hxt, hpx⟩
      obtain ⟨hy_t, hpy, hmin_t⟩ := ih hpw.2 hex_t
      refine ⟨List.mem_cons_of_mem a hy_t, hpy, fun z hz hlt => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact ha
      · exact hmin_t z hzt hlt
    · simp only [ha, ↓reduceIte]
      refine ⟨List.mem_cons_self, ha, fun z hz hlt => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · exact absurd (lt_trans hlt (hpw.1 z hzt)) (lt_irrefl a)

lemma minNatBelow_spec (N : ℕ) (p : ℕ → Bool) (hex : ∃ m < N, p m = true) :
    let k := minNatBelow N p
    k < N ∧ p k = true ∧ ∀ j < k, p j = false := by
  obtain ⟨m, hm, hpm⟩ := hex
  have hpw : List.Pairwise (· < ·) (List.range N) := by
    induction N with
    | zero => simp
    | succ _ ih =>
      rw [List.range_succ, List.pairwise_append]
      exact ⟨ih, by simp, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact List.mem_range.mp ha⟩
  have h := foldr_min_aux N p (List.range N) hpw ⟨m, List.mem_range.mpr hm, hpm⟩
  dsimp at h
  exact ⟨List.mem_range.mp h.1, h.2.1, fun j hj =>
    h.2.2 j (List.mem_range.mpr (lt_trans hj (List.mem_range.mp h.1))) hj⟩

/-- Computable ceiling of `2 ^ ((a / b) * m)` via bounded `Nat` root search. -/
def ceilPow2Root (a b m : ℕ) : ℕ :=
  minNatBelow (2 ^ (a * m) + 1) (fun k => decide (1 ≤ k ∧ 2 ^ (a * m) ≤ k ^ b))

lemma primrec_ceilPow2Root :
    Primrec (fun s : (ℕ × ℕ) × ℕ => ceilPow2Root s.1.1 s.1.2 s.2) := by
  have hN : Primrec (fun s : (ℕ × ℕ) × ℕ => 2 ^ (s.1.1 * s.2) + 1) :=
    Primrec.succ.comp (primrec_nat_pow.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hp : Primrec₂ (fun (s : (ℕ × ℕ) × ℕ) (k : ℕ) =>
      decide (1 ≤ k ∧ 2 ^ (s.1.1 * s.2) ≤ k ^ s.1.2)) := by
    refine Primrec₂.mk ?_
    have h1 := (PrimrecRel.decide Primrec.nat_le).comp
      (Primrec.const 1) Primrec.snd
    have h2 := (PrimrecRel.decide Primrec.nat_le).comp
      (primrec_nat_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)))
      (primrec_nat_pow.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    exact (Primrec.and.comp h1 h2).of_eq (fun z => by
      by_cases h1b : 1 ≤ z.2 <;> by_cases h2b : 2 ^ (z.1.1.1 * z.1.2) ≤ z.2 ^ z.1.1.2 <;>
        simp [h1b, h2b])
  exact primrec_minNatBelow hN hp

lemma ceilPow2Root_bounds (a b m : ℕ) (hb : 0 < b) :
    0 < ceilPow2Root a b m ∧
    ((a : ℝ) / (b : ℝ)) * (m : ℝ) ≤ log2 (ceilPow2Root a b m : ℝ) ∧
    log2 (ceilPow2Root a b m : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * (m : ℝ) + 1 := by
  let M := 2 ^ (a * m)
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hM_pow : M ≤ M ^ b := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ b := Nat.pow_le_pow_right hM1 hb
  have hspec := minNatBelow_spec (M + 1) (fun k => decide (1 ≤ k ∧ M ≤ k ^ b))
    ⟨M, Nat.lt_succ_self M, by simp [hM1, hM_pow]⟩
  dsimp at hspec
  change ceilPow2Root a b m < M + 1 ∧ _ at hspec
  set k := ceilPow2Root a b m
  have hk_prop : 1 ≤ k ∧ M ≤ k ^ b := of_decide_eq_true hspec.2.1
  have hk_pos : 0 < k := hk_prop.1
  have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hlow : ((a : ℝ) / (b : ℝ)) * (m : ℝ) ≤ log2 (k : ℝ) := by
    have hlog := log2_le_log2 hM_posR (by exact_mod_cast hk_prop.2 : (M : ℝ) ≤ ((k ^ b : ℕ) : ℝ))
    have hlogM : log2 (M : ℝ) = (a : ℝ) * (m : ℝ) := by
      dsimp [M]; rw [Nat.cast_pow, Nat.cast_ofNat, log2_pow_eq (by norm_num) (a * m),
        log2_two, mul_one, Nat.cast_mul]
    have hlogK : log2 ((k ^ b : ℕ) : ℝ) = (b : ℝ) * log2 (k : ℝ) := by
      rw [Nat.cast_pow, log2_pow_eq hk_posR b]
    rw [hlogM, hlogK] at hlog
    rw [div_mul_eq_mul_div, div_le_iff₀ hb_posR]; linarith
  have hhigh : log2 (k : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * (m : ℝ) + 1 := by
    by_cases hk1 : k = 1
    · rw [hk1, Nat.cast_one, log2_one]; positivity
    · have hk2 : 2 ≤ k := by omega
      have hkm1_false := hspec.2.2 (k - 1) (by omega)
      have hkm1_lt : (k - 1) ^ b < M := by
        by_contra hge
        have ht : decide (1 ≤ k - 1 ∧ M ≤ (k - 1) ^ b) = true :=
          decide_eq_true ⟨by omega, not_lt.mp hge⟩
        rw [ht] at hkm1_false; simp at hkm1_false
      have hmul_lt : (2 * (k - 1)) ^ b < 2 ^ b * M := by
        rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_left hkm1_lt (pow_pos (by omega) b)
      have hnat : k ^ b < 2 ^ (b + a * m) :=
        lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) b)
          (by calc (2 * (k - 1)) ^ b < 2 ^ b * M := hmul_lt
              _ = 2 ^ (b + a * m) := by dsimp [M]; rw [pow_add])
      have hlog := log2_le_log2 (pow_pos hk_posR b) (by exact_mod_cast hnat.le)
      have hlogK : log2 ((k : ℝ) ^ b) = (b : ℝ) * log2 (k : ℝ) := log2_pow_eq hk_posR b
      have hlogR : log2 ((2 ^ (b + a * m) : ℕ) : ℝ) = (b : ℝ) + (a : ℝ) * (m : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, log2_pow_eq (by norm_num), log2_two, mul_one,
          Nat.cast_add, Nat.cast_mul]
      rw [Nat.cast_pow] at hlog; rw [hlogK, hlogR] at hlog
      have hdiv : log2 (k : ℝ) ≤ ((b : ℝ) + (a : ℝ) * (m : ℝ)) / (b : ℝ) :=
        (le_div_iff₀ hb_posR).mpr (by linarith)
      have heq : ((b : ℝ) + (a : ℝ) * (m : ℝ)) / (b : ℝ) =
          ((a : ℝ) / (b : ℝ)) * (m : ℝ) + 1 := by field [hb_posR.ne']
      linarith
  exact ⟨hk_pos, hlow, hhigh⟩

/-- Entrywise `RatRep` cost for `buildTwoScaleMetric`. -/
def twoScaleEntryRatRep (d : LossTableData) (Lrep Hrep : RatRep) (K M1 i q j : ℕ) : RatRep :=
  let NL := d.1 * K * M1
  if i = j then (false, 0, 1)
  else if i < NL then
    if j < NL then Hrep
    else
      if (i / M1) % K = (j - NL) % K then
        if ratRepEq (tableDataCost d ((i / M1) / K) q ((j - NL) / K)) (false, 0, 1) = true
        then Lrep else Hrep
      else Hrep
  else
    if j < NL then
      if (j / M1) % K = (i - NL) % K then
        if ratRepEq (tableDataCost d ((j / M1) / K) q ((i - NL) / K)) (false, 0, 1) = true
        then Lrep else Hrep
      else Hrep
    else Lrep

/-- Primitive-recursive Gödel-code builder for `buildTwoScaleMetric`. -/
def twoScaleMetricCode (Lrep Hrep : RatRep) (K M1 dCode : ℕ) : ℕ :=
  if K = 0 ∨ M1 = 0 then 0 else
  match decodeLossTableData dCode with
  | none => 0
  | some d =>
    let Xplus := d.1 * K * M1 + d.2.2.1 * K
    let Qplus := d.2.1
    let entries := (List.range (Xplus * Qplus * Xplus)).map (fun idx =>
      let i := idx / (Qplus * Xplus)
      let rem := idx % (Qplus * Xplus)
      encodeRatRep (twoScaleEntryRatRep d Lrep Hrep K M1 i (rem / Xplus) (rem % Xplus)))
    Nat.pair Xplus (Nat.pair Qplus (Nat.pair Xplus (encodeNatList entries)))

private lemma primrec_twoScaleEntryRatRep_of {α : Type*} [Primcodable α]
    (Lrep Hrep : RatRep) {fd : α → LossTableData} {fK fM1 fi fq fj : α → ℕ}
    (hd : Primrec fd) (hK : Primrec fK) (hM1 : Primrec fM1)
    (hi : Primrec fi) (hq : Primrec fq) (hj : Primrec fj) :
    Primrec (fun a =>
      twoScaleEntryRatRep (fd a) Lrep Hrep (fK a) (fM1 a) (fi a) (fq a) (fj a)) := by
  unfold twoScaleEntryRatRep; dsimp only
  let sNL := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.fst.comp hd) hK) hM1
  let hEq1 := ch07_primrec_ratRepEq (ch07_primrec_tableDataCost hd
    (Primrec.nat_div.comp (Primrec.nat_div.comp hi hM1) hK) hq
    (Primrec.nat_div.comp (Primrec.nat_sub.comp hj sNL) hK)) (Primrec.const (false, 0, 1))
  let hEq2 := ch07_primrec_ratRepEq (ch07_primrec_tableDataCost hd
    (Primrec.nat_div.comp (Primrec.nat_div.comp hj hM1) hK) hq
    (Primrec.nat_div.comp (Primrec.nat_sub.comp hi sNL) hK)) (Primrec.const (false, 0, 1))
  let b1 := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hi hM1) hK)
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp hj sNL) hK))
    (Primrec.ite (Primrec.eq.comp hEq1 (Primrec.const true))
      (Primrec.const Lrep) (Primrec.const Hrep)) (Primrec.const Hrep)
  let b2 := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hj hM1) hK)
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp hi sNL) hK))
    (Primrec.ite (Primrec.eq.comp hEq2 (Primrec.const true))
      (Primrec.const Lrep) (Primrec.const Hrep)) (Primrec.const Hrep)
  exact Primrec.ite (Primrec.eq.comp hi hj) (Primrec.const (false, 0, 1))
    (Primrec.ite (Primrec.nat_lt.comp hi sNL)
      (Primrec.ite (Primrec.nat_lt.comp hj sNL) (Primrec.const Hrep) b1)
      (Primrec.ite (Primrec.nat_lt.comp hj sNL) b2 (Primrec.const Lrep)))

lemma primrec_twoScaleEntryRatRep (Lrep Hrep : RatRep) :
    Primrec (fun z : (((LossTableData × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) =>
      twoScaleEntryRatRep z.1.1.1 Lrep Hrep z.1.1.2 z.1.2 z.2.1.1 z.2.1.2 z.2.2) :=
  primrec_twoScaleEntryRatRep_of Lrep Hrep
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

private lemma primrec_twoScaleBody_of {α : Type*} [Primcodable α]
    (Lrep Hrep : RatRep) {fd : α → LossTableData} {fK fM1 : α → ℕ}
    (hd : Primrec fd) (hK : Primrec fK) (hM1 : Primrec fM1) :
    Primrec (fun a =>
      let d := fd a; let K := fK a; let M1 := fM1 a
      let Xplus := d.1 * K * M1 + d.2.2.1 * K; let Qplus := d.2.1
      let entries := (List.range (Xplus * Qplus * Xplus)).map (fun idx =>
        let i := idx / (Qplus * Xplus); let rem := idx % (Qplus * Xplus)
        encodeRatRep (twoScaleEntryRatRep d Lrep Hrep K M1 i (rem / Xplus) (rem % Xplus)))
      Nat.pair Xplus (Nat.pair Qplus (Nat.pair Xplus (encodeNatList entries)))) := by
  dsimp only
  let sXp := Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp hd) hK) hM1)
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hd))) hK)
  let sQp := Primrec.fst.comp (Primrec.snd.comp hd)
  have hentry : Primrec₂ (fun (a : α) (idx : ℕ) =>
      let d := fd a; let K := fK a; let M1 := fM1 a
      let Xplus := d.1 * K * M1 + d.2.2.1 * K; let Qplus := d.2.1
      let i := idx / (Qplus * Xplus); let rem := idx % (Qplus * Xplus)
      encodeRatRep (twoScaleEntryRatRep d Lrep Hrep K M1 i (rem / Xplus) (rem % Xplus))) := by
    refine Primrec₂.mk ?_
    dsimp only
    let zXp := sXp.comp Primrec.fst
    let zQX := Primrec.nat_mul.comp (sQp.comp Primrec.fst) zXp
    let zrem := Primrec.nat_mod.comp Primrec.snd zQX
    exact primrec_encodeRatRep.comp (primrec_twoScaleEntryRatRep_of Lrep Hrep
      (hd.comp Primrec.fst) (hK.comp Primrec.fst) (hM1.comp Primrec.fst)
      (Primrec.nat_div.comp Primrec.snd zQX)
      (Primrec.nat_div.comp zrem zXp) (Primrec.nat_mod.comp zrem zXp))
  exact Primrec₂.natPair.comp sXp (Primrec₂.natPair.comp sQp (Primrec₂.natPair.comp sXp
    (primrec_encodeNatList.comp (Primrec.list_map (Primrec.list_range.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp sXp sQp) sXp)) hentry))))

lemma primrec_twoScaleMetricCode (Lrep Hrep : RatRep) :
    Primrec (fun p : (ℕ × ℕ) × ℕ => twoScaleMetricCode Lrep Hrep p.1.1 p.1.2 p.2) := by
  have hsome : Primrec₂ (fun (p : (ℕ × ℕ) × ℕ) (d : LossTableData) =>
      let Xplus := d.1 * p.1.1 * p.1.2 + d.2.2.1 * p.1.1; let Qplus := d.2.1
      let entries := (List.range (Xplus * Qplus * Xplus)).map (fun idx =>
        let i := idx / (Qplus * Xplus); let rem := idx % (Qplus * Xplus)
        encodeRatRep (twoScaleEntryRatRep d Lrep Hrep p.1.1 p.1.2 i
          (rem / Xplus) (rem % Xplus)))
      Nat.pair Xplus (Nat.pair Qplus (Nat.pair Xplus (encodeNatList entries)))) := by
    refine Primrec₂.mk ?_
    exact primrec_twoScaleBody_of Lrep Hrep Primrec.snd
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hdec := Primrec.option_casesOn (σ := ℕ) (primrec_decodeLossTableData.comp Primrec.snd)
    (Primrec.const 0) hsome
  have hcond := Primrec.ite (Primrec.eq.comp (Primrec.nat_mul.comp
    (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) (Primrec.const 0))
    (Primrec.const 0) hdec
  refine hcond.of_eq (fun p => ?_)
  dsimp [twoScaleMetricCode]
  by_cases hKM : p.1.1 = 0 ∨ p.1.2 = 0
  · have hmul : p.1.1 * p.1.2 = 0 := by rcases hKM with h | h <;> simp [h]
    simp [hKM, hmul]
  · have hmul : p.1.1 * p.1.2 ≠ 0 := Nat.mul_ne_zero (fun h => hKM (Or.inl h))
      (fun h => hKM (Or.inr h))
    simp only [hKM, hmul, ↓reduceIte]; cases hd : decodeLossTableData p.2 <;> simp [hd]

lemma twoScaleEquiv_symm_coord (Xbin K M1 Abin : ℕ) (hK : 0 < K) (hM1 : 0 < M1)
    (i : Fin (Xbin * K * M1 + Abin * K)) :
    (i.1 < Xbin * K * M1 →
      ∃ (hi : i.1 < Xbin * K * M1),
        (twoScaleEquiv Xbin K M1 Abin).symm i =
          Sum.inl ((⟨(i.1 / M1) / K, by
              have h1 : i.1 / M1 < Xbin * K := by rw [Nat.div_lt_iff_lt_mul hM1]; exact hi
              rw [Nat.div_lt_iff_lt_mul hK]; exact h1⟩,
            ⟨(i.1 / M1) % K, Nat.mod_lt _ hK⟩), ⟨i.1 % M1, Nat.mod_lt _ hM1⟩)) ∧
    (Xbin * K * M1 ≤ i.1 →
      (twoScaleEquiv Xbin K M1 Abin).symm i =
        Sum.inr (⟨(i.1 - Xbin * K * M1) / K, by
            have h1 : i.1 - Xbin * K * M1 < Abin * K := by omega
            rw [Nat.div_lt_iff_lt_mul hK]; exact h1⟩,
          ⟨(i.1 - Xbin * K * M1) % K, Nat.mod_lt _ hK⟩)) := by
  constructor
  · intro hi
    refine ⟨hi, ?_⟩
    have hi_eq : i = Fin.castAdd (Abin * K) ⟨i.1, hi⟩ := rfl
    rw [hi_eq]
    simp only [twoScaleEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    rfl
  · intro hge
    have hk : i.1 - Xbin * K * M1 < Abin * K := by omega
    have hi_eq : i = Fin.natAdd (Xbin * K * M1) ⟨i.1 - Xbin * K * M1, hk⟩ := by
      ext; simp only [Fin.val_natAdd]; omega
    rw [hi_eq]
    simp only [twoScaleEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_natAdd, Sum.map_inr]
    rfl

lemma twoScaleEntry_cross_eq (ρ : LossTable) (L H : ℚ) (K M1 : ℕ) (rs : List RatRep)
    (hcost : ∀ x q a, ratRepToRat (tableDataCost (ρ.X, ρ.Q, ρ.A, rs) x.1 q.1 a.1) = ρ.c x q a)
    (hK : 0 < K) (hM1 : 0 < M1) (iL q jR : ℕ)
    (hiL : iL < ρ.X * K * M1) (hq : q < ρ.Q) (hjR : jR < ρ.A * K) :
    ratRepToRat (if (iL / M1) % K = jR % K then
        if ratRepEq (tableDataCost (ρ.X, ρ.Q, ρ.A, rs) ((iL / M1) / K) q (jR / K))
          (false, 0, 1) = true then ratToRatRep L else ratToRatRep H
      else ratToRatRep H) =
      (if (⟨(iL / M1) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨jR % K, Nat.mod_lt _ hK⟩ ∧
          ρ.c ⟨(iL / M1) / K, by
              have h1 : iL / M1 < ρ.X * K := by rw [Nat.div_lt_iff_lt_mul hM1]; exact hiL
              rw [Nat.div_lt_iff_lt_mul hK]; exact h1⟩
            ⟨q, hq⟩
            ⟨jR / K, by rw [Nat.div_lt_iff_lt_mul hK]; exact hjR⟩ = 0
      then L else H) := by
  have hx_lt : (iL / M1) / K < ρ.X := by
    have h1 : iL / M1 < ρ.X * K := by rw [Nat.div_lt_iff_lt_mul hM1]; exact hiL
    rw [Nat.div_lt_iff_lt_mul hK]; exact h1
  have ha_lt : jR / K < ρ.A := by rw [Nat.div_lt_iff_lt_mul hK]; exact hjR
  have hce := hcost ⟨(iL / M1) / K, hx_lt⟩ ⟨q, hq⟩ ⟨jR / K, ha_lt⟩
  have hreq : ratRepEq (tableDataCost (ρ.X, ρ.Q, ρ.A, rs) ((iL / M1) / K) q (jR / K))
      (false, 0, 1) = true ↔ ρ.c ⟨(iL / M1) / K, hx_lt⟩ ⟨q, hq⟩ ⟨jR / K, ha_lt⟩ = 0 := by
    rw [ratRepEq_iff, hce]; rfl
  by_cases hu : (iL / M1) % K = jR % K
  · have hu_fin : (⟨(iL / M1) % K, Nat.mod_lt _ hK⟩ : Fin K) =
        ⟨jR % K, Nat.mod_lt _ hK⟩ := Fin.ext hu
    by_cases hc0 : ratRepEq (tableDataCost (ρ.X, ρ.Q, ρ.A, rs) ((iL / M1) / K) q (jR / K))
        (false, 0, 1) = true
    · simp [hu, hu_fin, hc0, hreq.mp hc0, ratRepToRat_ratToRatRep]
    · have hc0' : ρ.c _ _ _ ≠ 0 := fun h => hc0 (hreq.mpr h)
      simp [hu, hu_fin, hc0, hc0', ratRepToRat_ratToRatRep]
  · have hu_fin : (⟨(iL / M1) % K, Nat.mod_lt _ hK⟩ : Fin K) ≠
        ⟨jR % K, Nat.mod_lt _ hK⟩ := fun h => hu (congrArg Fin.val h)
    simp [hu, hu_fin, ratRepToRat_ratToRatRep]

lemma twoScaleMetricCode_eq (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (L H : ℚ) (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1) :
    twoScaleMetricCode (ratToRatRep L) (ratToRatRep H) K M1 (encodeLossTable ρ) =
      encodeMetricTable (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1) := by
  obtain ⟨rs, hdec, _, hcost⟩ := decodeLossTableData_encodeLossTable ρ
  let Tp := buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1
  have hKM : ¬ (K = 0 ∨ M1 = 0) := by omega
  dsimp [twoScaleMetricCode]; simp only [hKM, ↓reduceIte, hdec]
  have hlen_rhs :
      (((List.finRange Tp.X).map fun x => ((List.finRange Tp.Q).map fun q =>
        (List.finRange Tp.A).map fun a => encodeRat (Tp.c x q a)).foldr (· ++ ·) []).foldr
        (· ++ ·) []).length = Tp.X * Tp.Q * Tp.A := by
    rw [flatten_map_finRange_length Tp.X _ (Tp.Q * Tp.A)
      (fun _ => flatten_map_finRange_length Tp.Q _ Tp.A (fun _ => by simp))]; ring
  have hL_eq :
      (List.range (Tp.X * Tp.Q * Tp.X)).map (fun idx =>
        let i := idx / (Tp.Q * Tp.X); let rem := idx % (Tp.Q * Tp.X)
        encodeRatRep (twoScaleEntryRatRep (ρ.X, ρ.Q, ρ.A, rs)
          (ratToRatRep L) (ratToRatRep H) K M1 i (rem / Tp.X) (rem % Tp.X))) =
      ((List.finRange Tp.X).map fun x => ((List.finRange Tp.Q).map fun q =>
        (List.finRange Tp.A).map fun a => encodeRat (Tp.c x q a)).foldr (· ++ ·) []).foldr
        (· ++ ·) [] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hlen_rhs]; rfl)
      (fun idx h1 h2 => ?_)
    rw [List.length_map, List.length_range] at h1
    have hQX_pos : 0 < Tp.Q * Tp.X := Nat.mul_pos Tp.hQ Tp.hX
    let i := idx / (Tp.Q * Tp.X); let rem := idx % (Tp.Q * Tp.X)
    let q := rem / Tp.X; let j := rem % Tp.X
    have hi_lt : i < Tp.X := Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; exact h1)
    have hq_lt : q < Tp.Q := Nat.div_lt_of_lt_mul (Nat.mod_lt _ hQX_pos)
    have hj_lt : j < Tp.X := Nat.mod_lt _ Tp.hX
    have hidx_eq : (i * Tp.Q + q) * Tp.A + j = idx := by
      have h1' := Nat.div_add_mod idx (Tp.Q * Tp.X); have h2' := Nat.div_add_mod rem Tp.X
      have hAeq : Tp.A = Tp.X := Tp.eq_dim; dsimp [i, rem, q, j] at *; rw [hAeq]; nlinarith
    have hget_rhs := encodeLossTable_entries_get Tp.toLossTable
      ⟨i, hi_lt⟩ ⟨q, hq_lt⟩ ⟨j, Nat.lt_of_lt_of_eq hj_lt Tp.eq_dim.symm⟩
    rw [hidx_eq, ← List.getElem?_eq_getElem h2] at hget_rhs
    rw [Option.some.inj hget_rhs.symm]
    simp only [List.getElem_map, List.getElem_range]
    let rep := twoScaleEntryRatRep (ρ.X, ρ.Q, ρ.A, rs)
      (ratToRatRep L) (ratToRatRep H) K M1 i q j
    have hrep_can : ratRepCanonical rep = true := by
      dsimp [rep, twoScaleEntryRatRep]; split_ifs <;> first | rfl | exact ratToRatRep_canonical _
    rw [← encodeRat_ratRepToRat_of_canonical hrep_can]
    congr 1
    have hci := twoScaleEquiv_symm_coord ρ.X K M1 ρ.A hK hM1 ⟨i, hi_lt⟩
    have hcj := twoScaleEquiv_symm_coord ρ.X K M1 ρ.A hK hM1 ⟨j, hj_lt⟩
    dsimp [Tp, buildTwoScaleMetric, twoScalePairDist, rep, twoScaleEntryRatRep]
    by_cases hij : i = j
    · have hij_fin : (twoScaleEquiv ρ.X K M1 ρ.A).symm ⟨i, hi_lt⟩ =
          (twoScaleEquiv ρ.X K M1 ρ.A).symm ⟨j, hj_lt⟩ := by congr 1; exact Fin.ext hij
      simp [hij, hij_fin, ratRepToRat]
    · have hij_fin : (twoScaleEquiv ρ.X K M1 ρ.A).symm ⟨i, hi_lt⟩ ≠
          (twoScaleEquiv ρ.X K M1 ρ.A).symm ⟨j, hj_lt⟩ :=
        fun h => hij (congrArg Fin.val ((twoScaleEquiv ρ.X K M1 ρ.A).symm.injective h))
      simp only [hij, hij_fin, ↓reduceIte]
      by_cases hiL : i < ρ.X * K * M1
      · obtain ⟨_, hsi⟩ := hci.1 hiL
        by_cases hjL : j < ρ.X * K * M1
        · obtain ⟨_, hsj⟩ := hcj.1 hjL; rw [hsi, hsj]; simp [hiL, hjL, ratRepToRat_ratToRatRep]
        · have hj_ge : ρ.X * K * M1 ≤ j := not_lt.mp hjL
          have hjR : j - ρ.X * K * M1 < ρ.A * K := by have := hj_lt; dsimp [Tp] at this; omega
          rw [hsi, hcj.2 hj_ge]; simp only [hiL, hjL, ↓reduceIte]
          exact twoScaleEntry_cross_eq ρ L H K M1 rs hcost hK hM1 i q (j - ρ.X * K * M1)
            hiL hq_lt hjR
      · have hi_ge : ρ.X * K * M1 ≤ i := not_lt.mp hiL
        have hiR : i - ρ.X * K * M1 < ρ.A * K := by have := hi_lt; dsimp [Tp] at this; omega
        by_cases hjL : j < ρ.X * K * M1
        · obtain ⟨_, hsj⟩ := hcj.1 hjL
          rw [hci.2 hi_ge, hsj]; simp only [hiL, hjL, ↓reduceIte]
          exact twoScaleEntry_cross_eq ρ L H K M1 rs hcost hK hM1 j q (i - ρ.X * K * M1)
            hjL hq_lt hiR
        · rw [hci.2 hi_ge, hcj.2 (not_lt.mp hjL)]; simp [hiL, hjL, ratRepToRat_ratToRatRep]
  unfold encodeMetricTable encodeLossTable; rw [hL_eq]; rfl

lemma ratRepCanonical_add (a b : RatRep) : ratRepCanonical (ratRepAdd a b) = true := by
  unfold ratRepAdd; split_ifs <;> exact ratRepCanonical_normRatRep _ _ _

lemma ratRepCanonical_sub (a b : RatRep) : ratRepCanonical (ratRepSub a b) = true := by
  unfold ratRepSub; exact ratRepCanonical_add _ _

lemma ratRepCanonical_mul (a b : RatRep) : ratRepCanonical (ratRepMul a b) = true := by
  unfold ratRepMul; exact ratRepCanonical_normRatRep _ _ _

lemma ratRepCanonical_div (a b : RatRep) : ratRepCanonical (ratRepDiv a b) = true := by
  unfold ratRepDiv; split_ifs; rfl; exact ratRepCanonical_mul _ _

/-- Strictly pre-metric §7.5 + §19 binary-lift source curve interface conditional on `hS`.
    Contains ONLY binary `LossTable` properties (no metric embedding, no `InMetricClassLH`,
    and no reducibility assumptions). -/
structure Step2ConvexSource (C : ComputableModel) (hS : BCVIIPromise C) where
  c0 : ℕ → ℚ
  hc0_bounds : ∀ e, 0 < c0 e ∧ c0 e ≤ 1
  ovh : ℕ → ℚ
  hovh_nn : ∀ e, 0 ≤ ovh e
  srcTable : ℚ → ℕ → ℕ → ℕ → LossTable
  srcTable_bin : ∀ P0 L_nat t e x q a,
    (srcTable P0 L_nat t e).c x q a = 0 ∨ (srcTable P0 L_nat t e).c x q a = 1
  srcTable_X_eq : ∀ P0 L_nat t e, 2 ≤ P0 →
    (srcTable P0 L_nat t e).X = 2 ^ (t * L_nat)
  srcTable_A_le : ∀ P0 L_nat t e,
    (srcTable P0 L_nat t e).A ≤ (srcTable P0 L_nat t e).X
  yes_rate : ∀ P0 L_nat t e, 2 ≤ P0 → 0 < L_nat → 0 < t → C.Halts e →
    R_J (srcTable P0 L_nat t e) (1 / 10) (by norm_num) ≤ (t : ℝ)
  no_convex_entropy : ∀ P0 L_nat t e, 2 ≤ P0 → 0 < L_nat → 0 < t →
    (P0 : ℝ) + (ovh e : ℝ) ≤ (L_nat : ℝ) → ¬ C.Halts e →
    ∃ f : ℝ → ℝ,
      (∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ f y) ∧
      (∀ a b lam, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ lam → lam ≤ 1 →
        f (lam * a + (1 - lam) * b) ≤ lam * f a + (1 - lam) * f b) ∧
      (1 + (c0 e : ℝ)) / (L_nat : ℝ) ≤ f (1 / 10) ∧
      f ((1 / 10 : ℝ) * (P0 : ℝ) / ((P0 : ℝ) - 1)) = 0 ∧
      (∀ y, (1 / 10 : ℝ) ≤ y → y < (1 / 10 : ℝ) * (P0 : ℝ) / ((P0 : ℝ) - 1) →
        (step2Deficit (P0 : ℝ) (1 / 10) y +
          (c0 e : ℝ) * (step2Deficit (P0 : ℝ) (1 / 10) y) ^ 2) / (L_nat : ℝ) ≤ f y) ∧
      (∀ ν : Fin (srcTable P0 L_nat t e).X → ℝ, IsProbDist ν →
        shannonEntropy ν ≤ log2 ((srcTable P0 L_nat t e).X : ℝ) -
          ((t : ℝ) * (L_nat : ℝ)) * min 1 (f (g (srcTable P0 L_nat t e) ν)))

/-- Concrete `Mathlib` computability witness for `Step2ConvexSource`. -/
structure Step2ConvexSourceComputable (hS : BCVIIPromise mathlibComputableModel)
    (hSrc : Step2ConvexSource mathlibComputableModel hS) where
  c0_comp : Computable (fun e => encodeRat (hSrc.c0 e))
  ovh_comp : Computable (fun e => encodeRat (hSrc.ovh e))
  srcTable_comp : ∀ (fP0 : ℕ → ℚ) (fL ft : ℕ → ℕ),
    Computable (fun e => encodeRat (fP0 e)) → Computable fL → Computable ft →
    Computable (fun e => encodeLossTable (hSrc.srcTable (fP0 e) (fL e) (ft e) e))

def step6Eta (p q : ℕ) : ℚ :=
  min (1 / 8 : ℚ) ((2 * (p : ℚ) - (q : ℚ)) / (4 * (p : ℚ)))

def step6D19 (p q : ℕ) : ℚ := (1 - step6Eta p q) * (1 / 10)
def step6Q19 (p q : ℕ) : ℚ := 1 + 1 / step6D19 p q
def step6GapDen (p q : ℕ) : ℚ := (p : ℚ) + ((q : ℚ) - (p : ℚ)) * (1 / 10)
def step6Target (p q : ℕ) : ℚ := (1 - step6Eta p q) / (1 + step6D19 p q)
def step6EpsGap (p q : ℕ) : ℚ := step6Target p q - ((q : ℚ) - (p : ℚ)) / step6GapDen p q
def step6SlopeDen (p q : ℕ) : ℚ :=
  (1 / 2 - (1 / 10 : ℚ)) * (((q : ℚ) - (p : ℚ)) / step6GapDen p q)

def step6B1Rep (p q : ℕ) (ovhRep : RatRep) : RatRep :=
  ratRepAdd (ratRepDiv (ratRepMul (ratToRatRep (step6Target p q))
    (ratRepAdd (false, 1, 1) ovhRep)) (ratToRatRep (step6EpsGap p q))) (false, 1, 1)

def step6B2Rep (p q : ℕ) (c0Rep : RatRep) : RatRep :=
  ratRepAdd (ratRepDiv (ratRepAdd (false, 1, 1) (ratRepMul (false, 7, 16) c0Rep))
    (ratToRatRep (step6SlopeDen p q))) (false, 1, 1)

def step6P0MinRep (p q : ℕ) (c0Rep ovhRep : RatRep) : RatRep :=
  let b1 := step6B1Rep p q ovhRep; let b2 := step6B2Rep p q c0Rep
  let m12 := if ratRepLe b1 b2 = true then b2 else b1
  if ratRepLe (false, 2, 1) m12 = true then m12 else (false, 2, 1)

def step6KMul (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : ℕ :=
  let r := ratRepAdd (ratRepAdd (step6P0MinRep p q c0Rep ovhRep) ovhRep) (false, e, 1)
  r.2.1 / (if r.2.2 = 0 then 1 else r.2.2) + 1

def step6P0Rep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepSub (false, step6KMul p q c0Rep ovhRep e * (step6Q19 p q).den, 1) ovhRep

def step6LNat (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : ℕ :=
  step6KMul p q c0Rep ovhRep e * (step6Q19 p q).num.natAbs

def step6REffRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (ratRepAdd (false, 1, 1) (ratRepMul (false, 7, 16) c0Rep))
    (false, step6LNat p q c0Rep ovhRep e, 1)

def step6RYesRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (false, 1, 1) (false, step6LNat p q c0Rep ovhRep e, 1)

def step6SBitRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepMul (ratRepDiv (ratRepSub (step6P0Rep p q c0Rep ovhRep e) (false, 1, 1))
    (ratRepMul (false, 1, 10) (false, step6LNat p q c0Rep ovhRep e, 1)))
    (ratRepAdd (false, 1, 1) (ratRepDiv c0Rep (false, 2, 1)))

def step6SStarRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (step6SBitRep p q c0Rep ovhRep e) (ratToRatRep ((q : ℚ) - (p : ℚ)))

def step6CMRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepSub (ratRepMul (step6SStarRep p q c0Rep ovhRep e) (ratToRatRep (step6GapDen p q)))
    (ratRepSub (false, 1, 1) (step6REffRep p q c0Rep ovhRep e))

def step6CKRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (ratRepSub (ratRepMul (step6SStarRep p q c0Rep ovhRep e)
    (ratToRatRep (((p : ℚ) + (q : ℚ)) / 2)))
    (ratRepAdd (step6CMRep p q c0Rep ovhRep e) (false, 1, 1))) (false, 2, 1)

def step6SYesRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (ratRepSub (ratRepAdd (step6CMRep p q c0Rep ovhRep e) (false, 1, 1))
    (step6RYesRep p q c0Rep ovhRep e)) (ratToRatRep (step6GapDen p q))

def step6TVal (p q d : ℕ) (err : ℚ) (c0Rep : RatRep) : ℕ :=
  let g := ratRepDiv (ratRepMul (ratRepMul (false, 7, 16) c0Rep) (false, d, 1))
    (ratToRatRep (step6GapDen p q))
  let tr := ratRepDiv (ratToRatRep (2 * err + 5)) g
  tr.2.1 / (if tr.2.2 = 0 then 1 else tr.2.2) + 1

def step6MScale (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : ℕ :=
  step6TVal p q d err c0Rep * step6LNat p q c0Rep ovhRep e

def step6KVal (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : ℕ :=
  let r := step6CKRep p q c0Rep ovhRep e
  ceilPow2Root r.2.1 r.2.2 (step6MScale p q d err c0Rep ovhRep e)

def step6M1Val (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : ℕ :=
  let r := step6CMRep p q c0Rep ovhRep e
  ceilPow2Root r.2.1 r.2.2 (step6MScale p q d err c0Rep ovhRep e)

def step6YBdRep (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepAdd (ratRepMul (ratRepSub (ratRepAdd (ratRepAdd (step6CKRep p q c0Rep ovhRep e)
    (step6CMRep p q c0Rep ovhRep e)) (false, 1, 1))
    (ratRepMul (false, d, 1) (step6SYesRep p q c0Rep ovhRep e)))
    (false, step6MScale p q d err c0Rep ovhRep e, 1)) (false, 3, 1)

def step6NBdRep (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepSub (ratRepMul (ratRepSub (ratRepAdd (ratRepAdd (step6CKRep p q c0Rep ovhRep e)
    (step6CMRep p q c0Rep ovhRep e)) (false, 1, 1))
    (ratRepMul (false, d, 1) (step6SStarRep p q c0Rep ovhRep e)))
    (false, step6MScale p q d err c0Rep ovhRep e, 1)) (false, 2, 1)

def step6CutRep (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (ratRepAdd (step6YBdRep p q d err c0Rep ovhRep e)
    (step6NBdRep p q d err c0Rep ovhRep e)) (false, 2, 1)

private lemma primrec_step6B1Rep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6B1Rep p q z.1.2) := by
  unfold step6B1Rep
  have zov : Primrec (fun z : (RatRep × RatRep) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  exact ch07_primrec_ratRepAdd
    (ch07_primrec_ratRepDiv
      (ch07_primrec_ratRepMul (Primrec.const (ratToRatRep (step6Target p q)))
        (ch07_primrec_ratRepAdd (Primrec.const (false, 1, 1)) zov))
      (Primrec.const (ratToRatRep (step6EpsGap p q))))
    (Primrec.const (false, 1, 1))

private lemma primrec_step6B2Rep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6B2Rep p q z.1.1) := by
  unfold step6B2Rep
  have zc0 : Primrec (fun z : (RatRep × RatRep) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  exact ch07_primrec_ratRepAdd
    (ch07_primrec_ratRepDiv
      (ch07_primrec_ratRepAdd (Primrec.const (false, 1, 1))
        (ch07_primrec_ratRepMul (Primrec.const (false, 7, 16)) zc0))
      (Primrec.const (ratToRatRep (step6SlopeDen p q))))
    (Primrec.const (false, 1, 1))

private lemma primrec_step6P0MinRep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6P0MinRep p q z.1.1 z.1.2) := by
  unfold step6P0MinRep; dsimp only
  have hb1 := primrec_step6B1Rep p q
  have hb2 := primrec_step6B2Rep p q
  have hm12 := Primrec.ite (Primrec.eq.comp (ch07_primrec_ratRepLe hb1 hb2) (Primrec.const true))
    hb2 hb1
  exact Primrec.ite
    (Primrec.eq.comp (ch07_primrec_ratRepLe (Primrec.const (false, 2, 1)) hm12)
      (Primrec.const true))
    hm12 (Primrec.const (false, 2, 1))

private lemma primrec_step6KMul (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6KMul p q z.1.1 z.1.2 z.2) := by
  unfold step6KMul; dsimp only
  have hr := ch07_primrec_ratRepAdd
    (ch07_primrec_ratRepAdd (primrec_step6P0MinRep p q) (Primrec.snd.comp Primrec.fst))
    (Primrec.pair (Primrec.const false) (Primrec.pair Primrec.snd (Primrec.const 1)))
  have hrd := Primrec.snd.comp (Primrec.snd.comp hr)
  exact Primrec.succ.comp (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp hr))
    (Primrec.ite (Primrec.eq.comp hrd (Primrec.const 0)) (Primrec.const 1) hrd))

private lemma primrec_step6P0Rep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6P0Rep p q z.1.1 z.1.2 z.2) := by
  unfold step6P0Rep
  exact ch07_primrec_ratRepSub
    (Primrec.pair (Primrec.const false) (Primrec.pair
      (Primrec.nat_mul.comp (primrec_step6KMul p q) (Primrec.const (step6Q19 p q).den))
      (Primrec.const 1)))
    (Primrec.snd.comp Primrec.fst)

private lemma primrec_step6LNat (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6LNat p q z.1.1 z.1.2 z.2) := by
  unfold step6LNat
  exact Primrec.nat_mul.comp (primrec_step6KMul p q)
    (Primrec.const (step6Q19 p q).num.natAbs)

private lemma primrec_step6REffRep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6REffRep p q z.1.1 z.1.2 z.2) := by
  unfold step6REffRep
  have zc0 : Primrec (fun z : (RatRep × RatRep) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  exact ch07_primrec_ratRepDiv
    (ch07_primrec_ratRepAdd (Primrec.const (false, 1, 1))
      (ch07_primrec_ratRepMul (Primrec.const (false, 7, 16)) zc0))
    (Primrec.pair (Primrec.const false)
      (Primrec.pair (primrec_step6LNat p q) (Primrec.const 1)))

private lemma primrec_step6RYesRep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6RYesRep p q z.1.1 z.1.2 z.2) := by
  unfold step6RYesRep
  exact ch07_primrec_ratRepDiv (Primrec.const (false, 1, 1))
    (Primrec.pair (Primrec.const false)
      (Primrec.pair (primrec_step6LNat p q) (Primrec.const 1)))

private lemma primrec_step6SBitRep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6SBitRep p q z.1.1 z.1.2 z.2) := by
  unfold step6SBitRep
  have zc0 : Primrec (fun z : (RatRep × RatRep) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  exact ch07_primrec_ratRepMul
    (ch07_primrec_ratRepDiv
      (ch07_primrec_ratRepSub (primrec_step6P0Rep p q) (Primrec.const (false, 1, 1)))
      (ch07_primrec_ratRepMul (Primrec.const (false, 1, 10))
        (Primrec.pair (Primrec.const false)
          (Primrec.pair (primrec_step6LNat p q) (Primrec.const 1)))))
    (ch07_primrec_ratRepAdd (Primrec.const (false, 1, 1))
      (ch07_primrec_ratRepDiv zc0 (Primrec.const (false, 2, 1))))

private lemma primrec_step6SStarRep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6SStarRep p q z.1.1 z.1.2 z.2) := by
  unfold step6SStarRep
  exact ch07_primrec_ratRepDiv (primrec_step6SBitRep p q)
    (Primrec.const (ratToRatRep ((q : ℚ) - (p : ℚ))))

private lemma primrec_step6CMRep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6CMRep p q z.1.1 z.1.2 z.2) := by
  unfold step6CMRep
  exact ch07_primrec_ratRepSub
    (ch07_primrec_ratRepMul (primrec_step6SStarRep p q)
      (Primrec.const (ratToRatRep (step6GapDen p q))))
    (ch07_primrec_ratRepSub (Primrec.const (false, 1, 1)) (primrec_step6REffRep p q))

private lemma primrec_step6CKRep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6CKRep p q z.1.1 z.1.2 z.2) := by
  unfold step6CKRep
  exact ch07_primrec_ratRepDiv
    (ch07_primrec_ratRepSub
      (ch07_primrec_ratRepMul (primrec_step6SStarRep p q)
        (Primrec.const (ratToRatRep (((p : ℚ) + (q : ℚ)) / 2))))
      (ch07_primrec_ratRepAdd (primrec_step6CMRep p q) (Primrec.const (false, 1, 1))))
    (Primrec.const (false, 2, 1))

private lemma primrec_step6SYesRep (p q : ℕ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6SYesRep p q z.1.1 z.1.2 z.2) := by
  unfold step6SYesRep
  exact ch07_primrec_ratRepDiv
    (ch07_primrec_ratRepSub
      (ch07_primrec_ratRepAdd (primrec_step6CMRep p q) (Primrec.const (false, 1, 1)))
      (primrec_step6RYesRep p q))
    (Primrec.const (ratToRatRep (step6GapDen p q)))

private lemma primrec_step6TVal (p q d : ℕ) (err : ℚ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6TVal p q d err z.1.1) := by
  unfold step6TVal; dsimp only
  have zc0 : Primrec (fun z : (RatRep × RatRep) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have hg := ch07_primrec_ratRepDiv
    (ch07_primrec_ratRepMul (ch07_primrec_ratRepMul (Primrec.const (false, 7, 16)) zc0)
      (Primrec.const (false, d, 1)))
    (Primrec.const (ratToRatRep (step6GapDen p q)))
  have htr := ch07_primrec_ratRepDiv (Primrec.const (ratToRatRep (2 * err + 5))) hg
  have htrd := Primrec.snd.comp (Primrec.snd.comp htr)
  exact Primrec.succ.comp (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp htr))
    (Primrec.ite (Primrec.eq.comp htrd (Primrec.const 0)) (Primrec.const 1) htrd))

private lemma primrec_step6MScale (p q d : ℕ) (err : ℚ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6MScale p q d err z.1.1 z.1.2 z.2) := by
  unfold step6MScale
  exact Primrec.nat_mul.comp (primrec_step6TVal p q d err) (primrec_step6LNat p q)

private lemma primrec_step6KVal (p q d : ℕ) (err : ℚ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6KVal p q d err z.1.1 z.1.2 z.2) := by
  unfold step6KVal; dsimp only
  have hck := primrec_step6CKRep p q
  exact primrec_ceilPow2Root.comp (Primrec.pair (Primrec.pair
    (Primrec.fst.comp (Primrec.snd.comp hck)) (Primrec.snd.comp (Primrec.snd.comp hck)))
    (primrec_step6MScale p q d err))

private lemma primrec_step6M1Val (p q d : ℕ) (err : ℚ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6M1Val p q d err z.1.1 z.1.2 z.2) := by
  unfold step6M1Val; dsimp only
  have hcm := primrec_step6CMRep p q
  exact primrec_ceilPow2Root.comp (Primrec.pair (Primrec.pair
    (Primrec.fst.comp (Primrec.snd.comp hcm)) (Primrec.snd.comp (Primrec.snd.comp hcm)))
    (primrec_step6MScale p q d err))

private lemma primrec_step6YBdRep (p q d : ℕ) (err : ℚ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6YBdRep p q d err z.1.1 z.1.2 z.2) := by
  unfold step6YBdRep
  have hmRep := Primrec.pair (Primrec.const false)
    (Primrec.pair (primrec_step6MScale p q d err) (Primrec.const 1))
  exact ch07_primrec_ratRepAdd
    (ch07_primrec_ratRepMul
      (ch07_primrec_ratRepSub
        (ch07_primrec_ratRepAdd
          (ch07_primrec_ratRepAdd (primrec_step6CKRep p q) (primrec_step6CMRep p q))
          (Primrec.const (false, 1, 1)))
        (ch07_primrec_ratRepMul (Primrec.const (false, d, 1)) (primrec_step6SYesRep p q)))
      hmRep)
    (Primrec.const (false, 3, 1))

private lemma primrec_step6NBdRep (p q d : ℕ) (err : ℚ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6NBdRep p q d err z.1.1 z.1.2 z.2) := by
  unfold step6NBdRep
  have hmRep := Primrec.pair (Primrec.const false)
    (Primrec.pair (primrec_step6MScale p q d err) (Primrec.const 1))
  exact ch07_primrec_ratRepSub
    (ch07_primrec_ratRepMul
      (ch07_primrec_ratRepSub
        (ch07_primrec_ratRepAdd
          (ch07_primrec_ratRepAdd (primrec_step6CKRep p q) (primrec_step6CMRep p q))
          (Primrec.const (false, 1, 1)))
        (ch07_primrec_ratRepMul (Primrec.const (false, d, 1)) (primrec_step6SStarRep p q)))
      hmRep)
    (Primrec.const (false, 2, 1))

lemma primrec_step6_params (p q d : ℕ) (err : ℚ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6P0Rep p q z.1.1 z.1.2 z.2) ∧
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6LNat p q z.1.1 z.1.2 z.2) ∧
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6TVal p q d err z.1.1) ∧
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6KVal p q d err z.1.1 z.1.2 z.2) ∧
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6M1Val p q d err z.1.1 z.1.2 z.2) ∧
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6CutRep p q d err z.1.1 z.1.2 z.2) := by
  have hcut : Primrec (fun z : (RatRep × RatRep) × ℕ => step6CutRep p q d err z.1.1 z.1.2 z.2) := by
    unfold step6CutRep
    exact ch07_primrec_ratRepDiv
      (ch07_primrec_ratRepAdd (primrec_step6YBdRep p q d err) (primrec_step6NBdRep p q d err))
      (Primrec.const (false, 2, 1))
  exact ⟨primrec_step6P0Rep p q, primrec_step6LNat p q, primrec_step6TVal p q d err,
    primrec_step6KVal p q d err, primrec_step6M1Val p q d err, hcut⟩

lemma rat_ceil_gt (r : ℚ) (hr : 0 < r) : r < ((r.num.natAbs / r.den + 1 : ℕ) : ℚ) := by
  have hnum : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    have hnat : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr.le)
    rw [← Int.cast_natCast, hnat]
  have hq_eq : r = (r.num.natAbs : ℚ) / (r.den : ℚ) := by rw [hnum, Rat.num_div_den]
  have hdiv_lt : r.num.natAbs < (r.num.natAbs / r.den + 1) * r.den := by
    have hdm := Nat.div_add_mod r.num.natAbs r.den; have hmod := Nat.mod_lt r.num.natAbs r.den_pos
    nlinarith
  rw [hq_eq, div_lt_iff₀ (Nat.cast_pos.mpr r.den_pos)]
  exact_mod_cast hdiv_lt

lemma rat_common_denom_3 (L D H : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) :
    ∃ (p q d : ℕ) (Δ0 : ℚ), 0 < d ∧ d < p ∧ p < q ∧ q < 2 * p ∧ 0 < Δ0 ∧
      L = (p : ℚ) * Δ0 ∧ H = (q : ℚ) * Δ0 ∧ D = (d : ℚ) * Δ0 := by
  let denCom := L.den * H.den * D.den
  have hden_pos : 0 < denCom := Nat.mul_pos (Nat.mul_pos L.den_pos H.den_pos) D.den_pos
  let Δ0 : ℚ := 1 / (denCom : ℚ)
  let p := L.num.natAbs * H.den * D.den
  let q := H.num.natAbs * L.den * D.den
  let d := D.num.natAbs * L.den * H.den
  have hL0 : 0 < L := lt_trans hD0 hDL
  have hH0 : 0 < H := lt_trans hL0 hLH
  have hLd : (L.den : ℚ) ≠ 0 := by exact_mod_cast L.den_pos.ne'
  have hHd : (H.den : ℚ) ≠ 0 := by exact_mod_cast H.den_pos.ne'
  have hDd : (D.den : ℚ) ≠ 0 := by exact_mod_cast D.den_pos.ne'
  have hL_eq : L = (p : ℚ) * Δ0 := by
    have hn : (L.num.natAbs : ℚ) = L.num := by
      have hnat : (L.num.natAbs : ℤ) = L.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hL0.le)
      rw [← Int.cast_natCast, hnat]
    dsimp [p, Δ0, denCom]; push_cast; rw [hn, ← Rat.num_div_den L]; field [hLd, hHd, hDd]
  have hH_eq : H = (q : ℚ) * Δ0 := by
    have hn : (H.num.natAbs : ℚ) = H.num := by
      have hnat : (H.num.natAbs : ℤ) = H.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hH0.le)
      rw [← Int.cast_natCast, hnat]
    dsimp [q, Δ0, denCom]; push_cast; rw [hn, ← Rat.num_div_den H]; field [hLd, hHd, hDd]
  have hD_eq : D = (d : ℚ) * Δ0 := by
    have hn : (D.num.natAbs : ℚ) = D.num := by
      have hnat : (D.num.natAbs : ℤ) = D.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hD0.le)
      rw [← Int.cast_natCast, hnat]
    dsimp [d, Δ0, denCom]; push_cast; rw [hn, ← Rat.num_div_den D]; field [hLd, hHd, hDd]
  have hΔ0 : 0 < Δ0 := by positivity
  refine ⟨p, q, d, Δ0, ?_, ?_, ?_, ?_, hΔ0, hL_eq, hH_eq, hD_eq⟩
  · exact_mod_cast (show (0 : ℚ) < (d : ℚ) by nlinarith)
  · exact_mod_cast (show (d : ℚ) < (p : ℚ) by nlinarith)
  · exact_mod_cast (show (p : ℚ) < (q : ℚ) by nlinarith)
  · exact_mod_cast (show (q : ℚ) < 2 * (p : ℚ) by nlinarith)

/-- Step 6 YES-vs-NO gap theorem conditional on `(hS : BCVIIPromise C)` and
    `(hSrc : Step2ConvexSource C hS)`: constructs explicit two-scale metric tables
    `Tplus e ∈ M_{L,H}^{metr}` and input cutpoints `cut e` achieving
    `R_J^NO - R_J^YES ≥ t(e) * ((7/16) * c₀(e) * d / (p + (q - p) * d₀)) - 5 > 2 * err`. -/
private lemma step6_global_params (p q : ℕ) (hp_pos : 0 < p) (hpq : p < q) (hq2p : q < 2 * p) :
    0 < step6Eta p q ∧ step6Eta p q < 1 / 4 ∧ 0 < step6D19 p q ∧ 11 < step6Q19 p q ∧
      0 < step6Q19 p q ∧ 0 < step6EpsGap p q ∧ 0 < step6SlopeDen p q := by
  let d0 : ℚ := 1 / 10
  let η : ℚ := step6Eta p q
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos
  have hqpQ : (0 : ℚ) < (q : ℚ) - (p : ℚ) := by
    have : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq; linarith
  have h2pqQ : (0 : ℚ) < 2 * (p : ℚ) - (q : ℚ) := by
    have : (q : ℚ) < 2 * (p : ℚ) := by exact_mod_cast hq2p; linarith
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos h2pqQ (by positivity))
  have hη_lt : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_ratioQ : 1 < (1 - η) * ((p : ℚ) + ((q : ℚ) - (p : ℚ)) * d0) /
      ((1 + (1 - η) * d0) * ((q : ℚ) - (p : ℚ))) := by
    have h1m_pos : 0 < 1 - η := by linarith
    have hd0_pos : (0 : ℚ) < d0 := by norm_num
    rw [one_lt_div (by positivity)]
    have hηp : η * (p : ℚ) ≤ (2 * (p : ℚ) - (q : ℚ)) / 4 := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 8 : ℚ)
        ((2 * (p : ℚ) - (q : ℚ)) / (4 * (p : ℚ)))) hpQ.le
      have heq : (2 * (p : ℚ) - (q : ℚ)) / (4 * (p : ℚ)) * (p : ℚ) =
          (2 * (p : ℚ) - (q : ℚ)) / 4 := by field [hpQ.ne']
      linarith
    nlinarith
  have hd19_pos : 0 < step6D19 p q := by dsimp [step6D19]; linarith
  have hq19_gt : 11 < step6Q19 p q := by
    have h1 : step6D19 p q < 1 / 10 := by dsimp [step6D19]; nlinarith [hη_pos]
    have h2 : (10 : ℚ) < 1 / step6D19 p q := by rw [lt_div_iff₀ hd19_pos]; nlinarith
    dsimp [step6Q19]; linarith
  have hq19_pos : 0 < step6Q19 p q := by linarith
  have heps_pos : 0 < step6EpsGap p q := by
    dsimp [step6EpsGap, step6Target, step6GapDen, step6D19]
    have hden1 : 0 < (p : ℚ) + ((q : ℚ) - (p : ℚ)) * (1 / 10) := by positivity
    have hden2 : 0 < 1 + (1 - step6Eta p q) * (1 / 10) := by
      have : 0 < 1 - step6Eta p q := by linarith
      positivity
    rw [sub_pos, div_lt_div_iff₀ hden1 hden2]
    have h1 := (one_lt_div (by positivity : 0 < (1 + (1 - η) * d0) * ((q : ℚ) - (p : ℚ)))).mp
      hη_ratioQ
    dsimp [η, d0] at h1; linarith
  have hslopeden_pos : 0 < step6SlopeDen p q := by
    dsimp [step6SlopeDen, step6GapDen]; positivity
  exact ⟨hη_pos, hη_lt, hd19_pos, hq19_gt, hq19_pos, heps_pos, hslopeden_pos⟩

private lemma step6_per_e_rat_setup (p q : ℕ) (c0 ovh : ℚ) (e : ℕ)
    (hovh_nn : 0 ≤ ovh) (hq19_gt : 11 < step6Q19 p q) (hq19_pos : 0 < step6Q19 p q) :
    let c0r := ratToRatRep c0
    let ovhr := ratToRatRep ovh
    let B1 : ℚ := step6Target p q * (1 + ovh) / step6EpsGap p q + 1
    let B2 : ℚ := (1 + (7 / 16 : ℚ) * c0) / step6SlopeDen p q + 1
    let P0 : ℚ := ratRepToRat (step6P0Rep p q c0r ovhr e)
    let L_nat : ℕ := step6LNat p q c0r ovhr e
    let r_effQ : ℚ := (1 + (7 / 16 : ℚ) * c0) / (L_nat : ℚ)
    let r_yesQ : ℚ := 1 / (L_nat : ℚ)
    let s_bitQ : ℚ := (P0 - 1) / ((1 / 10 : ℚ) * (L_nat : ℚ)) * (1 + c0 / 2)
    let S_starQ : ℚ := s_bitQ / ((q : ℚ) - (p : ℚ))
    let c_MQ : ℚ := S_starQ * step6GapDen p q - (1 - r_effQ)
    let c_KQ : ℚ := (S_starQ * (((p : ℚ) + (q : ℚ)) / 2) - (c_MQ + 1)) / 2
    let S_yesQ : ℚ := (c_MQ + 1 - r_yesQ) / step6GapDen p q
    2 ≤ P0 ∧ B1 ≤ P0 ∧ B2 ≤ P0 ∧ 0 < L_nat ∧
      (L_nat : ℚ) = step6Q19 p q * (P0 + ovh) ∧
      (P0 : ℝ) + (ovh : ℝ) ≤ (L_nat : ℝ) ∧
      ratRepToRat (step6REffRep p q c0r ovhr e) = r_effQ ∧
      ratRepToRat (step6RYesRep p q c0r ovhr e) = r_yesQ ∧
      ratRepToRat (step6SBitRep p q c0r ovhr e) = s_bitQ ∧
      ratRepToRat (step6SStarRep p q c0r ovhr e) = S_starQ ∧
      ratRepToRat (step6CMRep p q c0r ovhr e) = c_MQ ∧
      ratRepToRat (step6CKRep p q c0r ovhr e) = c_KQ ∧
      ratRepToRat (step6SYesRep p q c0r ovhr e) = S_yesQ := by
  intro c0r ovhr B1 B2 P0 L_nat r_effQ r_yesQ s_bitQ S_starQ c_MQ c_KQ S_yesQ
  let P0_min : ℚ := max 2 (max B1 B2)
  have hB1_eq : ratRepToRat (step6B1Rep p q ovhr) = B1 := by
    dsimp [step6B1Rep, B1, ovhr]
    rw [ratRepToRat_add, ratRepToRat_div, ratRepToRat_mul, ratRepToRat_add,
      ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
    simp [ratRepToRat]
  have hB2_eq : ratRepToRat (step6B2Rep p q c0r) = B2 := by
    dsimp [step6B2Rep, B2, c0r]
    rw [ratRepToRat_add, ratRepToRat_div, ratRepToRat_add, ratRepToRat_mul,
      ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
    simp [ratRepToRat]
  have hP0min_eq : ratRepToRat (step6P0MinRep p q c0r ovhr) = P0_min := by
    dsimp [step6P0MinRep, P0_min]
    have h12 : ratRepToRat (if ratRepLe (step6B1Rep p q ovhr) (step6B2Rep p q c0r) = true
        then step6B2Rep p q c0r else step6B1Rep p q ovhr) = max B1 B2 := by
      split_ifs with h
      · rw [ratRepLe_iff, hB1_eq, hB2_eq] at h; rw [hB2_eq, max_eq_right h]
      · have hlt : B2 < B1 := lt_of_not_ge (fun hle =>
          h (by rw [ratRepLe_iff, hB1_eq, hB2_eq]; exact hle))
        rw [hB1_eq, max_eq_left hlt.le]
    split_ifs with h2
    · rw [ratRepLe_iff, h12] at h2
      rw [h12, max_eq_right (by simpa [ratRepToRat] using h2 : (2 : ℚ) ≤ max B1 B2)]
    · have hlt : max B1 B2 < 2 := lt_of_not_ge (fun hle =>
        h2 (by rw [ratRepLe_iff, h12]; simpa [ratRepToRat] using hle))
      rw [max_eq_left hlt.le]; simp [ratRepToRat]
  let req : ℚ := P0_min + ovh + (e : ℚ)
  have hreq_pos : 0 < req := by
    dsimp [req, P0_min]; linarith [le_max_left (2 : ℚ) (max B1 B2), hovh_nn]
  let reqRep := ratRepAdd (ratRepAdd (step6P0MinRep p q c0r ovhr) ovhr) (false, e, 1)
  have hreqRep_id : reqRep = ratToRatRep req := by
    have hreq_eq : ratRepToRat reqRep = req := by
      dsimp [reqRep, req, ovhr]; rw [ratRepToRat_add, ratRepToRat_add, hP0min_eq,
        ratRepToRat_ratToRatRep]; simp [ratRepToRat]
    rw [← hreq_eq]
    exact (ratToRatRep_ratRepToRat_of_canonical reqRep (ratRepCanonical_add _ _)).symm
  have hkmul_eq : step6KMul p q c0r ovhr e = req.num.natAbs / req.den + 1 := by
    change reqRep.2.1 / (if reqRep.2.2 = 0 then 1 else reqRep.2.2) + 1 = _
    rw [hreqRep_id]; simp [ratToRatRep]
  let kMul := step6KMul p q c0r ovhr e
  have hkMul_gt : req < (kMul : ℚ) := by rw [hkmul_eq]; exact rat_ceil_gt req hreq_pos
  have hkMul_pos : 0 < kMul := by dsimp [kMul]; rw [hkmul_eq]; exact Nat.succ_pos _
  have hP0_eq : P0 = (kMul : ℚ) * ((step6Q19 p q).den : ℚ) - ovh := by
    dsimp [P0, step6P0Rep, kMul, ovhr]
    rw [ratRepToRat_sub, ratRepToRat_ratToRatRep]; simp [ratRepToRat]
  have hP0_ge : P0_min ≤ P0 := by
    have hk1 : (kMul : ℚ) ≤ (kMul : ℚ) * ((step6Q19 p q).den : ℚ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (step6Q19 p q).den_pos)
    linarith [hkMul_gt]
  have hP0_ge2 : 2 ≤ P0 := le_trans (le_max_left _ _) hP0_ge
  have hP0_geB1 : B1 ≤ P0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP0_ge
  have hP0_geB2 : B2 ≤ P0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hP0_ge
  have hLnat_pos : 0 < L_nat := by
    dsimp [L_nat, step6LNat]
    exact Nat.mul_pos hkMul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq19_pos).ne')
  have hLnat_eq : (L_nat : ℚ) = step6Q19 p q * (P0 + ovh) := by
    dsimp [L_nat, step6LNat]
    have hn : ((step6Q19 p q).num.natAbs : ℚ) = (step6Q19 p q).num := by
      have hnat : ((step6Q19 p q).num.natAbs : ℤ) = (step6Q19 p q).num :=
        Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq19_pos.le)
      rw [← Int.cast_natCast, hnat]
    have hq_eq : step6Q19 p q = ((step6Q19 p q).num.natAbs : ℚ) / ((step6Q19 p q).den : ℚ) := by
      rw [hn, Rat.num_div_den]
    have hden_ne : ((step6Q19 p q).den : ℚ) ≠ 0 := by exact_mod_cast (step6Q19 p q).den_pos.ne'
    rw [hP0_eq, Nat.cast_mul, hq_eq]; field [hden_ne]
  have hLnat_ge_P0 : (P0 : ℝ) + (ovh : ℝ) ≤ (L_nat : ℝ) := by
    have h1 : P0 + ovh ≤ (L_nat : ℚ) := by
      rw [hLnat_eq]; nlinarith [hq19_gt, show 0 ≤ P0 + ovh by linarith [hovh_nn]]
    exact_mod_cast h1
  have hr_eff_eq : ratRepToRat (step6REffRep p q c0r ovhr e) = r_effQ := by
    dsimp [step6REffRep, r_effQ, c0r, ovhr]; rw [ratRepToRat_div, ratRepToRat_add,
      ratRepToRat_mul, ratRepToRat_ratToRatRep]; simp [ratRepToRat, L_nat]
  have hr_yes_eq : ratRepToRat (step6RYesRep p q c0r ovhr e) = r_yesQ := by
    dsimp [step6RYesRep, r_yesQ, c0r, ovhr]; rw [ratRepToRat_div]
    simp [ratRepToRat, L_nat]
  have hs_bit_eq : ratRepToRat (step6SBitRep p q c0r ovhr e) = s_bitQ := by
    dsimp [step6SBitRep, s_bitQ, c0r, ovhr]; rw [ratRepToRat_mul, ratRepToRat_div,
      ratRepToRat_sub, ratRepToRat_mul, ratRepToRat_add, ratRepToRat_div,
      ratRepToRat_ratToRatRep]
    simp [ratRepToRat, P0, L_nat]
  have hS_star_eq : ratRepToRat (step6SStarRep p q c0r ovhr e) = S_starQ := by
    dsimp [step6SStarRep, S_starQ]; rw [ratRepToRat_div, hs_bit_eq, ratRepToRat_ratToRatRep]
  have hcM_eq : ratRepToRat (step6CMRep p q c0r ovhr e) = c_MQ := by
    dsimp [step6CMRep, c_MQ]; rw [ratRepToRat_sub, ratRepToRat_mul, ratRepToRat_sub, hS_star_eq,
      hr_eff_eq, ratRepToRat_ratToRatRep]; simp [ratRepToRat]
  have hcK_eq : ratRepToRat (step6CKRep p q c0r ovhr e) = c_KQ := by
    dsimp [step6CKRep, c_KQ]; rw [ratRepToRat_div, ratRepToRat_sub, ratRepToRat_mul,
      ratRepToRat_add, hS_star_eq, hcM_eq, ratRepToRat_ratToRatRep]; simp [ratRepToRat]
  have hS_yes_eq : ratRepToRat (step6SYesRep p q c0r ovhr e) = S_yesQ := by
    dsimp [step6SYesRep, S_yesQ]; rw [ratRepToRat_div, ratRepToRat_sub, ratRepToRat_add,
      hcM_eq, hr_yes_eq, ratRepToRat_ratToRatRep]; simp [ratRepToRat]
  exact ⟨hP0_ge2, hP0_geB1, hP0_geB2, hLnat_pos, hLnat_eq, hLnat_ge_P0,
    hr_eff_eq, hr_yes_eq, hs_bit_eq, hS_star_eq, hcM_eq, hcK_eq, hS_yes_eq⟩

private lemma step6_per_e_slope_conds (p q : ℕ) (c0 ovh P0 : ℚ) (L_nat : ℕ)
    (hp_pos : 0 < p) (hpq : p < q) (hq2p : q < 2 * p)
    (hc0_pos : 0 < c0) (hovh_nn : 0 ≤ ovh)
    (hη_lt : step6Eta p q < 1 / 4) (hq19_pos : 0 < step6Q19 p q)
    (heps_pos : 0 < step6EpsGap p q) (hslopeden_pos : 0 < step6SlopeDen p q)
    (hP0_ge2 : 2 ≤ P0)
    (hP0_geB1 : step6Target p q * (1 + ovh) / step6EpsGap p q + 1 ≤ P0)
    (hP0_geB2 : (1 + (7 / 16 : ℚ) * c0) / step6SlopeDen p q + 1 ≤ P0)
    (hLnat_pos : 0 < L_nat) (hLnat_eq : (L_nat : ℚ) = step6Q19 p q * (P0 + ovh)) :
    let r_effQ : ℚ := (1 + (7 / 16 : ℚ) * c0) / (L_nat : ℚ)
    let s_bitQ : ℚ := (P0 - 1) / ((1 / 10 : ℚ) * (L_nat : ℚ)) * (1 + c0 / 2)
    let S_starQ : ℚ := s_bitQ / ((q : ℚ) - (p : ℚ))
    let c_MQ : ℚ := S_starQ * step6GapDen p q - (1 - r_effQ)
    let c_KQ : ℚ := (S_starQ * (((p : ℚ) + (q : ℚ)) / 2) - (c_MQ + 1)) / 2
    0 < c_MQ ∧ 0 < c_KQ ∧
      (c_KQ : ℝ) + (c_MQ : ℝ) + 1 < (S_starQ : ℝ) * (((p : ℝ) + (q : ℝ)) / 2) ∧
      (c_KQ : ℝ) + (c_MQ : ℝ) + 1 < (S_starQ : ℝ) * (q : ℝ) := by
  intro r_effQ s_bitQ S_starQ c_MQ c_KQ
  let r_yesQ : ℚ := 1 / (L_nat : ℚ)
  let d0 : ℚ := 1 / 10
  have hs3 := step3_parameter_consistency p q hp_pos hpq hq2p
  have hqpQ : (0 : ℚ) < (q : ℚ) - (p : ℚ) := by
    have : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq; linarith
  have hLnat_posR : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr hLnat_pos
  have hP0_gt1R : (1 : ℝ) < (P0 : ℝ) := by exact_mod_cast (by linarith [hP0_ge2] : 1 < P0)
  have hqpR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by exact_mod_cast hqpQ
  have hd0R : (0 : ℝ) < (d0 : ℝ) := by norm_num
  have hry0R : 0 ≤ (r_yesQ : ℝ) := by dsimp [r_yesQ]; positivity
  have hry_ltR : (r_yesQ : ℝ) < (r_effQ : ℝ) := by
    dsimp [r_yesQ, r_effQ]; push_cast; rw [div_lt_div_iff_of_pos_right hLnat_posR]
    have : (0 : ℝ) < (c0 : ℝ) := Rat.cast_pos.mpr hc0_pos; linarith
  have hs_posR : 0 < (s_bitQ : ℝ) := by
    dsimp [s_bitQ]; push_cast
    have h2 : 0 < 1 + (c0 : ℝ) / 2 := by
      have : (0 : ℝ) < (c0 : ℝ) := Rat.cast_pos.mpr hc0_pos; linarith
    have h1 : 0 < (P0 : ℝ) - 1 := sub_pos.mpr hP0_gt1R
    positivity
  have hcM1_cond : 1 < (S_starQ : ℝ) * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) := by
    have hden_posR : 0 < (p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ) := by positivity
    have hmul_c0 : (1 : ℝ) ≤ 1 + (c0 : ℝ) / 2 := by
      have : (0 : ℝ) < (c0 : ℝ) := Rat.cast_pos.mpr hc0_pos; linarith
    have htarget_eq : (step6Target p q : ℝ) = 1 / ((d0 : ℝ) * (step6Q19 p q : ℝ)) := by
      dsimp [step6Target, step6Q19, step6D19, d0]; push_cast
      have h1m : 0 < 1 - (step6Eta p q : ℝ) := by
        have : (step6Eta p q : ℝ) < 1 / 4 := by exact_mod_cast hη_lt; linarith
      field [h1m.ne']
    have hepsR : (0 : ℝ) < (step6EpsGap p q : ℝ) := Rat.cast_pos.mpr heps_pos
    have hB1R : (step6Target p q : ℝ) * (1 + (ovh : ℝ)) / (step6EpsGap p q : ℝ) + 1 ≤
        (P0 : ℝ) := by exact_mod_cast hP0_geB1
    have hclean : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) *
        ((P0 : ℝ) + (ovh : ℝ)) < (step6Target p q : ℝ) * ((P0 : ℝ) - 1) := by
      have heps_P0 : (step6Target p q : ℝ) < (step6EpsGap p q : ℝ) * (P0 : ℝ) := by
        have h1 := (div_le_iff₀ hepsR).mp (by linarith [hB1R])
        have : (0 : ℝ) ≤ (ovh : ℝ) := Rat.cast_nonneg.mpr hovh_nn
        nlinarith
      have heq_eps : (step6EpsGap p q : ℝ) = (step6Target p q : ℝ) -
          ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) := by
        dsimp [step6EpsGap, step6GapDen, d0]; push_cast; rfl
      have : (0 : ℝ) ≤ (ovh : ℝ) := Rat.cast_nonneg.mpr hovh_nn
      nlinarith
    have hq19_posR : (0 : ℝ) < (step6Q19 p q : ℝ) := Rat.cast_pos.mpr hq19_pos
    have hLnat_posR' : (L_nat : ℝ) = (step6Q19 p q : ℝ) *
        ((P0 : ℝ) + (ovh : ℝ)) := by exact_mod_cast hLnat_eq
    rw [htarget_eq] at hclean
    have hmain : (L_nat : ℝ) * (((q : ℝ) - (p : ℝ)) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) < ((P0 : ℝ) - 1) / (d0 : ℝ) := by
      calc (L_nat : ℝ) * (((q : ℝ) - (p : ℝ)) /
              ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)))
            = ((d0 : ℝ) * (step6Q19 p q : ℝ)) * (((q : ℝ) - (p : ℝ)) /
                ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) *
                ((P0 : ℝ) + (ovh : ℝ)) / (d0 : ℝ)) := by
              rw [hLnat_posR']; field [hd0R.ne', hq19_posR.ne', hden_posR.ne']
        _ < ((d0 : ℝ) * (step6Q19 p q : ℝ)) *
              ((1 / ((d0 : ℝ) * (step6Q19 p q : ℝ)) * ((P0 : ℝ) - 1)) / (d0 : ℝ)) :=
            mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hclean hd0R) (mul_pos hd0R hq19_posR)
        _ = ((P0 : ℝ) - 1) / (d0 : ℝ) := by field [hd0R.ne', hq19_posR.ne']
    have hs_gt : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) <
        (s_bitQ : ℝ) := by
      have hsbit_gt : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) <
          (P0 - 1 : ℝ) / ((d0 : ℝ) * (L_nat : ℝ)) := by
        rw [lt_div_iff₀ (mul_pos hd0R hLnat_posR)]
        calc ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) *
                ((d0 : ℝ) * (L_nat : ℝ))
              = (d0 : ℝ) * ((L_nat : ℝ) * (((q : ℝ) - (p : ℝ)) /
                  ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)))) := by ring
          _ < (d0 : ℝ) * (((P0 : ℝ) - 1) / (d0 : ℝ)) := mul_lt_mul_of_pos_left hmain hd0R
          _ = (P0 : ℝ) - 1 := by field [hd0R.ne']
      dsimp [s_bitQ]; push_cast
      have h1 := le_mul_of_one_le_right (by positivity :
        0 ≤ (P0 - 1 : ℝ) / ((d0 : ℝ) * (L_nat : ℝ))) hmul_c0
      linarith
    dsimp [S_starQ]; push_cast
    calc (1 : ℝ) = (((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) / ((q : ℝ) - (p : ℝ))) *
            (((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) := by
          field [hden_posR.ne', hqpR.ne']
      _ < (((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) / ((q : ℝ) - (p : ℝ))) * (s_bitQ : ℝ) :=
          mul_lt_mul_of_pos_left hs_gt (div_pos hden_posR hqpR)
      _ = (s_bitQ : ℝ) / ((q : ℝ) - (p : ℝ)) * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) := by
          ring
  have hmid1_cond : (r_effQ : ℝ) < (1 / 2 - (d0 : ℝ)) * (s_bitQ : ℝ) := by
    have hB2R : (1 + (7 / 16 : ℝ) * (c0 : ℝ)) / (step6SlopeDen p q : ℝ) + 1 ≤
        (P0 : ℝ) := by exact_mod_cast hP0_geB2
    have hsdR : (0 : ℝ) < (step6SlopeDen p q : ℝ) := Rat.cast_pos.mpr hslopeden_pos
    have h1 : 1 + (7 / 16 : ℝ) * (c0 : ℝ) <
        (step6SlopeDen p q : ℝ) * ((P0 : ℝ) - 1) :=
      lt_of_le_of_lt ((div_le_iff₀ hsdR).mp (by linarith)) (by nlinarith)
    have hratio_lt : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) <
        1 / (d0 : ℝ) := by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      rw [div_lt_div_iff₀ (by positivity) hd0R]; linarith
    have h12d0 : 0 < 1 / 2 - (d0 : ℝ) := by dsimp [d0]; norm_num
    have h2 : (step6SlopeDen p q : ℝ) * ((P0 : ℝ) - 1) <
        (1 / 2 - (d0 : ℝ)) * (((P0 : ℝ) - 1) / (d0 : ℝ)) := by
      have hsd_eq : (step6SlopeDen p q : ℝ) = (1 / 2 - (d0 : ℝ)) *
          (((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) := by
        dsimp [step6SlopeDen, step6GapDen, d0]; push_cast; rfl
      rw [hsd_eq]
      calc _ = (1 / 2 - (d0 : ℝ)) * ((P0 : ℝ) - 1) *
                (((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) := by ring
        _ < (1 / 2 - (d0 : ℝ)) * ((P0 : ℝ) - 1) * (1 / (d0 : ℝ)) :=
            mul_lt_mul_of_pos_left hratio_lt (mul_pos h12d0 (sub_pos.mpr hP0_gt1R))
        _ = _ := by ring
    have hmc : 1 ≤ 1 + (c0 : ℝ) / 2 := by
      have : (0 : ℝ) < (c0 : ℝ) := Rat.cast_pos.mpr hc0_pos; linarith
    have h3 : 1 + (7 / 16 : ℝ) * (c0 : ℝ) <
        (1 / 2 - (d0 : ℝ)) * (((P0 : ℝ) - 1) / (d0 : ℝ) * (1 + (c0 : ℝ) / 2)) := by
      have hle := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity :
        0 ≤ ((P0 : ℝ) - 1) / (d0 : ℝ)) hmc) h12d0.le
      linarith
    dsimp [r_effQ, s_bitQ]; push_cast
    calc (1 + (7 / 16 : ℝ) * (c0 : ℝ)) / (L_nat : ℝ)
          < (1 / 2 - (d0 : ℝ)) * (((P0 : ℝ) - 1) / (d0 : ℝ) *
              (1 + (c0 : ℝ) / 2)) / (L_nat : ℝ) :=
            div_lt_div_of_pos_right h3 hLnat_posR
      _ = (1 / 2 - (d0 : ℝ)) * ((P0 - 1 : ℝ) / ((d0 : ℝ) * (L_nat : ℝ)) *
            (1 + (c0 : ℝ) / 2)) := by ring
  obtain ⟨hcMQ_posR, _, hcKQ_posR, hmid_gtR, hq_gtR, _, _⟩ :=
    hs3.2.1 (r_effQ : ℝ) (r_yesQ : ℝ) (s_bitQ : ℝ) hry0R hry_ltR hs_posR hcM1_cond hmid1_cond
  exact ⟨by exact_mod_cast hcMQ_posR, by exact_mod_cast hcKQ_posR, hmid_gtR, hq_gtR⟩

private lemma step6_per_e_yes_case (C : ComputableModel)
    (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS)
    (L D H : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (p q d : ℕ) (Δ0 : ℚ) (hp_pos : 0 < p) (hpq : p < q) (hΔ0 : 0 < Δ0)
    (hL_eq : L = (p : ℚ) * Δ0) (hH_eq : H = (q : ℚ) * Δ0) (hD_eq : D = (d : ℚ) * Δ0)
    (e : ℕ) (P0 : ℚ) (L_nat t K M1 : ℕ) (c_KQ c_MQ S_yesQ : ℚ)
    (hP0_ge2 : 2 ≤ P0) (hLnat_pos : 0 < L_nat) (ht_pos : 0 < t) (hK : 0 < K) (hM1 : 0 < M1)
    (hSyes_def : (S_yesQ : ℝ) = ((c_MQ : ℝ) + 1 - 1 / (L_nat : ℝ)) /
      ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ)))
    (hK_le : (K : ℝ) ≤ 2 ^ ((c_KQ : ℝ) * ((t * L_nat : ℕ) : ℝ)) * 2)
    (hM1_le : (M1 : ℝ) ≤ 2 ^ ((c_MQ : ℝ) * ((t * L_nat : ℕ) : ℝ)) * 2) :
    let Tpe := buildTwoScaleMetric
      (hSrc.srcTable P0 L_nat t e) (hSrc.srcTable_bin P0 L_nat t e)
      L H (lt_trans hD0 hDL) hLH hH2L.le hH1 K M1 hK hM1
    C.Halts e →
    R_J Tpe.toLossTable D hD0.le ≤
      (((c_KQ + c_MQ + 1) - (d : ℚ) * S_yesQ) * ((t * L_nat : ℕ) : ℚ) + 3 : ℝ) := by
  intro _Tpe hHalts
  let m_scale := t * L_nat
  have hLnat_posR : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr hLnat_pos
  have hmscale_posR : (0 : ℝ) < (m_scale : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos ht_pos hLnat_pos)
  have hmscale_eqR : (m_scale : ℝ) = (t : ℝ) * (L_nat : ℝ) := by
    dsimp [m_scale]; push_cast; rfl
  let ρ := hSrc.srcTable P0 L_nat t e
  have hlog_m : log2 (ρ.X : ℝ) = (m_scale : ℝ) := by
    dsimp [ρ]; rw [hSrc.srcTable_X_eq P0 L_nat t e hP0_ge2]
    rw [Nat.cast_pow, Nat.cast_ofNat, log2_pow_eq (by norm_num) (t * L_nat),
      log2_two, mul_one]; rfl
  have hR_yes : R_J ρ (1 / 10 : ℚ) (by norm_num) ≤ (1 / (L_nat : ℝ)) * (m_scale : ℝ) := by
    have hry_mul : (1 / (L_nat : ℝ)) * (m_scale : ℝ) = (t : ℝ) := by
      rw [hmscale_eqR]; field [hLnat_posR.ne']
    rw [hry_mul]
    exact hSrc.yes_rate P0 L_nat t e hP0_ge2 hLnat_pos ht_pos hHalts
  have hs4 := step4_yes_achievability_21_7 ρ (hSrc.srcTable_bin P0 L_nat t e)
    p q hp_pos hpq Δ0 D L H hΔ0 hL_eq hH_eq hD0 hDL hH2L.le hH1 d (1 / 10 : ℚ) hD_eq
    (by norm_num) (by norm_num) K M1 hK hM1 (m_scale : ℝ) (c_KQ : ℝ) (c_MQ : ℝ)
    (1 / (L_nat : ℝ)) hmscale_posR
    (le_trans (hSrc.srcTable_A_le P0 L_nat t e) (Nat.le_mul_of_pos_right ρ.X hM1))
    hlog_m.le hK_le hM1_le hR_yes
  dsimp at hs4
  have hmul := (div_le_iff₀ hmscale_posR).mp hs4
  have hrhs_eq : (((c_KQ : ℝ) + (c_MQ : ℝ) + 1) - (d : ℝ) * (((c_MQ : ℝ) + 1 -
      1 / (L_nat : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ))) +
      3 / (m_scale : ℝ)) * (m_scale : ℝ) =
      (((c_KQ + c_MQ + 1) - (d : ℚ) * S_yesQ) * (m_scale : ℚ) + 3 : ℝ) := by
    rw [← hSyes_def]; push_cast; field [hmscale_posR.ne']
  rw [hrhs_eq] at hmul; exact hmul

private lemma step6_per_e_no_case (C : ComputableModel)
    (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS)
    (L D H : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (p q d : ℕ) (Δ0 : ℚ) (hp_pos : 0 < p) (hpq : p < q) (hΔ0 : 0 < Δ0)
    (hL_eq : L = (p : ℚ) * Δ0) (hH_eq : H = (q : ℚ) * Δ0) (hD_eq : D = (d : ℚ) * Δ0)
    (hq19_gt : 11 < step6Q19 p q)
    (e : ℕ) (P0 : ℚ) (L_nat t K M1 : ℕ) (r_effQ s_bitQ S_starQ c_MQ c_KQ : ℚ)
    (hP0_ge2 : 2 ≤ P0) (hLnat_pos : 0 < L_nat) (ht_pos : 0 < t) (hK : 0 < K) (hM1 : 0 < M1)
    (hLnat_eq : (L_nat : ℚ) = step6Q19 p q * (P0 + hSrc.ovh e))
    (hLnat_ge_P0 : (P0 : ℝ) + (hSrc.ovh e : ℝ) ≤ (L_nat : ℝ))
    (hr_eff_def : r_effQ = (1 + (7 / 16 : ℚ) * hSrc.c0 e) / (L_nat : ℚ))
    (hs_bit_def : s_bitQ = (P0 - 1) / ((1 / 10 : ℚ) * (L_nat : ℚ)) * (1 + hSrc.c0 e / 2))
    (hS_star_def : S_starQ = s_bitQ / ((q : ℚ) - (p : ℚ)))
    (hcM_def : c_MQ = S_starQ * step6GapDen p q - (1 - r_effQ))
    (hcMQ_pos : 0 < c_MQ) (hcKQ_pos : 0 < c_KQ)
    (hmid_gtR : (c_KQ : ℝ) + (c_MQ : ℝ) + 1 < (S_starQ : ℝ) * (((p : ℝ) + (q : ℝ)) / 2))
    (hq_gtR : (c_KQ : ℝ) + (c_MQ : ℝ) + 1 < (S_starQ : ℝ) * (q : ℝ))
    (hK_ge : 2 ^ ((c_KQ : ℝ) * ((t * L_nat : ℕ) : ℝ)) ≤ (K : ℝ))
    (hM1_ge : 2 ^ ((c_MQ : ℝ) * ((t * L_nat : ℕ) : ℝ)) ≤ (M1 : ℝ)) :
    let Tpe := buildTwoScaleMetric
      (hSrc.srcTable P0 L_nat t e) (hSrc.srcTable_bin P0 L_nat t e)
      L H (lt_trans hD0 hDL) hLH hH2L.le hH1 K M1 hK hM1
    ¬ C.Halts e →
    (((c_KQ + c_MQ + 1) - (d : ℚ) * S_starQ) * ((t * L_nat : ℕ) : ℚ) - 2 : ℝ) ≤
      R_J Tpe.toLossTable D hD0.le := by
  intro _Tpe hNoHalts
  let m_scale := t * L_nat
  have hc0_b := hSrc.hc0_bounds e
  have hovh_nn := hSrc.hovh_nn e
  have hLnat_posR : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr hLnat_pos
  have hmscale_posR : (0 : ℝ) < (m_scale : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos ht_pos hLnat_pos)
  have hmscale_eqR : (m_scale : ℝ) = (t : ℝ) * (L_nat : ℝ) := by
    dsimp [m_scale]; push_cast; rfl
  have hP0_gt1R : (1 : ℝ) < (P0 : ℝ) := by exact_mod_cast (by linarith : 1 < P0)
  have hqpR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by
    have : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq; exact_mod_cast sub_pos.mpr this
  have hd0R : (0 : ℝ) < ((1 / 10 : ℚ) : ℝ) := by norm_num
  have hs_posR : 0 < (s_bitQ : ℝ) := by
    rw [hs_bit_def]; push_cast
    have h2 : 0 < 1 + (hSrc.c0 e : ℝ) / 2 := by
      have : (0 : ℝ) < (hSrc.c0 e : ℝ) := Rat.cast_pos.mpr hc0_b.1; linarith
    have h1 : 0 < (P0 : ℝ) - 1 := sub_pos.mpr hP0_gt1R
    positivity
  let ρ := hSrc.srcTable P0 L_nat t e
  have hlog_m : log2 (ρ.X : ℝ) = (m_scale : ℝ) := by
    dsimp [ρ]; rw [hSrc.srcTable_X_eq P0 L_nat t e hP0_ge2]
    rw [Nat.cast_pow, Nat.cast_ofNat, log2_pow_eq (by norm_num) (t * L_nat),
      log2_two, mul_one]; rfl
  obtain ⟨f, hf_nn, hf_conv, hf_d0, hf_x1, hf_quad, hρ_ent⟩ :=
    hSrc.no_convex_entropy P0 L_nat t e hP0_ge2 hLnat_pos ht_pos hLnat_ge_P0 hNoHalts
  have hs2 := (step2_exact_quadratic_identity_21_5 (P0 : ℝ) (1 / 10 : ℝ)
    (hSrc.c0 e : ℝ) 0 (by norm_num)).2.2.2 hP0_gt1R (by norm_num)
    (Rat.cast_nonneg.mpr hc0_b.1.le) (by linarith) (1 / (L_nat : ℝ)) f
    (by positivity) hf_nn hf_conv (by rw [one_div, mul_comm, ← div_eq_mul_inv]; exact hf_d0)
    hf_x1 (fun y hy1 hy2 => by
      have h := hf_quad y hy1 hy2; rw [one_div, mul_comm, ← div_eq_mul_inv]; exact h)
  let r1_tilde : ℝ → ℝ := fun tg => min 1 (f tg)
  have htop_lt1 : (r_effQ : ℝ) + (s_bitQ : ℝ) * ((1 / 10 : ℚ) : ℝ) < 1 := by
    have hc0_le1R : (hSrc.c0 e : ℝ) ≤ 1 := Rat.cast_le.mpr hc0_b.2
    have hq19_ge11 : (11 : ℝ) ≤ (step6Q19 p q : ℝ) := by exact_mod_cast hq19_gt.le
    have hovh_nnR : (0 : ℝ) ≤ (hSrc.ovh e : ℝ) := Rat.cast_nonneg.mpr hovh_nn
    have hL11 : 11 * (P0 : ℝ) ≤ (L_nat : ℝ) := by
      have h1 : (L_nat : ℝ) = (step6Q19 p q : ℝ) *
          ((P0 : ℝ) + (hSrc.ovh e : ℝ)) := by exact_mod_cast hLnat_eq
      nlinarith
    have hnum_le : 1 + (7 / 16 : ℝ) * (hSrc.c0 e : ℝ) +
        ((P0 : ℝ) - 1) * (1 + (hSrc.c0 e : ℝ) / 2) < (L_nat : ℝ) := by nlinarith
    have heq : (r_effQ : ℝ) + (s_bitQ : ℝ) * ((1 / 10 : ℚ) : ℝ) =
        (1 + (7 / 16 : ℝ) * (hSrc.c0 e : ℝ) +
          ((P0 : ℝ) - 1) * (1 + (hSrc.c0 e : ℝ) / 2)) / (L_nat : ℝ) := by
      rw [hr_eff_def, hs_bit_def]; push_cast; field [hd0R.ne', hLnat_posR.ne']
    rw [heq, div_lt_one hLnat_posR]; exact hnum_le
  have hr1_line : ∀ tg, 0 ≤ tg → tg ≤ 1 →
      (r_effQ : ℝ) + (s_bitQ : ℝ) * (((1 / 10 : ℚ) : ℝ) - tg) ≤ r1_tilde tg := by
    intro tg h0 h1
    have hlin_eq : (r_effQ : ℝ) + (s_bitQ : ℝ) * (((1 / 10 : ℚ) : ℝ) - tg) =
        (1 / (L_nat : ℝ)) * step2Linear (P0 : ℝ) (1 / 10 : ℝ) (hSrc.c0 e : ℝ) tg := by
      rw [hr_eff_def, hs_bit_def]; dsimp [step2Linear]; push_cast; field [hLnat_posR.ne']
    exact le_min (by have := hs_posR.le; nlinarith)
      (by rw [hlin_eq]; exact le_trans (le_max_right _ _) (hs2 tg h0 h1))
  have hs5 := step5_phi_positivity_and_ceiling_slack ρ (hSrc.srcTable_bin P0 L_nat t e)
    p q hp_pos hpq Δ0 D L H hΔ0 hL_eq hH_eq hD0 hDL hH2L.le hH1 d (1 / 10 : ℚ) hD_eq
    (by norm_num) (by norm_num) K M1 hK hM1 (m_scale : ℝ) (c_KQ : ℝ) (c_MQ : ℝ) (S_starQ : ℝ)
    (r_effQ : ℝ) (s_bitQ : ℝ) hmscale_posR (Rat.cast_nonneg.mpr hcKQ_pos.le)
    (Rat.cast_nonneg.mpr hcMQ_pos.le)
    (by rw [hS_star_def]; push_cast; field [hqpR.ne'])
    (by rw [hcM_def]; dsimp [step6GapDen]; push_cast; ring)
    hmid_gtR.le hq_gtR.le hlog_m.ge hK_ge hM1_ge r1_tilde
    (fun tg h0 h1 => ⟨le_min (by norm_num) (hf_nn tg h0 h1), min_le_left _ _⟩)
    hr1_line (fun ν hν => by have := hρ_ent ν hν; rwa [← hmscale_eqR] at this)
  dsimp at hs5
  have hmul := (le_div_iff₀ hmscale_posR).mp hs5
  have hlhs_eq : (((c_KQ : ℝ) + (c_MQ : ℝ) + 1) - (d : ℝ) * (S_starQ : ℝ) -
      2 / (m_scale : ℝ)) * (m_scale : ℝ) =
      (((c_KQ + c_MQ + 1) - (d : ℚ) * S_starQ) * (m_scale : ℚ) - 2 : ℝ) := by
    push_cast; field [hmscale_posR.ne']
  rw [hlhs_eq] at hmul; exact hmul

private lemma step6_per_e_spec (C : ComputableModel)
    (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS)
    (L D H err : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (herr : 0 < err) (p q d : ℕ) (Δ0 : ℚ) (hp_pos : 0 < p) (hpq : p < q) (hq2p : q < 2 * p)
    (hΔ0 : 0 < Δ0) (hL_eq : L = (p : ℚ) * Δ0) (hH_eq : H = (q : ℚ) * Δ0)
    (hD_eq : D = (d : ℚ) * Δ0) (hη_lt : step6Eta p q < 1 / 4) (hq19_gt : 11 < step6Q19 p q)
    (hq19_pos : 0 < step6Q19 p q) (heps_pos : 0 < step6EpsGap p q)
    (hslopeden_pos : 0 < step6SlopeDen p q) (e : ℕ) :
    let c0r := ratToRatRep (hSrc.c0 e)
    let ovhr := ratToRatRep (hSrc.ovh e)
    let P0 := ratRepToRat (step6P0Rep p q c0r ovhr e)
    let L_nat := step6LNat p q c0r ovhr e
    let t := step6TVal p q d err c0r
    let K := step6KVal p q d err c0r ovhr e
    let M1 := step6M1Val p q d err c0r ovhr e
    let cut := ratRepToRat (step6CutRep p q d err c0r ovhr e)
    0 < L_nat ∧ 0 < t ∧ 0 < K ∧ 0 < M1 ∧
    ∃ (y_bd n_bd : ℚ),
      cut = (y_bd + n_bd) / 2 ∧
      (t : ℝ) * ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ))) - 5 ≤
        (n_bd : ℝ) - (y_bd : ℝ) ∧
      2 * (err : ℝ) < (n_bd : ℝ) - (y_bd : ℝ) ∧
      ∀ (hK : 0 < K) (hM1 : 0 < M1),
        let Tpe := buildTwoScaleMetric
          (hSrc.srcTable P0 L_nat t e) (hSrc.srcTable_bin P0 L_nat t e)
          L H (lt_trans hD0 hDL) hLH hH2L.le hH1 K M1 hK hM1
        InMetricClassLH L H Tpe ∧
        (C.Halts e → R_J Tpe.toLossTable D hD0.le ≤ (y_bd : ℝ)) ∧
        (¬ C.Halts e → (n_bd : ℝ) ≤ R_J Tpe.toLossTable D hD0.le) := by
  intro c0r ovhr P0 L_nat t K M1 cut
  have hc0_b := hSrc.hc0_bounds e
  have hovh_nn := hSrc.hovh_nn e
  have hL0 : 0 < L := lt_trans hD0 hDL
  obtain ⟨hP0_ge2, hP0_geB1, hP0_geB2, hLnat_pos, hLnat_eq, hLnat_ge_P0, hr_eff_eq, hr_yes_eq,
    hs_bit_eq, hS_star_eq, hcM_eq, hcK_eq, hS_yes_eq⟩ :=
    step6_per_e_rat_setup p q (hSrc.c0 e) (hSrc.ovh e) e hovh_nn hq19_gt hq19_pos
  let r_effQ : ℚ := (1 + (7 / 16 : ℚ) * hSrc.c0 e) / (L_nat : ℚ)
  let r_yesQ : ℚ := 1 / (L_nat : ℚ)
  let s_bitQ : ℚ := (P0 - 1) / ((1 / 10 : ℚ) * (L_nat : ℚ)) * (1 + hSrc.c0 e / 2)
  let S_starQ : ℚ := s_bitQ / ((q : ℚ) - (p : ℚ))
  let c_MQ : ℚ := S_starQ * step6GapDen p q - (1 - r_effQ)
  let c_KQ : ℚ := (S_starQ * (((p : ℚ) + (q : ℚ)) / 2) - (c_MQ + 1)) / 2
  let S_yesQ : ℚ := (c_MQ + 1 - r_yesQ) / step6GapDen p q
  obtain ⟨hcMQ_pos, hcKQ_pos, hmid_gtR, hq_gtR⟩ :=
    step6_per_e_slope_conds p q (hSrc.c0 e) (hSrc.ovh e) P0 L_nat hp_pos hpq hq2p hc0_b.1
      hovh_nn hη_lt hq19_pos heps_pos hslopeden_pos hP0_ge2 hP0_geB1 hP0_geB2 hLnat_pos hLnat_eq
  have hqpR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by
    have : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq; exact_mod_cast sub_pos.mpr this
  have hLnat_posR : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr hLnat_pos
  let gapPerT : ℚ := (7 / 16 : ℚ) * (hSrc.c0 e) * (d : ℚ) / step6GapDen p q
  have hgapPerT_pos : 0 < gapPerT := by
    dsimp [gapPerT, step6GapDen]; have := hc0_b.1; positivity
  let trQ : ℚ := (2 * err + 5) / gapPerT
  have htrQ_pos : 0 < trQ := div_pos (by linarith [herr]) hgapPerT_pos
  let gapRep := ratRepDiv (ratRepMul (ratRepMul (false, 7, 16) c0r) (false, d, 1))
    (ratToRatRep (step6GapDen p q))
  let trRep := ratRepDiv (ratToRatRep (2 * err + 5)) gapRep
  have htrRep_id : trRep = ratToRatRep trQ := by
    have heq : ratRepToRat trRep = trQ := by
      dsimp [trRep, gapRep, trQ, gapPerT, c0r]
      rw [ratRepToRat_div, ratRepToRat_div, ratRepToRat_mul, ratRepToRat_mul,
        ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
      simp [ratRepToRat]
    rw [← heq]; exact (ratToRatRep_ratRepToRat_of_canonical trRep (ratRepCanonical_div _ _)).symm
  have ht_eq : t = trQ.num.natAbs / trQ.den + 1 := by
    change trRep.2.1 / (if trRep.2.2 = 0 then 1 else trRep.2.2) + 1 = _
    rw [htrRep_id]; simp [ratToRatRep]
  have ht_pos : 0 < t := by rw [ht_eq]; exact Nat.succ_pos _
  have ht_gapR : 2 * (err : ℝ) < (t : ℝ) * ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
      ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ))) - 5 := by
    have ht_gtR : (trQ : ℝ) < (t : ℝ) := by
      exact_mod_cast (by rw [ht_eq]; exact rat_ceil_gt trQ htrQ_pos)
    have hgapR : (0 : ℝ) < (gapPerT : ℝ) := Rat.cast_pos.mpr hgapPerT_pos
    have h1 : 2 * (err : ℝ) + 5 < (t : ℝ) * (gapPerT : ℝ) := by
      have htrR : (trQ : ℝ) = (2 * (err : ℝ) + 5) / (gapPerT : ℝ) := by
        dsimp [trQ]; push_cast; rfl
      rw [htrR, div_lt_iff₀ hgapR] at ht_gtR; exact ht_gtR
    have hgap_eq : (gapPerT : ℝ) = (7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ)) := by
      dsimp [gapPerT, step6GapDen]; push_cast; rfl
    rw [hgap_eq] at h1; linarith
  let m_scale := step6MScale p q d err c0r ovhr e
  have hcK_id : step6CKRep p q c0r ovhr e = ratToRatRep c_KQ := by
    rw [← hcK_eq]; exact (ratToRatRep_ratRepToRat_of_canonical _ (ratRepCanonical_div _ _)).symm
  have hcM_id : step6CMRep p q c0r ovhr e = ratToRatRep c_MQ := by
    rw [← hcM_eq]; exact (ratToRatRep_ratRepToRat_of_canonical _ (ratRepCanonical_sub _ _)).symm
  have hK_eq : K = ceilPow2Root c_KQ.num.natAbs c_KQ.den m_scale := by
    dsimp [K, step6KVal]; rw [hcK_id]; rfl
  have hM1_eq : M1 = ceilPow2Root c_MQ.num.natAbs c_MQ.den m_scale := by
    dsimp [M1, step6M1Val]; rw [hcM_id]; rfl
  have hK_bd := ceilPow2Root_bounds c_KQ.num.natAbs c_KQ.den m_scale c_KQ.den_pos
  have hM1_bd := ceilPow2Root_bounds c_MQ.num.natAbs c_MQ.den m_scale c_MQ.den_pos
  rw [← hK_eq] at hK_bd; rw [← hM1_eq] at hM1_bd
  have hcKQ_rat : ((c_KQ.num.natAbs : ℝ) / (c_KQ.den : ℝ)) = (c_KQ : ℝ) := by
    have hn : (c_KQ.num.natAbs : ℚ) = c_KQ.num := by
      have hnat : (c_KQ.num.natAbs : ℤ) = c_KQ.num :=
        Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hcKQ_pos.le)
      rw [← Int.cast_natCast, hnat]
    exact_mod_cast (by rw [hn, Rat.num_div_den] : (c_KQ.num.natAbs : ℚ) / c_KQ.den = c_KQ)
  have hcMQ_rat : ((c_MQ.num.natAbs : ℝ) / (c_MQ.den : ℝ)) = (c_MQ : ℝ) := by
    have hn : (c_MQ.num.natAbs : ℚ) = c_MQ.num := by
      have hnat : (c_MQ.num.natAbs : ℤ) = c_MQ.num :=
        Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hcMQ_pos.le)
      rw [← Int.cast_natCast, hnat]
    exact_mod_cast (by rw [hn, Rat.num_div_den] : (c_MQ.num.natAbs : ℚ) / c_MQ.den = c_MQ)
  rw [hcKQ_rat] at hK_bd; rw [hcMQ_rat] at hM1_bd
  let y_bd : ℚ := ((c_KQ + c_MQ + 1) - (d : ℚ) * S_yesQ) * (m_scale : ℚ) + 3
  let n_bd : ℚ := ((c_KQ + c_MQ + 1) - (d : ℚ) * S_starQ) * (m_scale : ℚ) - 2
  have hybd_eq : ratRepToRat (step6YBdRep p q d err c0r ovhr e) = y_bd := by
    dsimp [step6YBdRep, y_bd]; rw [ratRepToRat_add, ratRepToRat_mul, ratRepToRat_sub,
      ratRepToRat_add, ratRepToRat_add, ratRepToRat_mul, hcK_eq, hcM_eq, hS_yes_eq]
    dsimp [m_scale]; simp [ratRepToRat]
  have hnbd_eq : ratRepToRat (step6NBdRep p q d err c0r ovhr e) = n_bd := by
    dsimp [step6NBdRep, n_bd]; rw [ratRepToRat_sub, ratRepToRat_mul, ratRepToRat_sub,
      ratRepToRat_add, ratRepToRat_add, ratRepToRat_mul, hcK_eq, hcM_eq, hS_star_eq]
    dsimp [m_scale]; simp [ratRepToRat]
  have hcut_eq : cut = (y_bd + n_bd) / 2 := by
    dsimp [cut, step6CutRep]; rw [ratRepToRat_div, ratRepToRat_add, hybd_eq, hnbd_eq]
    simp [ratRepToRat]
  have hmscale_eqR : (m_scale : ℝ) = (t : ℝ) * (L_nat : ℝ) := by
    dsimp [m_scale, step6MScale]; push_cast; rfl
  have hdiff_eq : (n_bd : ℝ) - (y_bd : ℝ) =
      (t : ℝ) * ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ))) - 5 := by
    have hdenR : (p : ℝ) + ((q : ℝ) - (p : ℝ)) * ((1 / 10 : ℚ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have : (0 : ℝ) < (q : ℝ) - (p : ℝ) := hqpR
      have : (0 : ℝ) < ((1 / 10 : ℚ) : ℝ) := by norm_num
      positivity
    have h1 : (S_yesQ : ℝ) - (S_starQ : ℝ) =
        ((r_effQ : ℝ) - (r_yesQ : ℝ)) /
          ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * ((1 / 10 : ℚ) : ℝ)) := by
      dsimp [S_yesQ, c_MQ, S_starQ, step6GapDen]
      push_cast; field [hdenR]
    have h2 : (r_effQ : ℝ) - (r_yesQ : ℝ) =
        ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ)) / (L_nat : ℝ) := by
      dsimp [r_effQ, r_yesQ]; push_cast; ring
    have hmul : (m_scale : ℝ) * ((d : ℝ) * ((S_yesQ : ℝ) - (S_starQ : ℝ))) =
        (t : ℝ) * ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
          ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * ((1 / 10 : ℚ) : ℝ))) := by
      rw [hmscale_eqR, h1, h2]; field [hLnat_posR.ne', hdenR]
    dsimp [n_bd, y_bd]; push_cast at *; linarith [hmul]
  refine ⟨hLnat_pos, ht_pos, hK_bd.1, hM1_bd.1, y_bd, n_bd, hcut_eq, hdiff_eq.ge,
    by rw [hdiff_eq]; exact ht_gapR, fun hK hM1 => ?_⟩
  intro _Tpe
  refine ⟨(two_scale_metric_is_InMetricClassLH _ _ L H hL0 hLH hH2L.le hH1 _ _ hK hM1).1, ?_, ?_⟩
  · exact step6_per_e_yes_case C hS hSrc L D H hD0 hDL hLH hH2L hH1 p q d Δ0
      hp_pos hpq hΔ0 hL_eq hH_eq hD_eq e P0 L_nat t K M1 c_KQ c_MQ S_yesQ
      hP0_ge2 hLnat_pos ht_pos hK hM1
      (by dsimp [S_yesQ, r_yesQ, step6GapDen]; push_cast; rfl) hK_bd.2.2 hM1_bd.2.2
  · exact step6_per_e_no_case C hS hSrc L D H hD0 hDL hLH hH2L hH1 p q d Δ0
      hp_pos hpq hΔ0 hL_eq hH_eq hD_eq hq19_gt e P0 L_nat t K M1
      r_effQ s_bitQ S_starQ c_MQ c_KQ hP0_ge2 hLnat_pos ht_pos hK hM1 hLnat_eq hLnat_ge_P0
      rfl rfl rfl rfl hcMQ_pos hcKQ_pos hmid_gtR hq_gtR hK_bd.2.1 hM1_bd.2.1

theorem step6_yes_no_gap_and_input_completeness_cond (C : ComputableModel)
    (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS)
    (L D H err : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (herr : 0 < err) :
    ∃ (p q d : ℕ) (Δ0 : ℚ) (Tplus : ℕ → MetricLossTable) (cut : ℕ → ℚ)
      (P0_fn : ℕ → ℚ) (L_nat_fn t_fn K_fn M1_fn : ℕ → ℕ),
      0 < d ∧ d < p ∧ p < q ∧ q < 2 * p ∧ 0 < Δ0 ∧
      L = (p : ℚ) * Δ0 ∧ H = (q : ℚ) * Δ0 ∧ D = (d : ℚ) * Δ0 ∧
      (∀ e,
        P0_fn e = ratRepToRat (step6P0Rep p q (ratToRatRep (hSrc.c0 e))
          (ratToRatRep (hSrc.ovh e)) e) ∧
        L_nat_fn e = step6LNat p q (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
        t_fn e = step6TVal p q d err (ratToRatRep (hSrc.c0 e)) ∧
        K_fn e = step6KVal p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
        M1_fn e = step6M1Val p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
        cut e = ratRepToRat (step6CutRep p q d err (ratToRatRep (hSrc.c0 e))
          (ratToRatRep (hSrc.ovh e)) e) ∧
        InMetricClassLH L H (Tplus e) ∧
        0 < t_fn e ∧ 0 < L_nat_fn e ∧ 0 < K_fn e ∧ 0 < M1_fn e ∧
        ∃ (y_bd n_bd : ℚ),
          cut e = (y_bd + n_bd) / 2 ∧
          (t_fn e : ℝ) * ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
            ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ))) - 5 ≤
            (n_bd : ℝ) - (y_bd : ℝ) ∧
          2 * (err : ℝ) < (n_bd : ℝ) - (y_bd : ℝ) ∧
          (C.Halts e → R_J (Tplus e).toLossTable D hD0.le ≤ (y_bd : ℝ)) ∧
          (¬ C.Halts e → (n_bd : ℝ) ≤ R_J (Tplus e).toLossTable D hD0.le) ∧
          (C.Halts e → R_J (Tplus e).toLossTable D hD0.le ≤ (cut e : ℝ) - (err : ℝ)) ∧
          (¬ C.Halts e → (cut e : ℝ) + (err : ℝ) ≤ R_J (Tplus e).toLossTable D hD0.le) ∧
          (∀ hK : 0 < K_fn e, ∀ hM1 : 0 < M1_fn e,
            Tplus e = buildTwoScaleMetric
              (hSrc.srcTable (P0_fn e) (L_nat_fn e) (t_fn e) e)
              (hSrc.srcTable_bin (P0_fn e) (L_nat_fn e) (t_fn e) e)
              L H (lt_trans hD0 hDL) hLH hH2L.le hH1 (K_fn e) (M1_fn e) hK hM1)) := by
  obtain ⟨p, q, d, Δ0, hd_pos, hdp, hpq, hq2p, hΔ0, hL_eq, hH_eq, hD_eq⟩ :=
    rat_common_denom_3 L D H hD0 hDL hLH hH2L
  have hp_pos : 0 < p := lt_trans hd_pos hdp
  obtain ⟨_, hη_lt, _, hq19_gt, hq19_pos, heps_pos, hslopeden_pos⟩ :=
    step6_global_params p q hp_pos hpq hq2p
  let P0_fn : ℕ → ℚ := fun e =>
    ratRepToRat (step6P0Rep p q (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e)
  let L_nat_fn : ℕ → ℕ := fun e =>
    step6LNat p q (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e
  let t_fn : ℕ → ℕ := fun e => step6TVal p q d err (ratToRatRep (hSrc.c0 e))
  let K_fn : ℕ → ℕ := fun e =>
    step6KVal p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e
  let M1_fn : ℕ → ℕ := fun e =>
    step6M1Val p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e
  let cut : ℕ → ℚ := fun e =>
    ratRepToRat (step6CutRep p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e)
  have hper_e := fun e => step6_per_e_spec C hS hSrc L D H err hD0 hDL hLH hH2L hH1 herr
    p q d Δ0 hp_pos hpq hq2p hΔ0 hL_eq hH_eq hD_eq hη_lt hq19_gt hq19_pos heps_pos
    hslopeden_pos e
  let Tplus : ℕ → MetricLossTable := fun e =>
    buildTwoScaleMetric
      (hSrc.srcTable (P0_fn e) (L_nat_fn e) (t_fn e) e)
      (hSrc.srcTable_bin (P0_fn e) (L_nat_fn e) (t_fn e) e)
      L H (lt_trans hD0 hDL) hLH hH2L.le hH1 (K_fn e) (M1_fn e)
      (hper_e e).2.2.1 (hper_e e).2.2.2.1
  refine ⟨p, q, d, Δ0, Tplus, cut, P0_fn, L_nat_fn, t_fn, K_fn, M1_fn,
    hd_pos, hdp, hpq, hq2p, hΔ0, hL_eq, hH_eq, hD_eq, fun e => ?_⟩
  rcases hper_e e with ⟨hLn, htn, hKn, hMn, y_bd, n_bd, hcut_eq, hgap_ge, hgap_gt, hres⟩
  have hT := hres hKn hMn; dsimp at hT
  have herr_R : (err : ℝ) < ((n_bd : ℝ) - (y_bd : ℝ)) / 2 := by linarith
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hT.1, htn, hLn, hKn, hMn, y_bd, n_bd,
    hcut_eq, hgap_ge, hgap_gt, hT.2.1, hT.2.2, ?_, ?_, fun _ _ => rfl⟩
  · intro hHalts
    have h1 := hT.2.1 hHalts
    have h2 : (cut e : ℝ) = ((y_bd : ℝ) + (n_bd : ℝ)) / 2 := by rw [hcut_eq]; push_cast; rfl
    linarith
  · intro hNoHalts
    have h1 := hT.2.2 hNoHalts
    have h2 : (cut e : ℝ) = ((y_bd : ℝ) + (n_bd : ℝ)) / 2 := by rw [hcut_eq]; push_cast; rfl
    linarith

lemma step6_mathlib_pair_computable
    (hS : BCVIIPromise mathlibComputableModel)
    (hSrc : Step2ConvexSource mathlibComputableModel hS)
    (hComp : Step2ConvexSourceComputable hS hSrc)
    (L D H err : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (p q d : ℕ) (Tplus : ℕ → MetricLossTable) (cut P0_fn : ℕ → ℚ)
    (L_nat_fn t_fn K_fn M1_fn : ℕ → ℕ)
    (hspec : ∀ e,
      P0_fn e = ratRepToRat (step6P0Rep p q (ratToRatRep (hSrc.c0 e))
        (ratToRatRep (hSrc.ovh e)) e) ∧
      L_nat_fn e = step6LNat p q (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
      t_fn e = step6TVal p q d err (ratToRatRep (hSrc.c0 e)) ∧
      K_fn e = step6KVal p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
      M1_fn e = step6M1Val p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
      cut e = ratRepToRat (step6CutRep p q d err (ratToRatRep (hSrc.c0 e))
        (ratToRatRep (hSrc.ovh e)) e) ∧
      0 < K_fn e ∧ 0 < M1_fn e ∧
      (∀ hK : 0 < K_fn e, ∀ hM1 : 0 < M1_fn e,
        Tplus e = buildTwoScaleMetric
          (hSrc.srcTable (P0_fn e) (L_nat_fn e) (t_fn e) e)
          (hSrc.srcTable_bin (P0_fn e) (L_nat_fn e) (t_fn e) e)
          L H (lt_trans hD0 hDL) hLH hH2L.le hH1 (K_fn e) (M1_fn e) hK hM1)) :
    Computable (fun e => Nat.pair (encodeMetricTable (Tplus e)) (encodeRat (cut e))) := by
  have hprim := primrec_step6_params p q d err
  have hz_comp : ∀ (g : ℕ → ℚ), Computable (fun e => encodeRat (g e)) →
      Computable (fun e => ratToRatRep (g e)) := fun g hg =>
    ((Primrec.option_getD.comp primrec_decodeRatRep (Primrec.const (false, 0, 1))).to_comp.comp
      hg).of_eq (fun e => by rw [decodeRatRep_encodeRat]; rfl)
  have hz_all : Computable (fun e => ((ratToRatRep (hSrc.c0 e), ratToRatRep (hSrc.ovh e)), e)) :=
    ((hz_comp hSrc.c0 hComp.c0_comp).pair (hz_comp hSrc.ovh hComp.ovh_comp)).pair Computable.id
  have hP0_comp : Computable (fun e => encodeRat (P0_fn e)) :=
    (primrec_encodeRatRep.to_comp.comp (hprim.1.to_comp.comp hz_all)).of_eq (fun e => by
      rw [(hspec e).1]
      exact (encodeRat_ratRepToRat_of_canonical (ratRepCanonical_sub _ _)).symm)
  have hL_comp : Computable L_nat_fn :=
    (hprim.2.1.to_comp.comp hz_all).of_eq (fun e => ((hspec e).2.1).symm)
  have ht_comp : Computable t_fn :=
    (hprim.2.2.1.to_comp.comp hz_all).of_eq (fun e => ((hspec e).2.2.1).symm)
  have hK_comp : Computable K_fn :=
    (hprim.2.2.2.1.to_comp.comp hz_all).of_eq (fun e => ((hspec e).2.2.2.1).symm)
  have hM1_comp : Computable M1_fn :=
    (hprim.2.2.2.2.1.to_comp.comp hz_all).of_eq (fun e => ((hspec e).2.2.2.2.1).symm)
  have hcut_comp : Computable (fun e => encodeRat (cut e)) :=
    (primrec_encodeRatRep.to_comp.comp (hprim.2.2.2.2.2.to_comp.comp hz_all)).of_eq (fun e => by
      rw [(hspec e).2.2.2.2.2.1]
      exact (encodeRat_ratRepToRat_of_canonical (ratRepCanonical_div _ _)).symm)
  have hsrc_comp := hComp.srcTable_comp P0_fn L_nat_fn t_fn hP0_comp hL_comp ht_comp
  have hTp_comp : Computable (fun e => encodeMetricTable (Tplus e)) :=
    ((primrec_twoScaleMetricCode (ratToRatRep L) (ratToRatRep H)).to_comp.comp
      ((hK_comp.pair hM1_comp).pair hsrc_comp)).of_eq (fun e => by
        obtain ⟨_, _, _, _, _, _, hKn, hMn, hTeq⟩ := hspec e
        rw [hTeq hKn hMn]
        exact twoScaleMetricCode_eq _ _ L H (lt_trans hD0 hDL) hLH hH2L.le hH1 _ _ hKn hMn)
  exact Computable₂.comp Primrec₂.natPair.to_comp hTp_comp hcut_comp

/-- Input-cutpoint `Σ⁰₁`-completeness below `L`. -/
theorem input_cut_lt_Sigma01_complete_below_L
    (L D H : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1) :
    Sigma01 mathlibComputableModel (MetricRatLt L H D hD0.le) ∧
    (∀ (C : ComputableModel) (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS),
      ∃ (Tplus : ℕ → MetricLossTable) (cut : ℕ → ℚ),
        (∀ e, InMetricClassLH L H (Tplus e)) ∧
        ManyOneReducible C C.Halts
          (fun e => R_J (Tplus e).toLossTable D hD0.le < (cut e : ℝ))) ∧
    (∀ (hS : BCVIIPromise mathlibComputableModel)
      (hSrc : Step2ConvexSource mathlibComputableModel hS)
      (hComp : Step2ConvexSourceComputable hS hSrc),
      ManyOneReducible mathlibComputableModel mathlibComputableModel.Halts
        (MetricRatLt L H D hD0.le)) := by
  refine ⟨metric_rat_lt_in_Sigma01 L H D hD0 hDL hLH hH1, ?_, ?_⟩
  · intro C hS hSrc
    obtain ⟨_, _, _, _, Tplus, cut, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ :=
      step6_yes_no_gap_and_input_completeness_cond C hS hSrc L D H 1 hD0 hDL hLH hH2L hH1
        (by norm_num)
    refine ⟨Tplus, cut, fun e => (hspec e).2.2.2.2.2.2.1, ⟨id, C.comp_id, fun e => ?_⟩⟩
    dsimp only [id]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hy, hn, _⟩ := hspec e
    exact ⟨fun hH => by have := hy hH; linarith, fun hlt => by
      by_contra hnh; have := hn hnh; linarith⟩
  · intro hS hSrc hComp
    obtain ⟨p, q, d, _, Tplus, cut, P0_fn, L_nat_fn, t_fn, K_fn, M1_fn,
      _, _, _, _, _, _, _, _, hspec⟩ :=
      step6_yes_no_gap_and_input_completeness_cond mathlibComputableModel hS hSrc L D H 1
        hD0 hDL hLH hH2L hH1 (by norm_num)
    have hred_comp := step6_mathlib_pair_computable hS hSrc hComp L D H 1 hD0 hDL hLH hH2L hH1
      p q d Tplus cut P0_fn L_nat_fn t_fn K_fn M1_fn (fun e => by
        obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, hKn, hMn, _, _, _, _, _, _, _, _, _, hT⟩ :=
          hspec e
        exact ⟨h1, h2, h3, h4, h5, h6, hKn, hMn, hT⟩)
    refine ⟨fun e => Nat.pair (encodeMetricTable (Tplus e)) (encodeRat (cut e)), hred_comp,
      fun e => ?_⟩
    obtain ⟨_, _, _, _, _, _, hIn, _, _, _, _, _, _, _, _, _, _, _, hy, hn, _⟩ := hspec e
    constructor
    · intro hH; exact ⟨Tplus e, cut e, hIn, rfl, by have := hy hH; linarith⟩
    · rintro ⟨T', r', _, heq, hlt⟩
      have hp := Nat.pair_eq_pair.mp heq
      have hTeq : T'.toLossTable = (Tplus e).toLossTable := encodeLossTable_injective hp.1
      rw [hTeq, encodeRat_injective hp.2] at hlt
      by_contra hnh; have := hn hnh; linarith

/-- Input-cutpoint `Π⁰₁`-completeness below `L`. -/
theorem input_cut_ge_Pi01_complete_below_L
    (L D H : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1) :
    Pi01 mathlibComputableModel (MetricRatGe L H D hD0.le) ∧
    (∀ (C : ComputableModel) (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS),
      ∃ (Tplus : ℕ → MetricLossTable) (cut : ℕ → ℚ),
        (∀ e, InMetricClassLH L H (Tplus e)) ∧
        ManyOneReducible C (fun e => ¬ C.Halts e)
          (fun e => (cut e : ℝ) ≤ R_J (Tplus e).toLossTable D hD0.le)) ∧
    (∀ (hS : BCVIIPromise mathlibComputableModel)
      (hSrc : Step2ConvexSource mathlibComputableModel hS)
      (hComp : Step2ConvexSourceComputable hS hSrc),
      ManyOneReducible mathlibComputableModel (fun e => ¬ mathlibComputableModel.Halts e)
        (MetricRatGe L H D hD0.le)) := by
  refine ⟨metric_rat_ge_in_Pi01 L H D hD0 hDL hLH hH1, ?_, ?_⟩
  · intro C hS hSrc
    obtain ⟨_, _, _, _, Tplus, cut, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ :=
      step6_yes_no_gap_and_input_completeness_cond C hS hSrc L D H 1 hD0 hDL hLH hH2L hH1
        (by norm_num)
    refine ⟨Tplus, cut, fun e => (hspec e).2.2.2.2.2.2.1, ⟨id, C.comp_id, fun e => ?_⟩⟩
    dsimp only [id]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hy, hn, _⟩ := hspec e
    exact ⟨fun hnh => by have := hn hnh; linarith, fun hge hH => by have := hy hH; linarith⟩
  · intro hS hSrc hComp
    obtain ⟨p, q, d, _, Tplus, cut, P0_fn, L_nat_fn, t_fn, K_fn, M1_fn,
      _, _, _, _, _, _, _, _, hspec⟩ :=
      step6_yes_no_gap_and_input_completeness_cond mathlibComputableModel hS hSrc L D H 1
        hD0 hDL hLH hH2L hH1 (by norm_num)
    have hred_comp := step6_mathlib_pair_computable hS hSrc hComp L D H 1 hD0 hDL hLH hH2L hH1
      p q d Tplus cut P0_fn L_nat_fn t_fn K_fn M1_fn (fun e => by
        obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, hKn, hMn, _, _, _, _, _, _, _, _, _, hT⟩ :=
          hspec e
        exact ⟨h1, h2, h3, h4, h5, h6, hKn, hMn, hT⟩)
    refine ⟨fun e => Nat.pair (encodeMetricTable (Tplus e)) (encodeRat (cut e)), hred_comp,
      fun e => ?_⟩
    obtain ⟨_, _, _, _, _, _, hIn, _, _, _, _, _, _, _, _, _, _, _, hy, hn, _⟩ := hspec e
    constructor
    · intro hnh; exact ⟨Tplus e, cut e, hIn, rfl, by have := hn hnh; linarith⟩
    · rintro ⟨T', r', _, heq, hge⟩ hH
      have hp := Nat.pair_eq_pair.mp heq
      have hTeq : T'.toLossTable = (Tplus e).toLossTable := encodeLossTable_injective hp.1
      rw [hTeq, encodeRat_injective hp.2] at hge
      have := hy hH; linarith

/-- Constant-error `0'`-degree hardness below `L` conditional on `hS : BCVIIPromise C` and
    `hSrc : Step2ConvexSource C hS`: for every fixed constant `err > 0`, no computable predicate
    decides any additive `err`-approximation of `R_J(·, D)` on `M_{L,H}^{metr}`. -/
theorem input_cut_const_error_0prime_hard_below_L (C : ComputableModel)
    (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS)
    (L D H err : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (herr : 0 < err) :
    ∃ (Tplus : ℕ → MetricLossTable) (cut : ℕ → ℚ),
      (∀ e, InMetricClassLH L H (Tplus e)) ∧
      (∀ e, (C.Halts e → R_J (Tplus e).toLossTable D hD0.le ≤ (cut e : ℝ) - (err : ℝ)) ∧
        (¬ C.Halts e → (cut e : ℝ) + (err : ℝ) ≤ R_J (Tplus e).toLossTable D hD0.le)) ∧
      (∀ (q : MetricLossTable → ℚ),
        (∀ T : MetricLossTable, InMetricClassLH L H T →
          |(q T : ℝ) - R_J T.toLossTable D hD0.le| ≤ (err : ℝ)) →
        (∀ e, C.Halts e ↔ q (Tplus e) ≤ cut e) ∧
        ¬ C.ComputablePred1 (fun e => decide (q (Tplus e) ≤ cut e))) := by
  obtain ⟨_, _, _, _, Tplus, cut, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ :=
    step6_yes_no_gap_and_input_completeness_cond C hS hSrc L D H err hD0 hDL hLH hH2L hH1 herr
  have hbounds : ∀ e, InMetricClassLH L H (Tplus e) ∧
      (C.Halts e → R_J (Tplus e).toLossTable D hD0.le ≤ (cut e : ℝ) - (err : ℝ)) ∧
      (¬ C.Halts e → (cut e : ℝ) + (err : ℝ) ≤ R_J (Tplus e).toLossTable D hD0.le) := by
    intro e
    obtain ⟨_, _, _, _, _, _, hIn, _, _, _, _, _, _, _, _, _, _, _, hy, hn, _⟩ := hspec e
    exact ⟨hIn, hy, hn⟩
  refine ⟨Tplus, cut, fun e => (hbounds e).1, fun e => (hbounds e).2, fun q hq => ?_⟩
  have hiff : ∀ e, C.Halts e ↔ q (Tplus e) ≤ cut e := by
    intro e
    have hacc := abs_sub_le_iff.mp (hq (Tplus e) (hbounds e).1)
    constructor
    · intro hH; have := (hbounds e).2.1 hH; exact_mod_cast (by linarith : (q (Tplus e) : ℝ) ≤ cut e)
    · intro hqle
      by_contra hnh
      have h2 := (hbounds e).2.2 hnh
      have hqleR : (q (Tplus e) : ℝ) ≤ (cut e : ℝ) := by exact_mod_cast hqle
      have herrR : (0 : ℝ) < (err : ℝ) := Rat.cast_pos.mpr herr
      linarith
  exact ⟨hiff, fun hcomp => C.halts_undecidable ⟨fun e => decide (q (Tplus e) ≤ cut e), hcomp,
    fun e => by rw [decide_eq_true_eq, ← hiff e]⟩⟩

end InputCutpointCompleteness

/-! ## Section 6: Excluded Boundaries and Exact Rational Regression Witnesses -/

section ExplicitExcludedBoundariesAndWitnesses

/-- Boundary `H = 2L` (`q = 2p`): for every `d_0 > 0`, the ideal ratio equals `1` at `η = 0` and
    stays strictly `< 1` for `η ∈ (0, 1)`; under finite overhead `ovh ≥ 0` at `η = 0`, `c_M < 0`
    iff `(c_0 / 2) * (P_0 - 1) + (1 + 7 / 16 * c_0) * (d_0 / (1 + d_0)) < 1 + ovh`, forcing
    `c_M < 0` at `c_0 = 0` for all `P_0 > 1, ovh ≥ 0`. -/
theorem boundary_H_eq_2L_forces_neg_cM (p : ℕ) (hp : 0 < p) (d0 : ℝ) (hd0 : 0 < d0) :
    let q : ℕ := 2 * p
    (∀ η : ℝ, 0 ≤ η → η < 1 →
      let R := (1 - η) * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * d0) /
        ((1 + (1 - η) * d0) * ((q : ℝ) - (p : ℝ)))
      (η = 0 → R = 1) ∧ (0 < η → R < 1)) ∧
    (∀ (P0 ovh c0 : ℝ), 1 < P0 → 0 ≤ ovh → 0 ≤ c0 →
      let L_per_t := (1 + 1 / d0) * (P0 + ovh)
      let r_eff := (1 + (7 / 16 : ℝ) * c0) / L_per_t
      let s_bit := (P0 - 1) / (d0 * L_per_t) * (1 + c0 / 2)
      let S_star := s_bit / ((q : ℝ) - (p : ℝ))
      let c_M := S_star * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * d0) - (1 - r_eff)
      (c_M < 0 ↔
        (c0 / 2) * (P0 - 1) + (1 + (7 / 16 : ℝ) * c0) * (d0 / (1 + d0)) < 1 + ovh) ∧
      (c0 = 0 → c_M < 0)) := by
  intro q
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_eq : (q : ℝ) = 2 * (p : ℝ) := by dsimp [q]; push_cast; ring
  constructor
  · intro η hη0 hη1 R
    have h1m_pos : 0 < 1 - η := sub_pos.mpr hη1
    have hden_pos : 0 < (1 + (1 - η) * d0) * ((q : ℝ) - (p : ℝ)) := by
      rw [hq_eq]; have : (q : ℝ) - (p : ℝ) = (p : ℝ) := by linarith
      positivity
    constructor
    · intro h0
      dsimp [R]; rw [h0, hq_eq]
      have h2pp : 2 * (p : ℝ) - (p : ℝ) = (p : ℝ) := by ring
      rw [h2pp]
      field [hpR.ne']
    · intro hpos
      dsimp [R]; rw [div_lt_one hden_pos, hq_eq]
      have hsub : (1 - η) * (1 + d0) < 1 + (1 - η) * d0 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right hsub hpR]
  · intro P0 ovh c0 hP0 hovh hc0 L_per_t r_eff s_bit S_star c_M
    have hP0ovh : 0 < P0 + ovh := by linarith
    have h1d0 : 0 < 1 + d0 := by linarith
    have hLpt_pos : 0 < L_per_t := by dsimp [L_per_t]; positivity
    have hcM_eq : c_M = ((c0 / 2) * (P0 - 1) +
        (1 + (7 / 16 : ℝ) * c0) * (d0 / (1 + d0)) - (1 + ovh)) / (P0 + ovh) := by
      dsimp [c_M, S_star, s_bit, r_eff, L_per_t]
      rw [hq_eq]
      field [hpR.ne', hd0.ne', h1d0.ne', hP0ovh.ne']
    have hiff : c_M < 0 ↔
        (c0 / 2) * (P0 - 1) + (1 + (7 / 16 : ℝ) * c0) * (d0 / (1 + d0)) < 1 + ovh := by
      rw [hcM_eq, div_lt_zero_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · linarith
        · linarith
      · intro hlt
        exact Or.inl ⟨by linarith, hP0ovh⟩
    refine ⟨hiff, fun hc0_eq => hiff.mpr ?_⟩
    rw [hc0_eq]
    have hfrac : d0 / (1 + d0) < 1 := (div_lt_one h1d0).mpr (by linarith)
    linarith

/-- Linear rescaling of a general `LossTable` by `L ∈ [0, 1]` (permitting off-diagonal zeros). -/
def scaleLossTable (L : ℚ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (T : LossTable) : LossTable where
  X := T.X
  Q := T.Q
  A := T.A
  hX := T.hX
  hQ := T.hQ
  hA := T.hA
  c := fun x q a => L * T.c x q a
  h_bounds := fun x q a =>
    ⟨mul_nonneg hL0 (T.h_bounds x q a).1,
      (mul_le_mul hL1 (T.h_bounds x q a).2 (T.h_bounds x q a).1
        zero_le_one).trans_eq (one_mul 1)⟩
  h_row_min := fun x q => by
    obtain ⟨a0, ha0⟩ := T.h_row_min x q
    exact ⟨a0, by simp [ha0]⟩

lemma scaleLossTable_R_J (L D : ℚ) (hL0 : 0 < L) (hL1 : L ≤ 1) (hD0 : 0 ≤ D)
    (T : LossTable) :
    R_J (scaleLossTable L hL0.le hL1 T) (L * D) (mul_nonneg hL0.le hD0) = R_J T D hD0 := by
  let Ts := scaleLossTable L hL0.le hL1 T
  have hL0R : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hL0
  have hfeas : ∀ (b : ℕ+) (B : Finset (Word T.X b.1)) (dec : JDecoder T b.1),
      IsJFeasible Ts b (L * D) B dec ↔ IsJFeasible T b D B dec := by
    intro b _B dec
    have hsum_eq : ∀ (x : Word T.X b.1) (q : Fin b.1 → Fin T.Q),
        (∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (Ts.c (x i) (q i) a : ℝ)) =
        (L : ℝ) * ∑ i : Fin b.1, ∑ a : Fin T.A,
          (dec q i).probs a * (T.c (x i) (q i) a : ℝ) := by
      intro x q
      simp only [Ts, scaleLossTable, Rat.cast_mul, ← mul_assoc, mul_comm _ (L : ℝ),
        mul_assoc, ← Finset.mul_sum]
    have hbd_eq : (b.1 : ℝ) * ((L * D : ℚ) : ℝ) = (L : ℝ) * ((b.1 : ℝ) * (D : ℝ)) := by
      push_cast; ring
    constructor
    · intro h x hx q
      have hx1 := h x hx q
      rw [hsum_eq, hbd_eq] at hx1
      exact le_of_mul_le_mul_left hx1 hL0R
    · intro h x hx q
      rw [hsum_eq, hbd_eq]
      exact mul_le_mul_of_nonneg_left (h x hx q) hL0R.le
  have hKJ : ∀ b : ℕ+, K_J Ts b (L * D) (mul_nonneg hL0.le hD0) = K_J T b D hD0 := by
    intro b
    refine le_antisymm ?_ ?_
    · have hs := K_J_spec T b D hD0
      refine Nat.find_min' (exists_exact_J_cover Ts b (L * D) (mul_nonneg hL0.le hD0))
        ⟨hs.1, hs.2.1, ?_⟩
      obtain ⟨cov, hcov, hdec⟩ := hs.2.2
      exact ⟨cov, hcov, fun k => by obtain ⟨dec, hd⟩ := hdec k; exact ⟨dec, (hfeas _ _ _).mpr hd⟩⟩
    · have hs := K_J_spec Ts b (L * D) (mul_nonneg hL0.le hD0)
      refine Nat.find_min' (exists_exact_J_cover T b D hD0) ⟨hs.1, hs.2.1, ?_⟩
      obtain ⟨cov, hcov, hdec⟩ := hs.2.2
      exact ⟨cov, hcov, fun k => by obtain ⟨dec, hd⟩ := hdec k; exact ⟨dec, (hfeas _ _ _).mp hd⟩⟩
  have hVb : ∀ b : ℕ+, V_b Ts b (L * D) (mul_nonneg hL0.le hD0) = V_b T b D hD0 := fun b => by
    unfold V_b; rw [hKJ b]
  have hRb : ∀ b : ℕ+, R_b Ts b (L * D) (mul_nonneg hL0.le hD0) = R_b T b D hD0 := fun b => by
    unfold R_b; rw [hVb b]
  unfold R_J
  congr 1
  ext v
  simp [hRb]

/-- Primitive-recursive code transformer scaling every loss entry by `Lrep`. -/
def scaleLossTableCode (Lrep : RatRep) (dCode : ℕ) : ℕ :=
  match decodeLossTableData dCode with
  | none => 0
  | some d =>
    let entries := (List.range (d.1 * d.2.1 * d.2.2.1)).map (fun idx =>
      let x := idx / (d.2.1 * d.2.2.1)
      let rem := idx % (d.2.1 * d.2.2.1)
      encodeRatRep (ratRepMul Lrep (tableDataCost d x (rem / d.2.2.1) (rem % d.2.2.1))))
    Nat.pair d.1 (Nat.pair d.2.1 (Nat.pair d.2.2.1 (encodeNatList entries)))

lemma primrec_scaleLossTableCode (Lrep : RatRep) : Primrec (scaleLossTableCode Lrep) := by
  have hstep : Primrec (fun d : LossTableData =>
      let entries := (List.range (d.1 * d.2.1 * d.2.2.1)).map (fun idx =>
        let x := idx / (d.2.1 * d.2.2.1)
        let rem := idx % (d.2.1 * d.2.2.1)
        encodeRatRep (ratRepMul Lrep (tableDataCost d x (rem / d.2.2.1) (rem % d.2.2.1))))
      Nat.pair d.1 (Nat.pair d.2.1 (Nat.pair d.2.2.1 (encodeNatList entries)))) := by
    let hdX : Primrec (fun d : LossTableData => d.1) := Primrec.fst
    let hdQ : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
    let hdA : Primrec (fun d : LossTableData => d.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hentry : Primrec₂ (fun (d : LossTableData) (idx : ℕ) =>
        let x := idx / (d.2.1 * d.2.2.1)
        let rem := idx % (d.2.1 * d.2.2.1)
        encodeRatRep (ratRepMul Lrep (tableDataCost d x (rem / d.2.2.1) (rem % d.2.2.1)))) := by
      refine Primrec₂.mk ?_
      dsimp only
      let dQA := Primrec.nat_mul.comp (hdQ.comp Primrec.fst) (hdA.comp Primrec.fst)
      let drem := Primrec.nat_mod.comp Primrec.snd dQA
      exact primrec_encodeRatRep.comp (ch07_primrec_ratRepMul (Primrec.const Lrep)
        (ch07_primrec_tableDataCost Primrec.fst
          (Primrec.nat_div.comp Primrec.snd dQA)
          (Primrec.nat_div.comp drem (hdA.comp Primrec.fst))
          (Primrec.nat_mod.comp drem (hdA.comp Primrec.fst))))
    exact Primrec₂.natPair.comp hdX (Primrec₂.natPair.comp hdQ (Primrec₂.natPair.comp hdA
      (primrec_encodeNatList.comp (Primrec.list_map (Primrec.list_range.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp hdX hdQ) hdA)) hentry))))
  have hsome : Primrec₂ (fun (_ : ℕ) (d : LossTableData) =>
      let entries := (List.range (d.1 * d.2.1 * d.2.2.1)).map (fun idx =>
        let x := idx / (d.2.1 * d.2.2.1)
        let rem := idx % (d.2.1 * d.2.2.1)
        encodeRatRep (ratRepMul Lrep (tableDataCost d x (rem / d.2.2.1) (rem % d.2.2.1))))
      Nat.pair d.1 (Nat.pair d.2.1 (Nat.pair d.2.2.1 (encodeNatList entries)))) := by
    refine Primrec₂.mk ?_
    exact hstep.comp Primrec.snd
  refine (Primrec.option_casesOn (σ := ℕ) primrec_decodeLossTableData (Primrec.const 0)
    hsome).of_eq (fun x => ?_)
  dsimp [scaleLossTableCode]; cases decodeLossTableData x <;> rfl

lemma scaleLossTableCode_eq (L : ℚ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (T : LossTable) :
    scaleLossTableCode (ratToRatRep L) (encodeLossTable T) =
      encodeLossTable (scaleLossTable L hL0 hL1 T) := by
  obtain ⟨rs, hdec, _, hcost⟩ := decodeLossTableData_encodeLossTable T
  let Ts := scaleLossTable L hL0 hL1 T
  dsimp [scaleLossTableCode]; rw [hdec]
  have hlen : (((List.finRange Ts.X).map fun x => ((List.finRange Ts.Q).map fun q =>
      (List.finRange Ts.A).map fun a => encodeRat (Ts.c x q a)).foldr (· ++ ·) []).foldr
      (· ++ ·) []).length = Ts.X * Ts.Q * Ts.A := by
    rw [flatten_map_finRange_length Ts.X _ (Ts.Q * Ts.A)
      (fun _ => flatten_map_finRange_length Ts.Q _ Ts.A (fun _ => by simp))]; ring
  have hL_eq : (List.range (T.X * T.Q * T.A)).map (fun idx =>
      let x := idx / (T.Q * T.A); let rem := idx % (T.Q * T.A)
      encodeRatRep (ratRepMul (ratToRatRep L)
        (tableDataCost (T.X, T.Q, T.A, rs) x (rem / T.A) (rem % T.A)))) =
      ((List.finRange Ts.X).map fun x => ((List.finRange Ts.Q).map fun q =>
        (List.finRange Ts.A).map fun a => encodeRat (Ts.c x q a)).foldr (· ++ ·) []).foldr
        (· ++ ·) [] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hlen]; rfl)
      (fun idx h1 h2 => ?_)
    rw [List.length_map, List.length_range] at h1
    have hQA_pos : 0 < T.Q * T.A := Nat.mul_pos T.hQ T.hA
    let x := idx / (T.Q * T.A); let rem := idx % (T.Q * T.A)
    let q := rem / T.A; let a := rem % T.A
    have hx : x < T.X := Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; exact h1)
    have hq : q < T.Q := Nat.div_lt_of_lt_mul (Nat.mod_lt _ hQA_pos)
    have ha : a < T.A := Nat.mod_lt _ T.hA
    have hidx : (x * Ts.Q + q) * Ts.A + a = idx := by
      have h1' := Nat.div_add_mod idx (T.Q * T.A); have h2' := Nat.div_add_mod rem T.A
      dsimp [Ts, scaleLossTable, x, rem, q, a] at *; nlinarith
    have hget := encodeLossTable_entries_get Ts ⟨x, hx⟩ ⟨q, hq⟩ ⟨a, ha⟩
    rw [hidx, ← List.getElem?_eq_getElem h2] at hget
    rw [Option.some.inj hget.symm]
    simp only [List.getElem_map, List.getElem_range]
    rw [← encodeRat_ratRepToRat_of_canonical (ratRepCanonical_mul _ _)]
    congr 1
    rw [ratRepToRat_mul, ratRepToRat_ratToRatRep, hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨a, ha⟩]
  unfold encodeLossTable; rw [hL_eq]; rfl

/-- Boundary note: when off-diagonal zero costs are permitted (stepping outside `M_{L,H}^{metr}`),
    linearly scaling a general binary table by `L` reduces budget `D ∈ (0, 1)` to `L * D < L` while
    preserving fixed-cutpoint `Σ⁰₁`-hardness directly from `hS : BCVIIPromise C`. -/
theorem nonmetric_zero_offdiag_fixed_cut_hard_note (C : ComputableModel) (hS : BCVIIPromise C)
    (L D r0 : ℚ) (hL0 : 0 < L) (hL1 : L ≤ 1) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    L * D < L ∧
    ManyOneReducible C C.Halts
      (fun e => R_J (scaleLossTable L hL0.le hL1
        (permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e)))
        (L * D) (mul_nonneg hL0.le hD0.le) < (r0 : ℝ)) ∧
    (∀ hSm : BCVIIPromise mathlibComputableModel,
      ManyOneReducible mathlibComputableModel mathlibComputableModel.Halts
        (LossTableFixedLt (L * D) r0 (mul_nonneg hL0.le hD0.le))) := by
  have hLD_lt : L * D < L := by nlinarith
  refine ⟨hLD_lt, ?_, ?_⟩
  · obtain ⟨f, hf_comp, hf_spec⟩ := strict_cut_Sigma01_hard_cond C hS D r0 hD0 hD1 hr0
    refine ⟨f, hf_comp, fun e => ?_⟩
    rw [hf_spec e, scaleLossTable_R_J L D hL0 hL1 hD0.le]
  · intro hSm
    obtain ⟨f, hf_comp, hf_spec⟩ := strict_cut_Sigma01_hard_mathlib_cond hSm D r0 hD0 hD1 hr0
    refine ⟨fun e => scaleLossTableCode (ratToRatRep L) (f e),
      (primrec_scaleLossTableCode (ratToRatRep L)).to_comp.comp hf_comp, fun e => ?_⟩
    rw [hf_spec e]
    constructor
    · rintro ⟨T, hT, hlt⟩
      refine ⟨scaleLossTable L hL0.le hL1 T, ?_, ?_⟩
      · rw [← hT]; exact (scaleLossTableCode_eq L hL0.le hL1 T).symm
      · rwa [scaleLossTable_R_J L D hL0 hL1 hD0.le]
    · rintro ⟨Ts, hTs, hlt⟩
      have hdec : (decodeLossTableData (f e)).isSome = true := by
        by_cases hnone : decodeLossTableData (f e) = none
        · have h0 : scaleLossTableCode (ratToRatRep L) (f e) = 0 := by
            dsimp [scaleLossTableCode]; rw [hnone]
          have henc0 : encodeLossTable Ts = 0 := hTs.trans h0
          exfalso
          unfold encodeLossTable at henc0
          have hpair0 : Nat.pair 0 0 = 0 := rfl
          rw [← hpair0, Nat.pair_eq_pair] at henc0
          exact Ts.hX.ne' henc0.1
        · exact Option.isSome_iff_ne_none.mpr hnone
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hdec
      obtain ⟨T, hTeq, _⟩ := decodeLossTableData_some_imp _ d hd
      have hTs_eq : Ts = scaleLossTable L hL0.le hL1 T := by
        apply encodeLossTable_injective
        rw [hTs, hTeq, scaleLossTableCode_eq L hL0.le hL1 T]
      rw [hTs_eq, scaleLossTable_R_J L D hL0 hL1 hD0.le] at hlt
      exact ⟨T, hTeq.symm, hlt⟩

def witnessK2 : LossTable where
  X := 2; Q := 1; A := 2; hX := by norm_num; hQ := by norm_num; hA := by norm_num
  c := fun x _ a => if x.1 = a.1 then 0 else 1
  h_bounds := fun x _ a => by split_ifs <;> norm_num
  h_row_min := fun x _ => ⟨⟨x.1, x.2⟩, by simp⟩

def witnessK3 : LossTable where
  X := 3; Q := 1; A := 3; hX := by norm_num; hQ := by norm_num; hA := by norm_num
  c := fun x _ a => if x.1 = a.1 then 0 else 1
  h_bounds := fun x _ a => by split_ifs <;> norm_num
  h_row_min := fun x _ => ⟨⟨x.1, x.2⟩, by simp⟩

def witnessC4TwoQ : LossTable where
  X := 4; Q := 2; A := 2; hX := by norm_num; hQ := by norm_num; hA := by norm_num
  c := fun x q a => if (if q.1 = 0 then x.1 / 2 else x.1 % 2) = a.1 then 0 else 1
  h_bounds := fun _ _ _ => by split_ifs <;> norm_num
  h_row_min := fun x q => ⟨⟨if q.1 = 0 then x.1 / 2 else x.1 % 2, by
    have hx := x.2; split_ifs <;> omega⟩, by simp⟩

def witnessRhoEasy : LossTable where
  X := 8; Q := 1; A := 2; hX := by norm_num; hQ := by norm_num; hA := by norm_num
  c := fun _ _ a => if a.1 = 0 then 0 else 1
  h_bounds := fun _ _ _ => by split_ifs <;> norm_num
  h_row_min := fun _ _ => ⟨0, by simp⟩

def witnessRhoHard : LossTable where
  X := 8; Q := 1; A := 8; hX := by norm_num; hQ := by norm_num; hA := by norm_num
  c := fun x _ a => if x.1 = a.1 then 0 else 1
  h_bounds := fun _ _ _ => by split_ifs <;> norm_num
  h_row_min := fun x _ => ⟨⟨x.1, x.2⟩, by simp⟩

/-- Exact rational regression witness suite verifying `k2`, `k3`, `c4_two_q` two-scale metrics,
    `(21.5)` midpoint identities, Gate-2 ceiling-slack regression at
    `L_scale = 20, K = 2, M1 = 2, b_U = 979/1000`, and 8-letter separation witness. -/
theorem witness_check_cutpoint_separation :
    let Tk2 := buildTwoScaleMetric witnessK2 (fun _ _ _ => by
      dsimp [witnessK2]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    let Tk3 := buildTwoScaleMetric witnessK3 (fun _ _ _ => by
      dsimp [witnessK3]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    let Tc4 := buildTwoScaleMetric witnessC4TwoQ (fun _ _ _ => by
      dsimp [witnessC4TwoQ]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    (InMetricClassLH (1 / 3) (1 / 2) Tk2 ∧ Tk2.X = 12) ∧
    (InMetricClassLH (1 / 3) (1 / 2) Tk3 ∧ Tk3.X = 18) ∧
    (InMetricClassLH (1 / 3) (1 / 2) Tc4 ∧ Tc4.X = 20) ∧
    (step2Deficit 10 (1 / 10) (19 / 180) + (1 / 4) * (step2Deficit 10 (1 / 10) (19 / 180)) ^ 2 -
        step2Linear 10 (1 / 10) (1 / 4) (19 / 180) = 1 / 64 ∧
      step2Linear 10 (1 / 10) (1 / 4) (1 / 9) = -(1 / 64)) ∧
    (0 ≤ phiExpr 2 3 (1 / 2) (1 / 20) (1 / 20) (979 / 1000) (1 / 10) (1 / 100) (1 / 5) (2 / 5) ∧
      phiExpr 2 3 (1 / 2) (1 / 20) (1 / 20) (979 / 1000) (1 / 10) (1 / 100) (1 / 5) (2 / 5) =
        92969 / 200000 ∧
      (0 : ℝ) ≤ (979 / 1000 : ℝ) + (1 / 100 : ℝ) ∧
      (0 : ℝ) ≤ (979 / 1000 : ℝ) * (1 / 10 : ℝ) + (1 / 100 : ℝ)) ∧
    (let Te := buildTwoScaleMetric witnessRhoEasy (fun _ _ _ => by
        dsimp [witnessRhoEasy]; split_ifs <;> simp) (2 / 5) (3 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
      let Th := buildTwoScaleMetric witnessRhoHard (fun _ _ _ => by
        dsimp [witnessRhoHard]; split_ifs <;> simp) (2 / 5) (3 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
      InMetricClassLH (2 / 5) (3 / 5) Te ∧ InMetricClassLH (2 / 5) (3 / 5) Th ∧
      R_J Te.toLossTable (2 / 5) (by norm_num) ≤ 2 ∧
      (1 - (1 / 4 : ℝ) / (2 / 5 : ℝ)) * log2 (Th.X : ℝ) - 1 ≤
        R_J Th.toLossTable (1 / 4) (by norm_num)) := by
  intro Tk2 Tk3 Tc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := two_scale_metric_is_InMetricClassLH witnessK2 (fun _ _ _ => by
      dsimp [witnessK2]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    exact ⟨h.1, by dsimp [Tk2, buildTwoScaleMetric, witnessK2]; rfl⟩
  · have h := two_scale_metric_is_InMetricClassLH witnessK3 (fun _ _ _ => by
      dsimp [witnessK3]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    exact ⟨h.1, by dsimp [Tk3, buildTwoScaleMetric, witnessK3]; rfl⟩
  · have h := two_scale_metric_is_InMetricClassLH witnessC4TwoQ (fun _ _ _ => by
      dsimp [witnessC4TwoQ]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    exact ⟨h.1, by dsimp [Tc4, buildTwoScaleMetric, witnessC4TwoQ]; rfl⟩
  · constructor
    · rw [(step2_exact_quadratic_identity_21_5 10 (1 / 10) (1 / 4) (19 / 180) (by norm_num)).1]
      unfold step2Deficit; norm_num
    · exact (step2_exact_quadratic_identity_21_5 10 (1 / 10) (1 / 4) 0
        (by norm_num)).2.2.1 (by norm_num)
  · have hphi := step5_caseB_phi_nonneg_symbolic 2 3 (1 / 2) (1 / 20) (1 / 20)
      (979 / 1000) (1 / 10) (1 / 100) (1 / 5) (2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heval : phiExpr 2 3 (1 / 2) (1 / 20) (1 / 20) (979 / 1000) (1 / 10) (1 / 100) (1 / 5)
        (2 / 5) = 92969 / 200000 := by
      unfold phiExpr; norm_num
    exact ⟨hphi, heval, by norm_num, by norm_num⟩
  · intro Te Th
    have he := two_scale_metric_is_InMetricClassLH witnessRhoEasy (fun _ _ _ => by
      dsimp [witnessRhoEasy]; split_ifs <;> simp) (2 / 5) (3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    have hh := two_scale_metric_is_InMetricClassLH witnessRhoHard (fun _ _ _ => by
      dsimp [witnessRhoHard]; split_ifs <;> simp) (2 / 5) (3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    have hTe_mode2 := two_scale_mode2_R_J_le witnessRhoEasy (fun _ _ _ => by
      dsimp [witnessRhoEasy]; split_ifs <;> simp) (2 / 5) (3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
      0 (by norm_num) le_rfl
    have hRho0 : R_J witnessRhoEasy 0 (by norm_num) = 0 := by
      have hfeas : HasJCoverSize witnessRhoEasy 1 0 1 := by
        refine ⟨le_rfl, fun _ => Finset.univ, fun _ => ⟨0, Finset.mem_univ _⟩, fun _ =>
          ⟨fun _ _ => diracSimplex witnessRhoEasy.hA 0, fun x _ q => ?_⟩⟩
        simp [witnessRhoEasy, diracSimplex]
      have hKJ1 : K_J witnessRhoEasy 1 0 (by norm_num) = 1 :=
        le_antisymm (Nat.find_min' (exists_exact_J_cover witnessRhoEasy 1 0 (by norm_num))
          ⟨Nat.one_le_pow 1 witnessRhoEasy.X witnessRhoEasy.hX, hfeas⟩)
          (K_J_ge_one _ _ _ _)
      have hVb0 : V_b witnessRhoEasy 1 0 (by norm_num) = 0 := by
        unfold V_b; rw [hKJ1]; simp
      have hRb0 : R_b witnessRhoEasy 1 0 (by norm_num) = 0 := by
        unfold R_b; rw [hVb0]; simp
      have hge0 : 0 ≤ R_J witnessRhoEasy 0 (by norm_num) := by
        unfold R_J
        refine le_csInf ⟨0, 1, hRb0⟩ ?_
        rintro v ⟨b, rfl⟩
        unfold R_b V_b
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one _ _ _ _)) (by positivity)
      have hle0 : R_J witnessRhoEasy 0 (by norm_num) ≤ 0 := by
        unfold R_J; exact csInf_le ⟨0, by
          rintro v ⟨b, rfl⟩; unfold R_b V_b
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one _ _ _ _)) (by positivity)⟩
          ⟨1, hRb0⟩
      exact le_antisymm hle0 hge0
    have hTe_ub : R_J Te.toLossTable (2 / 5) (by norm_num) ≤ 2 := by
      have h3 : R_J Te.toLossTable ((2 / 5 : ℚ) + (3 / 5 - 2 / 5) * 0) (by norm_num) ≤
          log2 ((2 : ℕ) : ℝ) + R_J witnessRhoEasy 0 (by norm_num) := hTe_mode2
      rw [hRho0, add_zero, Nat.cast_ofNat, log2_two] at h3
      have h3' : R_J Te.toLossTable ((2 / 5 : ℚ) + (3 / 5 - 2 / 5) * 0) (by norm_num) ≤ 2 :=
        le_trans h3 (by norm_num)
      convert h3' using 2
      norm_num
    have hTh_lb := one_price_lower_bound_below_L Th (2 / 5) (3 / 5) hh.1 (1 / 4)
      (by norm_num) (by norm_num)
    exact ⟨he.1, hh.1, hTe_ub, hTh_lb.1⟩

end ExplicitExcludedBoundariesAndWitnesses

end UMT2
