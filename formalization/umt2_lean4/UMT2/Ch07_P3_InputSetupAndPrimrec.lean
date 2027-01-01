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

lemma ch07_primrec_tableDataCost {α : Type*} [Primcodable α]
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

lemma ch07_primrec_ratRepMul {α : Type*} [Primcodable α] {fa fb : α → RatRep}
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
      dsimp only [checkMetricDataLH])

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
    rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨x, Nat.lt_of_lt_of_eq hx T.eq_dim.symm⟩, T.diag_zero]
    have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
    exact h0.symm
  · intro q hq x hx y hy
    rw [ratRepEq_iff]; rw [hdQ] at hq; rw [hdX] at hx hy
    rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨y, Nat.lt_of_lt_of_eq hy T.eq_dim.symm⟩,
      hcost ⟨y, hy⟩ ⟨q, hq⟩ ⟨x, Nat.lt_of_lt_of_eq hx T.eq_dim.symm⟩]
    exact T.symm ⟨x, hx⟩ ⟨y, hy⟩ ⟨q, hq⟩
  · intro q hq x hx y hy z hz
    rw [ratRepLe_iff, ratRepToRat_add]; rw [hdQ] at hq; rw [hdX] at hx hy hz
    rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨z, Nat.lt_of_lt_of_eq hz T.eq_dim.symm⟩,
      hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨y, Nat.lt_of_lt_of_eq hy T.eq_dim.symm⟩,
      hcost ⟨y, hy⟩ ⟨q, hq⟩ ⟨z, Nat.lt_of_lt_of_eq hz T.eq_dim.symm⟩]
    exact T.tri ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨q, hq⟩
  · intro q hq x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      rw [ratRepEq_iff, ratRepEq_iff, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
      rw [hdQ] at hq; rw [hdX] at hx hy
      rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨y, Nat.lt_of_lt_of_eq hy T.eq_dim.symm⟩]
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

private def metricRatLtPred (L H D : ℚ) (x w : ℕ) : Bool :=
  let p := Nat.unpair x
  match decodeLossTableData p.1, decodeRatRep p.2 with
  | some d, some r => checkMetricDataLH L H d && checkRatJCover d (ratToRatRep D) r w
  | _, _ => false

private lemma primrec_and_of {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a && g a) :=
  Primrec.and.comp hf hg

private lemma primrec_metricRatLtPred_chk (L H : ℚ) :
    Primrec (fun p : ((ℕ × ℕ) × LossTableData) × RatRep => checkMetricDataLH L H p.1.2) :=
  (primrec_checkMetricDataLH L H).comp (Primrec.snd.comp Primrec.fst)

private lemma primrec_metricRatLtPred_cov (Drep : RatRep) :
    Primrec (fun p : ((ℕ × ℕ) × LossTableData) × RatRep =>
      checkRatJCover p.1.2 Drep p.2 p.1.1.2) := by
  have hd : Primrec (fun p : ((ℕ × ℕ) × LossTableData) × RatRep => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hD : Primrec (fun _ : ((ℕ × ℕ) × LossTableData) × RatRep => Drep) := Primrec.const Drep
  have hr : Primrec (fun p : ((ℕ × ℕ) × LossTableData) × RatRep => p.2) := Primrec.snd
  have hw : Primrec (fun p : ((ℕ × ℕ) × LossTableData) × RatRep => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have harg : Primrec (fun p : ((ℕ × ℕ) × LossTableData) × RatRep =>
      ((p.1.2, Drep, p.2), p.1.1.2)) :=
    Primrec.pair (Primrec.pair hd (Primrec.pair hD hr)) hw
  have hraw := primrec_checkRatJCover.comp harg
  exact hraw.of_eq (fun _ => rfl)

private lemma primrec_metricRatLtPred_inner (L H : ℚ) (Drep : RatRep) :
    Primrec (fun p : ((ℕ × ℕ) × LossTableData) × RatRep =>
      checkMetricDataLH L H p.1.2 && checkRatJCover p.1.2 Drep p.2 p.1.1.2) :=
  primrec_and_of (primrec_metricRatLtPred_chk L H) (primrec_metricRatLtPred_cov Drep)

private lemma primrec_metricRatLtPred (L H D : ℚ) :
    Primrec₂ (metricRatLtPred L H D) := by
  have h1 : Primrec (fun pw : ℕ × ℕ => decodeLossTableData (Nat.unpair pw.1).1) :=
    primrec_decodeLossTableData.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have h2 : Primrec (fun p : (ℕ × ℕ) × LossTableData =>
      decodeRatRep (Nat.unpair p.1.1).2) :=
    primrec_decodeRatRep.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
  have houter := Primrec.to₂ (Primrec.option_casesOn h2 (Primrec.const false)
    (Primrec.to₂ (primrec_metricRatLtPred_inner L H (ratToRatRep D))))
  have hcore := Primrec.option_casesOn h1 (Primrec.const false) houter
  refine Primrec₂.mk (hcore.of_eq (fun pw => ?_))
  dsimp [metricRatLtPred]
  cases decodeLossTableData (Nat.unpair pw.1).1 <;>
    cases decodeRatRep (Nat.unpair pw.1).2 <;> rfl

/-- Unconditional `Σ⁰₁` membership of `MetricRatLt L H D`. -/
theorem metric_rat_lt_in_Sigma01 (L H D : ℚ)
    (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH1 : H ≤ 1) :
    Sigma01 mathlibComputableModel (MetricRatLt L H D hD0.le) := by
  have hD1 : D ≤ 1 := le_trans hDL.le (le_trans hLH.le hH1)
  let R_m : ℕ → ℕ → Bool := metricRatLtPred L H D
  have hR_prim : Primrec₂ R_m := primrec_metricRatLtPred L H D
  refine ⟨R_m, primrec_to_compPred2 hR_prim, fun x => ?_⟩
  constructor
  · rintro ⟨T, r, hT, rfl, hlt⟩
    obtain ⟨_, hdec, _⟩ := decodeLossTableData_encodeLossTable T.toLossTable
    have hchk := checkMetricDataLH_encodeMetricTable L H T hT hdec
    obtain ⟨w, hw⟩ := (R_J_lt_iff_exists_ratJCover T.toLossTable D hD0 hD1 r _ hdec).mp hlt
    refine ⟨w, ?_⟩
    dsimp [R_m, metricRatLtPred]; rw [Nat.unpair_pair]; dsimp only [encodeMetricTable]
    rw [hdec, decodeRatRep_encodeRat]; simp [hchk, hw]
  · rintro ⟨w, hw⟩
    dsimp [R_m, metricRatLtPred] at hw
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
    have h1 : Primrec (fun x : ℕ => decodeLossTableData (Nat.unpair x).1) :=
      primrec_decodeLossTableData.comp (Primrec.fst.comp Primrec.unpair)
    have h2 : Primrec (fun x : ℕ => decodeRatRep (Nat.unpair x).2) :=
      primrec_decodeRatRep.comp (Primrec.snd.comp Primrec.unpair)
    have hinner : Primrec₂ (fun (p : ℕ × LossTableData) (_ : RatRep) =>
        checkMetricDataLH L H p.2) := by
      refine Primrec₂.mk ?_
      exact (primrec_checkMetricDataLH L H).comp (Primrec.snd.comp Primrec.fst)
    have houter := Primrec.to₂ (Primrec.option_casesOn
      (h2.comp (Primrec.fst : Primrec (fun p : ℕ × LossTableData => p.1)))
      (Primrec.const false) hinner)
    have hval_core := Primrec.option_casesOn h1 (Primrec.const false) houter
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
      dsimp [validMetricPair]; rw [Nat.unpair_pair]; dsimp only [encodeMetricTable]
      rw [hdec, decodeRatRep_encodeRat]; exact hchk
    have hn : R_lt (Nat.pair (encodeMetricTable T) (encodeRat r)) w = false := by
      by_contra h
      have h' : R_lt (Nat.pair (encodeMetricTable T) (encodeRat r)) w = true :=
        Bool.eq_true_of_not_eq_false h
      obtain ⟨T', r', _, heq, hlt⟩ :=
        (hR_lt_spec (Nat.pair (encodeMetricTable T) (encodeRat r))).mpr ⟨w, h'⟩
      have hp := Nat.pair_eq_pair.mp heq
      have hTeq : T'.toLossTable = T.toLossTable :=
        encodeLossTable_injective (by simpa only [encodeMetricTable] using hp.1.symm)
      have hreq := encodeRat_injective hp.2
      rw [hTeq, ← hreq] at hlt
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
    · simp only [Bool.false_eq_true, ↓reduceIte]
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
      refine ⟨List.mem_cons_self, trivial, fun z hz hlt => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · exact absurd (lt_trans hlt (hpw.1 z hzt)) (lt_irrefl z)

private lemma ch07_pairwise_lt_range (N : ℕ) : List.Pairwise (· < ·) (List.range N) := by
  induction N with
  | zero => simp
  | succ _ ih =>
    rw [List.range_succ, List.pairwise_append]
    exact ⟨ih, by simp, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact List.mem_range.mp ha⟩

lemma minNatBelow_spec (N : ℕ) (p : ℕ → Bool) (hex : ∃ m < N, p m = true) :
    let k := minNatBelow N p
    k < N ∧ p k = true ∧ ∀ j < k, p j = false := by
  have hpw := ch07_pairwise_lt_range N
  obtain ⟨m, hm, hpm⟩ := hex
  have h := foldr_min_aux N p (List.range N) hpw ⟨m, List.mem_range.mpr hm, hpm⟩
  dsimp at h
  exact ⟨List.mem_range.mp h.1, h.2.1, fun j hj =>
    h.2.2 j (List.mem_range.mpr (lt_trans hj (List.mem_range.mp h.1))) hj⟩

/-- Computable ceiling of `2 ^ ((a / b) * m)` via bounded `Nat` root search. -/
def ceilPow2Root (a b m : ℕ) : ℕ :=
  minNatBelow (2 ^ (a * m) + 1) (fun k => decide (1 ≤ k ∧ 2 ^ (a * m) ≤ k ^ b))

private lemma primrec_ceilPow2Root_of {α : Type*} [Primcodable α] {fa fb fm : α → ℕ}
    (ha : Primrec fa) (hb : Primrec fb) (hm : Primrec fm) :
    Primrec (fun x => ceilPow2Root (fa x) (fb x) (fm x)) := by
  unfold ceilPow2Root
  have hN : Primrec (fun x => 2 ^ (fa x * fm x) + 1) :=
    Primrec.succ.comp (primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp ha hm))
  have hp : Primrec₂ (fun (x : α) (k : ℕ) =>
      decide (1 ≤ k ∧ 2 ^ (fa x * fm x) ≤ k ^ fb x)) := by
    refine Primrec₂.mk ?_
    have h1 : Primrec (fun z : α × ℕ => decide (1 ≤ z.2)) :=
      (PrimrecRel.decide Primrec.nat_le).comp (Primrec.const 1) Primrec.snd
    have h2 : Primrec (fun z : α × ℕ => decide (2 ^ (fa z.1 * fm z.1) ≤ z.2 ^ fb z.1)) :=
      (PrimrecRel.decide Primrec.nat_le).comp
        (primrec_nat_pow.comp (Primrec.const 2)
          (Primrec.nat_mul.comp (ha.comp Primrec.fst) (hm.comp Primrec.fst)))
        (primrec_nat_pow.comp Primrec.snd (hb.comp Primrec.fst))
    exact (Primrec.and.comp h1 h2).of_eq (fun z => by
      by_cases h1b : 1 ≤ z.2 <;> by_cases h2b : 2 ^ (fa z.1 * fm z.1) ≤ z.2 ^ fb z.1 <;>
        simp [h1b, h2b])
  exact primrec_minNatBelow hN hp

lemma primrec_ceilPow2Root :
    Primrec (fun s : (ℕ × ℕ) × ℕ => ceilPow2Root s.1.1 s.1.2 s.2) :=
  primrec_ceilPow2Root_of (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd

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
  have hk_min : k = minNatBelow (M + 1) (fun k => decide (1 ≤ k ∧ M ≤ k ^ b)) := rfl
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
      have hkm1_false := hspec.2.2 (k - 1) (lt_of_lt_of_eq (Nat.sub_lt hk_pos Nat.one_pos) hk_min)
      have hkm1_lt : (k - 1) ^ b < M := by
        by_contra hge
        have ht : decide (1 ≤ k - 1 ∧ M ≤ (k - 1) ^ b) = true :=
          decide_eq_true ⟨by omega, not_lt.mp hge⟩
        rw [ht] at hkm1_false; simp at hkm1_false
      have hmul_lt : (2 * (k - 1)) ^ b < 2 ^ b * M := by
        rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_left hkm1_lt (pow_pos (by omega) b)
      have hk_le : k ≤ 2 * (k - 1) := by omega
      have hnat : k ^ b < 2 ^ (b + a * m) :=
        lt_of_le_of_lt (Nat.pow_le_pow_left hk_le b)
          (by calc (2 * (k - 1)) ^ b < 2 ^ b * M := hmul_lt
              _ = 2 ^ (b + a * m) := by dsimp [M]; rw [pow_add])
      have hnatR : ((k ^ b : ℕ) : ℝ) ≤ ((2 ^ (b + a * m) : ℕ) : ℝ) := by
        exact_mod_cast hnat.le
      have hlog := log2_le_log2 (Nat.cast_pos.mpr (pow_pos hk_pos b)) hnatR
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
    let zXp := sXp.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))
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
    simp only [hKM, hmul, ↓reduceIte]; cases decodeLossTableData p.2 <;> simp

lemma twoScaleEquiv_symm_coord (Xbin K M1 Abin : ℕ) (hK : 0 < K) (hM1 : 0 < M1)
    (i : Fin (Xbin * K * M1 + Abin * K)) :
    (i.1 < Xbin * K * M1 →
      ∃ (hi : i.1 < Xbin * K * M1),
        (twoScaleEquiv Xbin K M1 Abin).symm i =
          Sum.inl ((⟨(i.1 / M1) / K, by
              have h1 : i.1 / M1 < Xbin * K := by rw [Nat.div_lt_iff_lt_mul hM1]; exact hi
              rw [Nat.div_lt_iff_lt_mul hK]; exact h1⟩,
            ⟨(i.1 / M1) % K, Nat.mod_lt _ hK⟩), ⟨i.1 % M1, Nat.mod_lt _ hM1⟩)) ∧
    (∀ hge : Xbin * K * M1 ≤ i.1,
      (twoScaleEquiv Xbin K M1 Abin).symm i =
        Sum.inr (⟨(i.1 - Xbin * K * M1) / K, by
            have _hi_lt := i.2
            have h1 : i.1 - Xbin * K * M1 < Abin * K := by omega
            rw [Nat.div_lt_iff_lt_mul hK]; exact h1⟩,
          ⟨(i.1 - Xbin * K * M1) % K, Nat.mod_lt _ hK⟩)) := by
  constructor
  · intro hi
    refine ⟨hi, ?_⟩
    have hi_eq : i = Fin.castAdd (Abin * K) ⟨i.1, hi⟩ := rfl
    conv_lhs => rw [hi_eq]
    simp only [twoScaleEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm]
    rfl
  · intro hge
    have hi_lt := i.2
    have hk : i.1 - Xbin * K * M1 < Abin * K := by omega
    have hi_eq : i = Fin.natAdd (Xbin * K * M1) ⟨i.1 - Xbin * K * M1, hk⟩ := by
      ext; simp only [Fin.val_natAdd]; omega
    conv_lhs => rw [hi_eq]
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
    rw [ratRepEq_iff, hce]; simp [ratRepToRat]
  by_cases hu : (iL / M1) % K = jR % K
  · by_cases hc0 : ratRepEq (tableDataCost (ρ.X, ρ.Q, ρ.A, rs) ((iL / M1) / K) q (jR / K))
        (false, 0, 1) = true
    · simp [hu, hc0, hreq.mp hc0, ratRepToRat_ratToRatRep]
    · have hc0' : ρ.c _ _ _ ≠ 0 := fun h => hc0 (hreq.mpr h)
      simp [hu, hc0, hc0', ratRepToRat_ratToRatRep]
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
    have hi_lt : i < Tp.X :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm Tp.Q Tp.X]; exact h1)
    have hq_lt : q < Tp.Q :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hQX_pos)
    have hj_lt : j < Tp.X := Nat.mod_lt _ Tp.hX
    have hidx_eq : (i * Tp.Q + q) * Tp.A + j = idx := by
      have h1' := Nat.div_add_mod idx (Tp.Q * Tp.X); have h2' := Nat.div_add_mod rem Tp.X
      have hAeq : Tp.A = Tp.X := Tp.eq_dim; dsimp [i, rem, q, j] at *; rw [hAeq]; nlinarith
    have hget_rhs := encodeLossTable_entries_get Tp.toLossTable
      ⟨i, hi_lt⟩ ⟨q, hq_lt⟩ ⟨j, Nat.lt_of_lt_of_eq hj_lt Tp.eq_dim.symm⟩
    dsimp only at hget_rhs
    rw [hidx_eq, List.getElem?_eq_getElem h2] at hget_rhs
    rw [Option.some.inj hget_rhs]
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
    · simp [hij, ratRepToRat]
    · have hij_fin : (twoScaleEquiv ρ.X K M1 ρ.A).symm ⟨i, hi_lt⟩ ≠
          (twoScaleEquiv ρ.X K M1 ρ.A).symm ⟨j, hj_lt⟩ :=
        fun h => hij (congrArg Fin.val ((twoScaleEquiv ρ.X K M1 ρ.A).symm.injective h))
      simp only [hij, hij_fin, ↓reduceIte]
      by_cases hiL : i < ρ.X * K * M1
      · obtain ⟨_, hsi⟩ := hci.1 hiL
        by_cases hjL : j < ρ.X * K * M1
        · obtain ⟨_, hsj⟩ := hcj.1 hjL; rw [hsi, hsj]; simp [hiL, hjL, ratRepToRat_ratToRatRep]
        · have hj_ge : ρ.X * K * M1 ≤ j := not_lt.mp hjL
          have hjR : j - ρ.X * K * M1 < ρ.A * K := by
            have := hj_lt; dsimp [Tp, buildTwoScaleMetric] at this; omega
          rw [hsi, hcj.2 hj_ge]; simp only [hiL, hjL, ↓reduceIte]
          exact twoScaleEntry_cross_eq ρ L H K M1 rs hcost hK hM1 i q (j - ρ.X * K * M1)
            hiL hq_lt hjR
      · have hi_ge : ρ.X * K * M1 ≤ i := not_lt.mp hiL
        have hiR : i - ρ.X * K * M1 < ρ.A * K := by
          have := hi_lt; dsimp [Tp, buildTwoScaleMetric] at this; omega
        by_cases hjL : j < ρ.X * K * M1
        · obtain ⟨_, hsj⟩ := hcj.1 hjL
          rw [hci.2 hi_ge, hsj]; simp only [hiL, hjL, ↓reduceIte]
          exact twoScaleEntry_cross_eq ρ L H K M1 rs hcost hK hM1 j q (i - ρ.X * K * M1)
            hjL hq_lt hiR
        · rw [hci.2 hi_ge, hcj.2 (not_lt.mp hjL)]; simp [hiL, hjL, ratRepToRat_ratToRatRep]
  unfold encodeMetricTable encodeLossTable; dsimp only
  have hL_eq' :
      (List.range ((ρ.X * K * M1 + ρ.A * K) * ρ.Q * (ρ.X * K * M1 + ρ.A * K))).map
        (fun idx => encodeRatRep (twoScaleEntryRatRep (ρ.X, ρ.Q, ρ.A, rs)
          (ratToRatRep L) (ratToRatRep H) K M1
          (idx / (ρ.Q * (ρ.X * K * M1 + ρ.A * K)))
          (idx % (ρ.Q * (ρ.X * K * M1 + ρ.A * K)) / (ρ.X * K * M1 + ρ.A * K))
          (idx % (ρ.Q * (ρ.X * K * M1 + ρ.A * K)) % (ρ.X * K * M1 + ρ.A * K)))) =
      ((List.finRange Tp.X).map fun x => ((List.finRange Tp.Q).map fun q =>
        (List.finRange Tp.A).map fun a => encodeRat (Tp.c x q a)).foldr (· ++ ·) []).foldr
        (· ++ ·) [] := hL_eq
  rw [hL_eq']; rfl

lemma ratRepCanonical_add (a b : RatRep) : ratRepCanonical (ratRepAdd a b) = true :=
  ratRepAdd_canonical a b

lemma ratRepCanonical_sub (a b : RatRep) : ratRepCanonical (ratRepSub a b) = true := by
  unfold ratRepSub; exact ratRepCanonical_add _ _

lemma ratRepCanonical_mul (a b : RatRep) : ratRepCanonical (ratRepMul a b) = true := by
  unfold ratRepMul; exact ratRepCanonical_normRatRep _ _ _

lemma ratRepCanonical_div (a b : RatRep) : ratRepCanonical (ratRepDiv a b) = true := by
  unfold ratRepDiv
  split_ifs
  · rfl
  · exact ratRepCanonical_mul _ _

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
  no_convex_entropy : ∀ (P0 : ℚ) (L_nat t e : ℕ), 2 ≤ P0 → 0 < L_nat → 0 < t →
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
  exact primrec_ceilPow2Root_of
    (Primrec.fst.comp (Primrec.snd.comp hck))
    (Primrec.snd.comp (Primrec.snd.comp hck))
    (primrec_step6MScale p q d err)

private lemma primrec_step6M1Val (p q d : ℕ) (err : ℚ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6M1Val p q d err z.1.1 z.1.2 z.2) := by
  unfold step6M1Val; dsimp only
  have hcm := primrec_step6CMRep p q
  exact primrec_ceilPow2Root_of
    (Primrec.fst.comp (Primrec.snd.comp hcm))
    (Primrec.snd.comp (Primrec.snd.comp hcm))
    (primrec_step6MScale p q d err)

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


end InputCutpointCompleteness

end UMT2
