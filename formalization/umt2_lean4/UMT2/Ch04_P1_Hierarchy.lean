/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch04_P0_Coding
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Field

/-!
# UMT-2 Chapter 4 Part 1: Unconditional Arithmetic Hierarchy Upper Bounds
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Section 2: Unconditional Arithmetic Hierarchy Upper Bounds (§7.1, §8.4, §20.1) -/

section ArithmeticHierarchyUpper

/-- Exact integer-power equivalence for `R_J T D < r` (§7.1). -/
theorem R_J_lt_iff_exists_pow (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (r : ℚ) :
    R_J T D hD0 < (r : ℝ) ↔
      0 < r ∧ ∃ b : ℕ+, K_J T b D hD0 ^ r.den < 2 ^ (b.1 * r.num.natAbs) := by
  have hord := rate_ordering_and_fekete T D hD0 hD1
  have hRJ_nn : 0 ≤ R_J T D hD0 := hord.1
  constructor
  · intro hlt
    have hr_posR : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt hRJ_nn hlt
    have hr_pos : 0 < r := Rat.cast_pos.mp hr_posR
    refine ⟨hr_pos, ?_⟩
    have hbdd : BddBelow (Set.range (fun b : ℕ+ => log2 (K_J T b D hD0 : ℝ) / (b.1 : ℝ))) :=
      ⟨0, by
        rintro _ ⟨b, rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T b D hD0))
          (Nat.cast_nonneg _)⟩
    have hex : ∃ b : ℕ+, log2 (K_J T b D hD0 : ℝ) / (b.1 : ℝ) < (r : ℝ) := by
      by_contra hno
      push Not at hno
      have hle : (r : ℝ) ≤ R_J T D hD0 := le_ciInf hno
      linarith
    obtain ⟨b, hb⟩ := hex
    refine ⟨b, ?_⟩
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
    have hr_eq : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
      have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      have hnat : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
      have hrQ : r = ((r.num.natAbs : ℚ) / (r.den : ℚ)) := by
        rw [← Int.cast_natCast, hnat, Rat.num_div_den]
      conv_lhs => rw [hrQ]
      push_cast
      rfl
    rw [div_lt_iff₀ hb_pos, hr_eq] at hb
    have hb2 : (r.den : ℝ) * log2 (K_J T b D hD0 : ℝ) < (b.1 : ℝ) * (r.num.natAbs : ℝ) := by
      have := mul_lt_mul_of_pos_right hb hden_pos
      field_simp [hden_pos.ne'] at this ⊢
      linarith
    have hK_pos : (0 : ℝ) < (K_J T b D hD0 : ℝ) := Nat.cast_pos.mpr (K_J_ge_one T b D hD0)
    have hlog_lhs : (r.den : ℝ) * log2 (K_J T b D hD0 : ℝ) =
        log2 ((K_J T b D hD0 ^ r.den : ℕ) : ℝ) := by
      unfold log2
      rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    have hlog_rhs : (b.1 : ℝ) * (r.num.natAbs : ℝ) =
        log2 ((2 ^ (b.1 * r.num.natAbs) : ℕ) : ℝ) := by
      unfold log2
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
      have := log_two_pos.ne'
      field
    rw [hlog_lhs, hlog_rhs] at hb2
    have hlog_lt : Real.log ((K_J T b D hD0 ^ r.den : ℕ) : ℝ) <
        Real.log ((2 ^ (b.1 * r.num.natAbs) : ℕ) : ℝ) := by
      unfold log2 at hb2
      exact (div_lt_div_iff_of_pos_right log_two_pos).mp hb2
    have hpow_ltR : ((K_J T b D hD0 ^ r.den : ℕ) : ℝ) <
        ((2 ^ (b.1 * r.num.natAbs) : ℕ) : ℝ) :=
      (Real.log_lt_log_iff (by exact_mod_cast pow_pos (K_J_ge_one T b D hD0) r.den)
        (by positivity)).mp hlog_lt
    exact_mod_cast hpow_ltR
  · rintro ⟨hr_pos, b, hpow_lt⟩
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
    have hr_eq : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
      have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      have hnat : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
      have hrQ : r = ((r.num.natAbs : ℚ) / (r.den : ℚ)) := by
        rw [← Int.cast_natCast, hnat, Rat.num_div_den]
      conv_lhs => rw [hrQ]
      push_cast
      rfl
    have hpow_ltR : ((K_J T b D hD0 ^ r.den : ℕ) : ℝ) <
        ((2 ^ (b.1 * r.num.natAbs) : ℕ) : ℝ) := by exact_mod_cast hpow_lt
    have hlog_lt : Real.log ((K_J T b D hD0 ^ r.den : ℕ) : ℝ) <
        Real.log ((2 ^ (b.1 * r.num.natAbs) : ℕ) : ℝ) :=
      Real.log_lt_log (by exact_mod_cast pow_pos (K_J_ge_one T b D hD0) r.den) hpow_ltR
    have hlog2_lt : (r.den : ℝ) * log2 (K_J T b D hD0 : ℝ) < (b.1 : ℝ) * (r.num.natAbs : ℝ) := by
      unfold log2
      rw [Nat.cast_pow, Real.log_pow] at hlog_lt
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul] at hlog_lt
      have hdiv := (div_lt_div_iff_of_pos_right log_two_pos).mpr hlog_lt
      have hrhs : (b.1 : ℝ) * (r.num.natAbs : ℝ) * Real.log 2 / Real.log 2 =
          (b.1 : ℝ) * (r.num.natAbs : ℝ) := by
        field_simp [log_two_pos.ne']
      rw [hrhs] at hdiv
      linarith [show (r.den : ℝ) * (Real.log (K_J T b D hD0 : ℝ) / Real.log 2) =
        (r.den : ℝ) * Real.log (K_J T b D hD0 : ℝ) / Real.log 2 by ring]
    have hrate_lt : log2 (K_J T b D hD0 : ℝ) / (b.1 : ℝ) < (r : ℝ) := by
      rw [div_lt_iff₀ hb_pos, hr_eq, div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
      linarith
    have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_J T b' D hD0 : ℝ) / (b'.1 : ℝ))) :=
      ⟨0, by
        rintro _ ⟨b', rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T b' D hD0))
          (Nat.cast_nonneg _)⟩
    exact lt_of_le_of_lt (ciInf_le hbdd b) hrate_lt

lemma R_J_ge_iff_forall_pow (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (r : ℚ) :
    (r : ℝ) ≤ R_J T D hD0 ↔
      r ≤ 0 ∨ ∀ b : ℕ+, 2 ^ (b.1 * r.num.natAbs) ≤ K_J T b D hD0 ^ r.den := by
  rw [← not_lt, R_J_lt_iff_exists_pow T D hD0 hD1 r]
  push Not
  constructor
  · intro h
    by_cases hr : 0 < r
    · right; exact h hr
    · left; exact le_of_not_gt hr
  · intro h hr
    rcases h with hle | hall
    · exact False.elim (not_le_of_gt hr hle)
    · exact hall

/-- Budget-continuity bound for `R_J` via `R_J_time_sharing_convex` at `D₁ = 0`. -/
lemma R_J_le_add_lip_budget (T : LossTable) {D δ : ℚ} (hD0 : 0 < D) (_hD1 : D ≤ 1)
    (hδ0 : 0 ≤ δ) (hδD : δ ≤ D) :
    R_J T (D - δ) (sub_nonneg.mpr hδD) ≤
      R_J T D hD0.le + ((δ : ℝ) / (D : ℝ)) * log2 (T.X : ℝ) := by
  let lam : ℚ := δ / D
  have hlam0 : 0 ≤ lam := div_nonneg hδ0 hD0.le
  have hlam1 : lam ≤ 1 := (div_le_one hD0).mpr hδD
  have hmix : lam * 0 + (1 - lam) * D = D - δ := by
    dsimp [lam]
    field_simp [hD0.ne']
    ring
  have hconv := R_J_time_sharing_convex T 0 D lam le_rfl hD0.le hlam0 hlam1
  have hnn : 0 ≤ lam * 0 + (1 - lam) * D := by rw [hmix]; exact sub_nonneg.mpr hδD
  have hmix' : (1 - lam) * D = D - δ := by linarith [hmix]
  have hconv' : R_J T (D - δ) (sub_nonneg.mpr hδD) ≤
      (lam : ℝ) * R_J T 0 le_rfl + ((1 - lam : ℚ) : ℝ) * R_J T D hD0.le := by
    simpa [hmix'] using hconv
  have h0_le : R_J T 0 le_rfl ≤ log2 (T.X : ℝ) := by
    have ho := rate_ordering_and_fekete T 0 le_rfl zero_le_one
    linarith [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2]
  have hD_nn : 0 ≤ R_J T D hD0.le := R_J_nonneg T D hD0.le
  have h1mlam_le : ((1 - lam : ℚ) : ℝ) ≤ 1 := by exact_mod_cast (sub_le_self 1 hlam0)
  have hterm1 : (lam : ℝ) * R_J T 0 le_rfl ≤ ((δ : ℝ) / (D : ℝ)) * log2 (T.X : ℝ) := by
    have hlamR : (lam : ℝ) = (δ : ℝ) / (D : ℝ) := by push_cast [lam]; rfl
    rw [hlamR]
    exact mul_le_mul_of_nonneg_left h0_le (div_nonneg (Rat.cast_nonneg.mpr hδ0)
      (Rat.cast_pos.mpr hD0).le)
  have hterm2 : ((1 - lam : ℚ) : ℝ) * R_J T D hD0.le ≤ R_J T D hD0.le := by
    calc
      ((1 - lam : ℚ) : ℝ) * R_J T D hD0.le ≤ 1 * R_J T D hD0.le :=
        mul_le_mul_of_nonneg_right h1mlam_le hD_nn
      _ = R_J T D hD0.le := one_mul _
  linarith

/-- Check action-sum normalization across all labels, questions, and coordinates. -/
def checkRatJCoverSums (K Qb b A N : ℕ) (decL : List ℕ) : Bool :=
  allRange K (fun k =>
    allRange Qb (fun q =>
      allRange b (fun i =>
        decide (sumRange A (fun a => decL.getD (((k * Qb + q) * b + i) * A + a) 0) = N))))

/-- Compute block cost of `(u, q)` under `covL, decL`. -/
def checkRatJCoverRowCost (d : LossTableData) (b Qb N u q : ℕ)
    (covL decL : List ℕ) : RatRep :=
  let k := covL.getD u 0
  ratSumRange b (fun i =>
    let xi := digitAt d.1 u i
    let qi := digitAt d.2.1 q i
    ratSumRange d.2.2.1 (fun a =>
      let cnt := decL.getD (((k * Qb + q) * b + i) * d.2.2.1 + a) 0
      ratRepMul (false, cnt, N) (tableDataCost d xi qi a)))

/-- Check block feasibility `lhs ≤ b * D` across all `(u, q)`. -/
def checkRatJCoverFeas (d : LossTableData) (D : RatRep) (b Qb N : ℕ)
    (covL decL : List ℕ) : Bool :=
  allRange (d.1 ^ b) (fun u =>
    allRange Qb (fun q =>
      ratRepLe (checkRatJCoverRowCost d b Qb N u q covL decL) (ratRepMul (false, b, 1) D)))

/-- Check a rational `J`-cover witness `w` for `(d, D, r)` using pure `ℕ`/`RatRep` arithmetic. -/
def checkRatJCover (d : LossTableData) (D r : RatRep) (w : ℕ) : Bool :=
  let X := d.1
  let Q := d.2.1
  let A := d.2.2.1
  let p1 := Nat.unpair w
  let b := p1.1 + 1
  let p2 := Nat.unpair p1.2
  let K := p2.1
  let p3 := Nat.unpair p2.2
  let N := p3.1 + 1
  let p4 := Nat.unpair p3.2
  let covL := decodeNatList p4.1
  let decL := decodeNatList p4.2
  let Xb := X ^ b
  let Qb := Q ^ b
  ratRepLt (false, 0, 1) r &&
  decide (1 ≤ K) &&
  decide (K ^ r.2.2 < 2 ^ (b * r.2.1)) &&
  decide (covL.length = Xb) &&
  decide (decL.length = K * Qb * b * A) &&
  allRange Xb (fun u => decide (covL.getD u 0 < K)) &&
  checkRatJCoverSums K Qb b A N decL &&
  checkRatJCoverFeas d D b Qb N covL decL

private lemma primrec_checkRatJCoverSums :
    Primrec (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      checkRatJCoverSums p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) := by
  let P := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ
  have hK : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hQb : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec (fun p : P => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hA : Primrec (fun p : P => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hN : Primrec (fun p : P => p.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hdecL : Primrec (fun p : P => p.2) := Primrec.snd
  have hsumA : Primrec₂ (fun (q : (P × ℕ) × ℕ) (i : ℕ) =>
      decide (sumRange q.1.1.1.2.2.2.1 (fun a =>
        q.1.1.2.getD (((q.1.2 * q.1.1.1.2.1 + q.2) * q.1.1.1.2.2.1 + i) *
          q.1.1.1.2.2.2.1 + a) 0) = q.1.1.1.2.2.2.2)) := by
    refine Primrec₂.mk ?_
    have qp : Primrec (fun r : ((P × ℕ) × ℕ) × ℕ => r.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have qk : Primrec (fun r : ((P × ℕ) × ℕ) × ℕ => r.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have qq : Primrec (fun r : ((P × ℕ) × ℕ) × ℕ => r.1.2) := Primrec.snd.comp Primrec.fst
    have qi : Primrec (fun r : ((P × ℕ) × ℕ) × ℕ => r.2) := Primrec.snd
    have hsum : Primrec (fun r : ((P × ℕ) × ℕ) × ℕ =>
        sumRange r.1.1.1.1.2.2.2.1 (fun a =>
          r.1.1.1.2.getD (((r.1.1.2 * r.1.1.1.1.2.1 + r.1.2) * r.1.1.1.1.2.2.1 + r.2) *
            r.1.1.1.1.2.2.2.1 + a) 0)) := by
      refine primrec_sumRange (hA.comp qp) (Primrec₂.mk ?_)
      have sr : Primrec (fun s : (((P × ℕ) × ℕ) × ℕ) × ℕ => s.1) := Primrec.fst
      have hidx := Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp
              (Primrec.nat_add.comp
                (Primrec.nat_mul.comp (qk.comp sr) (hQb.comp (qp.comp sr))) (qq.comp sr))
              (hb.comp (qp.comp sr)))
            (qi.comp sr))
          (hA.comp (qp.comp sr)))
        Primrec.snd
      exact (Primrec.list_getD 0).comp (hdecL.comp (qp.comp sr)) hidx
    exact (PrimrecRel.decide Primrec.eq).comp hsum (hN.comp qp)
  exact primrec_allRange hK (Primrec₂.mk (
    primrec_allRange (hQb.comp Primrec.fst) (Primrec₂.mk (
      primrec_allRange (hb.comp (Primrec.fst.comp Primrec.fst)) hsumA))))

private lemma primrec_checkRatJCoverRowCost :
    Primrec (fun p : (LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) =>
      checkRatJCoverRowCost p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
        p.1.2.2.2.2.2 p.2.1 p.2.2) := by
  let P := (LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
  have hd : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hQb : Primrec (fun p : P => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hN : Primrec (fun p : P => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hu : Primrec (fun p : P => p.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hq : Primrec (fun p : P => p.1.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hcovL : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hdecL : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hX : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp hd
  have hQ : Primrec (fun p : P => p.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hd)
  have hA : Primrec (fun p : P => p.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hd))
  have hterm : Primrec₂ (fun (r : P × ℕ) (a : ℕ) =>
      let k := r.1.2.1.getD r.1.1.2.2.2.2.1 0
      let cnt := r.1.2.2.getD (((k * r.1.1.2.2.1 + r.1.1.2.2.2.2.2) * r.1.1.2.1 + r.2) *
        r.1.1.1.2.2.1 + a) 0
      ratRepMul (false, cnt, r.1.1.2.2.2.1) (tableDataCost r.1.1.1
        (digitAt r.1.1.1.1 r.1.1.2.2.2.2.1 r.2)
        (digitAt r.1.1.1.2.1 r.1.1.2.2.2.2.2 r.2) a)) := by
    refine Primrec₂.mk ?_
    have sp : Primrec (fun s : (P × ℕ) × ℕ => s.1.1) := Primrec.fst.comp Primrec.fst
    have si : Primrec (fun s : (P × ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
    have hk := (Primrec.list_getD 0).comp (hcovL.comp sp) (hu.comp sp)
    have hidx := Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hk (hQb.comp sp)) (hq.comp sp))
            (hb.comp sp))
          si)
        (hA.comp sp))
      Primrec.snd
    have hcnt := (Primrec.list_getD 0).comp (hdecL.comp sp) hidx
    have hprob := Primrec.pair (Primrec.const false) (Primrec.pair hcnt (hN.comp sp))
    have hxi := primrec_digitAt.comp (Primrec.pair (hX.comp sp) (Primrec.pair (hu.comp sp) si))
    have hqi := primrec_digitAt.comp (Primrec.pair (hQ.comp sp) (Primrec.pair (hq.comp sp) si))
    have hcost := primrec_tableDataCost.comp (Primrec.pair (hd.comp sp)
      (Primrec.pair hxi (Primrec.pair hqi Primrec.snd)))
    exact primrec_ratRepMul.comp hprob hcost
  exact primrec_ratSumRange hb (Primrec₂.mk (primrec_ratSumRange (hA.comp Primrec.fst) hterm))

private lemma primrec_checkRatJCoverFeas :
    Primrec (fun p : (LossTableData × RatRep × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) =>
      checkRatJCoverFeas p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2) := by
  let P := (LossTableData × RatRep × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
  have hd : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hD : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec (fun p : P => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hQb : Primrec (fun p : P => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hN : Primrec (fun p : P => p.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hcovL : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hdecL : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hXb : Primrec (fun p : P => p.1.1.1 ^ p.1.2.2.1) :=
    primrec_nat_pow.comp (Primrec.fst.comp hd) hb
  have hpair : Primrec₂ (fun (r : P × ℕ) (q : ℕ) =>
      ratRepLe (checkRatJCoverRowCost r.1.1.1 r.1.1.2.2.1 r.1.1.2.2.2.1 r.1.1.2.2.2.2
        r.2 q r.1.2.1 r.1.2.2) (ratRepMul (false, r.1.1.2.2.1, 1) r.1.1.2.1)) := by
    refine Primrec₂.mk ?_
    have sp : Primrec (fun s : (P × ℕ) × ℕ => s.1.1) := Primrec.fst.comp Primrec.fst
    have su : Primrec (fun s : (P × ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
    have sq : Primrec (fun s : (P × ℕ) × ℕ => s.2) := Primrec.snd
    have hlhs := primrec_checkRatJCoverRowCost.comp (Primrec.pair
      (Primrec.pair (hd.comp sp) (Primrec.pair (hb.comp sp) (Primrec.pair (hQb.comp sp)
        (Primrec.pair (hN.comp sp) (Primrec.pair su sq)))))
      (Primrec.pair (hcovL.comp sp) (hdecL.comp sp)))
    have hrhs := primrec_ratRepMul.comp
      (Primrec.pair (Primrec.const false) (Primrec.pair (hb.comp sp) (Primrec.const 1)))
      (hD.comp sp)
    exact primrec_ratRepLe.comp hlhs hrhs
  exact primrec_allRange hXb (Primrec₂.mk (primrec_allRange (hQb.comp Primrec.fst) hpair))

private lemma primrec_checkRatJCoverCovLt :
    Primrec (fun p : (ℕ × ℕ) × List ℕ =>
      allRange p.1.2 (fun u => decide (p.2.getD u 0 < p.1.1))) :=
  primrec_allRange (Primrec.snd.comp Primrec.fst) (Primrec₂.mk (
    (PrimrecRel.decide Primrec.nat_lt).comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))

lemma primrec_checkRatJCover :
    Primrec (fun p : (LossTableData × RatRep × RatRep) × ℕ =>
      checkRatJCover p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold checkRatJCover
  let P := (LossTableData × RatRep × RatRep) × ℕ
  have hd : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hD : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hr : Primrec (fun p : P => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hw : Primrec (fun p : P => p.2) := Primrec.snd
  have hX : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp hd
  have hQ : Primrec (fun p : P => p.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hd)
  have hA : Primrec (fun p : P => p.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hd))
  have hp1 : Primrec (fun p : P => Nat.unpair p.2) := Primrec.unpair.comp hw
  have hb : Primrec (fun p : P => (Nat.unpair p.2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp hp1)
  have hp2 : Primrec (fun p : P => Nat.unpair (Nat.unpair p.2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp1)
  have hK : Primrec (fun p : P => (Nat.unpair (Nat.unpair p.2).2).1) := Primrec.fst.comp hp2
  have hp3 : Primrec (fun p : P => Nat.unpair (Nat.unpair (Nat.unpair p.2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp2)
  have hN : Primrec (fun p : P =>
      (Nat.unpair (Nat.unpair (Nat.unpair p.2).2).2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp hp3)
  have hp4 : Primrec (fun p : P =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair p.2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp3)
  have hcovL : Primrec (fun p : P => decodeNatList
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair p.2).2).2).2).1) :=
    primrec_decodeNatList.comp (Primrec.fst.comp hp4)
  have hdecL : Primrec (fun p : P => decodeNatList
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair p.2).2).2).2).2) :=
    primrec_decodeNatList.comp (Primrec.snd.comp hp4)
  have hXb : Primrec (fun p : P => p.1.1.1 ^ ((Nat.unpair p.2).1 + 1)) :=
    primrec_nat_pow.comp hX hb
  have hQb : Primrec (fun p : P => p.1.1.2.1 ^ ((Nat.unpair p.2).1 + 1)) :=
    primrec_nat_pow.comp hQ hb
  have hc1 := primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) hr
  have hc2 := (PrimrecRel.decide Primrec.nat_le).comp (Primrec.const 1) hK
  have hc3 := (PrimrecRel.decide Primrec.nat_lt).comp
    (primrec_nat_pow.comp hK (Primrec.snd.comp (Primrec.snd.comp hr)))
    (primrec_nat_pow.comp (Primrec.const 2)
      (Primrec.nat_mul.comp hb (Primrec.fst.comp (Primrec.snd.comp hr))))
  have hc4 := (PrimrecRel.decide Primrec.eq).comp (Primrec.list_length.comp hcovL) hXb
  have hc5 := (PrimrecRel.decide Primrec.eq).comp (Primrec.list_length.comp hdecL)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hK hQb) hb) hA)
  have hc6 := primrec_checkRatJCoverCovLt.comp (Primrec.pair (Primrec.pair hK hXb) hcovL)
  have hc7 := primrec_checkRatJCoverSums.comp (Primrec.pair
    (Primrec.pair hK (Primrec.pair hQb (Primrec.pair hb (Primrec.pair hA hN)))) hdecL)
  have hc8 := primrec_checkRatJCoverFeas.comp (Primrec.pair
    (Primrec.pair hd (Primrec.pair hD (Primrec.pair hb (Primrec.pair hQb hN))))
    (Primrec.pair hcovL hdecL))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4) hc5) hc6) hc7) hc8

lemma R_J_lt_iff_exists_ratJCover (T : LossTable) (D : ℚ) (hD0 : 0 < D) (hD1 : D ≤ 1)
    (r : ℚ) (d : LossTableData) (hd : decodeLossTableData (encodeLossTable T) = some d) :
    R_J T D hD0.le < (r : ℝ) ↔
      ∃ w : ℕ, checkRatJCover d (ratToRatRep D) (ratToRatRep r) w = true := by
  obtain ⟨T', hT'_eq, hX, hQ, hA, hcost⟩ := decodeLossTableData_some_imp _ d hd
  have hc_eq : ∀ (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A),
      ratRepToRat (tableDataCost d x.1 q.1 a.1) = T.c x q a := by
    obtain ⟨rs, hdec, _, hcost0⟩ := decodeLossTableData_encodeLossTable T
    rw [hdec] at hd
    simp only [Option.some.injEq] at hd
    subst hd
    exact hcost0
  have hd_X : d.1 = T.X := by
    obtain ⟨rs, hdec, _, _⟩ := decodeLossTableData_encodeLossTable T
    rw [hdec] at hd; simp only [Option.some.injEq] at hd; subst hd; rfl
  have hd_Q : d.2.1 = T.Q := by
    obtain ⟨rs, hdec, _, _⟩ := decodeLossTableData_encodeLossTable T
    rw [hdec] at hd; simp only [Option.some.injEq] at hd; subst hd; rfl
  have hd_A : d.2.2.1 = T.A := by
    obtain ⟨rs, hdec, _, _⟩ := decodeLossTableData_encodeLossTable T
    rw [hdec] at hd; simp only [Option.some.injEq] at hd; subst hd; rfl
  clear T' hT'_eq hX hQ hA hcost
  constructor
  · intro hlt
    obtain ⟨hr_pos, _⟩ := (R_J_lt_iff_exists_pow T D hD0.le hD1 r).mp hlt
    -- Choose rational `δ > 0` with `δ ≤ D` and `(δ / D) * log2 T.X < (r - R_J T D) / 2`
    have hgap_pos : 0 < (r : ℝ) - R_J T D hD0.le := sub_pos.mpr hlt
    have hX_ge1 : (1 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast T.hX
    have hlogX_nn : 0 ≤ log2 (T.X : ℝ) := log2_nonneg hX_ge1
    have hD_posR : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD0
    obtain ⟨m_d : ℕ, hm_d⟩ := exists_nat_gt ((log2 (T.X : ℝ) + 1) / ((r : ℝ) - R_J T D hD0.le))
    let m_d' : ℕ := max m_d 1
    have hm_d'_pos : 0 < m_d' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℚ := D / (m_d' : ℚ)
    have hδ_pos : 0 < δ := div_pos hD0 (Nat.cast_pos.mpr hm_d'_pos)
    have hδ_le_D : δ ≤ D := by
      dsimp [δ]
      exact div_le_self hD0.le (by exact_mod_cast (le_max_right m_d 1 : 1 ≤ m_d'))
    have hlip := R_J_le_add_lip_budget T hD0 hD1 hδ_pos.le hδ_le_D
    have herr_lt : ((δ : ℝ) / (D : ℝ)) * log2 (T.X : ℝ) < (r : ℝ) - R_J T D hD0.le := by
      have hδD : (δ : ℝ) / (D : ℝ) = 1 / (m_d' : ℝ) := by
        dsimp [δ]
        push_cast
        field_simp [hD_posR.ne']
      rw [hδD]
      have hm_lt : (log2 (T.X : ℝ) + 1) / ((r : ℝ) - R_J T D hD0.le) < (m_d' : ℝ) :=
        lt_of_lt_of_le hm_d (by exact_mod_cast le_max_left m_d 1)
      have hm_posR : (0 : ℝ) < (m_d' : ℝ) := Nat.cast_pos.mpr hm_d'_pos
      have hmul : log2 (T.X : ℝ) + 1 < (m_d' : ℝ) * ((r : ℝ) - R_J T D hD0.le) :=
        (div_lt_iff₀ hgap_pos).mp hm_lt
      have h1 : (1 / (m_d' : ℝ)) * log2 (T.X : ℝ) ≤ (log2 (T.X : ℝ) + 1) / (m_d' : ℝ) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (by linarith) hm_posR.le
      have h2 : (log2 (T.X : ℝ) + 1) / (m_d' : ℝ) < (r : ℝ) - R_J T D hD0.le :=
        (div_lt_iff₀' hm_posR).mpr hmul
      exact lt_of_le_of_lt h1 h2
    have hRJ_D' : R_J T (D - δ) (sub_nonneg.mpr hδ_le_D) < (r : ℝ) := by linarith
    have hD'_le1 : D - δ ≤ 1 := by linarith
    obtain ⟨_, b, hb_pow⟩ :=
      (R_J_lt_iff_exists_pow T (D - δ) (sub_nonneg.mpr hδ_le_D) hD'_le1 r).mp hRJ_D'
    let K := K_J T b (D - δ) (sub_nonneg.mpr hδ_le_D)
    obtain ⟨_, hK1, cov, hcov, hfeas⟩ := K_J_spec T b (D - δ) (sub_nonneg.mpr hδ_le_D)
    -- Pick `N : ℕ+` with `(T.A : ℚ) ≤ (N : ℚ) * δ`
    obtain ⟨N0 : ℕ, hN0⟩ := exists_nat_ge ((T.A : ℚ) / δ)
    let N : ℕ := max N0 1
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hNA : (T.A : ℚ) / (N : ℚ) ≤ δ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have h1 : (T.A : ℚ) / δ ≤ (N : ℚ) := le_trans hN0 (by exact_mod_cast le_max_left N0 1)
      calc
        (T.A : ℚ) = ((T.A : ℚ) / δ) * δ := by field_simp [hδ_pos.ne']
        _ ≤ (N : ℚ) * δ := mul_le_mul_of_nonneg_right h1 hδ_pos.le
        _ = δ * (N : ℚ) := mul_comm _ _
    -- Build `covL : List ℕ` of length `T.X ^ b.1`
    let labelOf : Word T.X b.1 → Fin K := fun u => Classical.choose (hcov u)
    let covL : List ℕ := (List.range (T.X ^ b.1)).map (fun u_idx =>
      (labelOf (natToTuple T.hX b.1 u_idx)).1)
    -- Build rounded rational counts for each `(k, q_idx, i, a)`
    let decOf : Fin K → JDecoder T b.1 := fun k => Classical.choose (hfeas k)
    let countFn : ℕ → ℕ := fun idx =>
      let a := idx % T.A
      let rem1 := idx / T.A
      let i := rem1 % b.1
      let rem2 := rem1 / b.1
      let q_idx := rem2 % (T.Q ^ b.1)
      let k := rem2 / (T.Q ^ b.1)
      if hk : k < K then
        let q := natToTuple T.hQ b.1 q_idx
        let i' : Fin b.1 := ⟨i, Nat.mod_lt _ b.2⟩
        let probs := (decOf ⟨k, hk⟩ q i').probs
        if ha0 : a = 0 then
          N - ∑ a' : Fin T.A, if a'.1 = 0 then 0 else Nat.floor ((N : ℝ) * probs a')
        else if ha : a < T.A then
          Nat.floor ((N : ℝ) * probs ⟨a, ha⟩)
        else 0
      else 0
    let decL : List ℕ := (List.range (K * T.Q ^ b.1 * b.1 * T.A)).map countFn
    let w := Nat.pair (b.1 - 1) (Nat.pair K
      (Nat.pair (N - 1) (Nat.pair (encodeNatList covL) (encodeNatList decL))))
    refine ⟨w, ?_⟩
    unfold checkRatJCover checkRatJCoverSums checkRatJCoverFeas checkRatJCoverRowCost
    dsimp only
    have hw_b : (Nat.unpair w).1 + 1 = b.1 := by
      dsimp [w]; simp only [Nat.unpair_pair]; exact Nat.sub_add_cancel b.2
    have hw_K : (Nat.unpair (Nat.unpair w).2).1 = K := by
      dsimp [w]; simp only [Nat.unpair_pair]
    have hw_N : (Nat.unpair (Nat.unpair (Nat.unpair w).2).2).1 + 1 = N := by
      dsimp [w]; simp only [Nat.unpair_pair]; exact Nat.sub_add_cancel hN_pos
    have hw_cov : decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair
        (Nat.unpair w).2).2).2).1 = covL := by
      dsimp [w]; simp only [Nat.unpair_pair, decodeNatList_encodeNatList]
    have hw_dec : decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair
        (Nat.unpair w).2).2).2).2 = decL := by
      dsimp [w]; simp only [Nat.unpair_pair, decodeNatList_encodeNatList]
    simp only [Bool.and_eq_true, decide_eq_true_eq, allRange_eq_true]
    rw [hw_b, hw_K, hw_N, hw_cov, hw_dec, hd_X, hd_Q, hd_A]
    have hr_lt : ratRepLt (false, 0, 1) (ratToRatRep r) = true := by
      rw [ratRepLt_iff, ratRepToRat_ratToRatRep]
      simpa [ratRepToRat] using hr_pos
    have hr_den : (ratToRatRep r).2.2 = r.den := rfl
    have hr_num : (ratToRatRep r).2.1 = r.num.natAbs := rfl
    have hcov_len : covL.length = T.X ^ b.1 := by simp [covL]
    have hdec_len : decL.length = K * T.Q ^ b.1 * b.1 * T.A := by simp [decL]
    have hcov_lt : ∀ u < T.X ^ b.1, covL.getD u 0 < K := by
      intro u hu
      have hget : covL.getD u 0 = (labelOf (natToTuple T.hX b.1 u)).1 := by
        simp [covL, List.getD_eq_getElem?_getD, List.getElem?_range hu]
      rw [hget]
      exact (labelOf _).2
    have hidx_decomp : ∀ (k q_idx i a : ℕ), k < K → q_idx < T.Q ^ b.1 → i < b.1 → a < T.A →
        let idx := ((k * T.Q ^ b.1 + q_idx) * b.1 + i) * T.A + a
        idx < K * T.Q ^ b.1 * b.1 * T.A ∧
        idx % T.A = a ∧
        (idx / T.A) % b.1 = i ∧
        ((idx / T.A) / b.1) % (T.Q ^ b.1) = q_idx ∧
        ((idx / T.A) / b.1) / (T.Q ^ b.1) = k := by
      intro k q_idx i a hk hq hi ha idx
      have h1 : k * T.Q ^ b.1 + q_idx < K * T.Q ^ b.1 := by
        have : (k + 1) * T.Q ^ b.1 ≤ K * T.Q ^ b.1 := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at this; omega
      have h2 : (k * T.Q ^ b.1 + q_idx) * b.1 + i < K * T.Q ^ b.1 * b.1 := by
        have : ((k * T.Q ^ b.1 + q_idx) + 1) * b.1 ≤ K * T.Q ^ b.1 * b.1 :=
          Nat.mul_le_mul_right _ h1
        rw [Nat.succ_mul] at this; omega
      have h3 : idx < K * T.Q ^ b.1 * b.1 * T.A := by
        have : (((k * T.Q ^ b.1 + q_idx) * b.1 + i) + 1) * T.A ≤ K * T.Q ^ b.1 * b.1 * T.A :=
          Nat.mul_le_mul_right _ h2
        rw [Nat.succ_mul] at this; omega
      have hd1 : idx / T.A = (k * T.Q ^ b.1 + q_idx) * b.1 + i := by
        dsimp [idx]
        rw [Nat.add_comm (((k * T.Q ^ b.1 + q_idx) * b.1 + i) * T.A) a,
          Nat.add_mul_div_right a ((k * T.Q ^ b.1 + q_idx) * b.1 + i) T.hA,
          Nat.div_eq_of_lt ha, zero_add]
      have hm1 : idx % T.A = a := by
        dsimp [idx]
        rw [Nat.add_comm (((k * T.Q ^ b.1 + q_idx) * b.1 + i) * T.A) a,
          Nat.add_mul_mod_self_right a ((k * T.Q ^ b.1 + q_idx) * b.1 + i) T.A,
          Nat.mod_eq_of_lt ha]
      have hd2 : (idx / T.A) / b.1 = k * T.Q ^ b.1 + q_idx := by
        rw [hd1, Nat.add_comm ((k * T.Q ^ b.1 + q_idx) * b.1) i,
          Nat.add_mul_div_right i (k * T.Q ^ b.1 + q_idx) b.2,
          Nat.div_eq_of_lt hi, zero_add]
      have hm2 : (idx / T.A) % b.1 = i := by
        rw [hd1, Nat.add_comm ((k * T.Q ^ b.1 + q_idx) * b.1) i,
          Nat.add_mul_mod_self_right i (k * T.Q ^ b.1 + q_idx) b.1,
          Nat.mod_eq_of_lt hi]
      have hd3 : ((idx / T.A) / b.1) / T.Q ^ b.1 = k := by
        rw [hd2, Nat.add_comm (k * T.Q ^ b.1) q_idx,
          Nat.add_mul_div_right q_idx k (pow_pos T.hQ b.1),
          Nat.div_eq_of_lt hq, zero_add]
      have hm3 : ((idx / T.A) / b.1) % T.Q ^ b.1 = q_idx := by
        rw [hd2, Nat.add_comm (k * T.Q ^ b.1) q_idx,
          Nat.add_mul_mod_self_right q_idx k (T.Q ^ b.1),
          Nat.mod_eq_of_lt hq]
      exact ⟨h3, hm1, hm2, hm3, hd3⟩
    have hcount_val : ∀ (k q_idx i a : ℕ) (hk : k < K) (hq : q_idx < T.Q ^ b.1)
        (hi : i < b.1) (ha : a < T.A),
        decL.getD (((k * T.Q ^ b.1 + q_idx) * b.1 + i) * T.A + a) 0 =
          let probs := (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q_idx) ⟨i, hi⟩).probs
          if a = 0 then N - ∑ a' : Fin T.A, if a'.1 = 0 then 0 else Nat.floor ((N : ℝ) * probs a')
          else Nat.floor ((N : ℝ) * probs ⟨a, ha⟩) := by
      intro k q_idx i a hk hq hi ha
      obtain ⟨hlt, hm1, hm2, hm3, hd3⟩ := hidx_decomp k q_idx i a hk hq hi ha
      have hget : decL.getD (((k * T.Q ^ b.1 + q_idx) * b.1 + i) * T.A + a) 0 =
          countFn (((k * T.Q ^ b.1 + q_idx) * b.1 + i) * T.A + a) := by
        simp [decL, List.getD_eq_getElem?_getD, List.getElem?_range hlt]
      rw [hget]
      let idx := ((k * T.Q ^ b.1 + q_idx) * b.1 + i) * T.A + a
      change countFn idx = _
      dsimp [countFn]
      have hk' : (idx / T.A / b.1) / (T.Q ^ b.1) < K := by rw [hd3]; exact hk
      rw [dite_eq_left_of_eq_true (eq_true hk')]
      have hk_fin : (⟨(idx / T.A / b.1) / (T.Q ^ b.1), hk'⟩ : Fin K) = ⟨k, hk⟩ :=
        Fin.ext hd3
      have hi_fin : (⟨(idx / T.A) % b.1, Nat.mod_lt _ b.2⟩ : Fin b.1) = ⟨i, hi⟩ :=
        Fin.ext hm2
      rw [hk_fin, hi_fin, hm3, hm1]
      by_cases ha0 : a = 0
      · simp [ha0]
      · simp [ha0, ha]
    have hsum_floor_le : ∀ (k q_idx i : ℕ) (hk : k < K) (hq : q_idx < T.Q ^ b.1) (hi : i < b.1),
        (∑ a' : Fin T.A, if a'.1 = 0 then 0 else
          Nat.floor ((N : ℝ) * (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q_idx) ⟨i, hi⟩).probs a'))
        ≤ N := by
      intro k q_idx i hk hq hi
      let s := decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q_idx) ⟨i, hi⟩
      have hleR : ((∑ a' : Fin T.A, if a'.1 = 0 then 0 else
          Nat.floor ((N : ℝ) * s.probs a') : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        calc
          ∑ a' : Fin T.A, (if a'.1 = 0 then (0 : ℝ) else
              ((Nat.floor ((N : ℝ) * s.probs a') : ℕ) : ℝ))
              ≤ ∑ a' : Fin T.A, (N : ℝ) * s.probs a' := by
                refine Finset.sum_le_sum (fun a' _ => ?_)
                by_cases ha0 : a'.1 = 0
                · simp [ha0, mul_nonneg (Nat.cast_nonneg N) (s.nonneg a')]
                · simp only [ha0, ↓reduceIte]
                  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (s.nonneg a'))
          _ = (N : ℝ) * ∑ a' : Fin T.A, s.probs a' := (Finset.mul_sum _ _ _).symm
          _ = (N : ℝ) := by rw [s.sum_one, mul_one]
      exact_mod_cast hleR
    have hsum_eq_N : ∀ k < K, ∀ q < T.Q ^ b.1, ∀ i < b.1,
        sumRange T.A (fun a => decL.getD (((k * T.Q ^ b.1 + q) * b.1 + i) * T.A + a) 0) = N := by
      intro k hk q hq i hi
      rw [sumRange_eq_fin_sum]
      have heq_f : ∀ a : Fin T.A,
          decL.getD (((k * T.Q ^ b.1 + q) * b.1 + i) * T.A + a.1) 0 =
            let probs := (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q) ⟨i, hi⟩).probs
            if a.1 = 0 then
              N - ∑ a' : Fin T.A, if a'.1 = 0 then 0 else Nat.floor ((N : ℝ) * probs a')
            else Nat.floor ((N : ℝ) * probs a) := by
        intro a
        exact hcount_val k q i a.1 hk hq hi a.2
      simp_rw [heq_f]
      let a0 : Fin T.A := ⟨0, T.hA⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)]
      have ha0_eq : (if a0.1 = 0 then
          N - ∑ a' : Fin T.A, if a'.1 = 0 then 0 else
            Nat.floor ((N : ℝ) * (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q) ⟨i, hi⟩).probs a')
          else Nat.floor ((N : ℝ) *
            (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q) ⟨i, hi⟩).probs a0)) =
          N - ∑ a' : Fin T.A, if a'.1 = 0 then 0 else
            Nat.floor ((N : ℝ) *
              (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q) ⟨i, hi⟩).probs a') := by
        simp [a0]
      have hrest_eq : ∑ x ∈ Finset.univ.erase a0,
          (if x.1 = 0 then
            N - ∑ a' : Fin T.A, if a'.1 = 0 then 0 else
              Nat.floor ((N : ℝ) * (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q) ⟨i, hi⟩).probs a')
            else Nat.floor ((N : ℝ) *
              (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q) ⟨i, hi⟩).probs x)) =
          ∑ a' : Fin T.A, if a'.1 = 0 then 0 else
            Nat.floor ((N : ℝ) * (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q) ⟨i, hi⟩).probs a') := by
        rw [← Finset.add_sum_erase Finset.univ (fun a' : Fin T.A => if a'.1 = 0 then 0 else
            Nat.floor ((N : ℝ) * (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q) ⟨i, hi⟩).probs a'))
            (Finset.mem_univ a0)]
        have h0' : (if a0.1 = 0 then 0 else
            Nat.floor ((N : ℝ) * (decOf ⟨k, hk⟩ (natToTuple T.hQ b.1 q) ⟨i, hi⟩).probs a0)) = 0 :=
          by simp [a0]
        rw [h0', zero_add]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hx0 : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        simp [hx0]
      rw [ha0_eq, hrest_eq]
      exact Nat.sub_add_cancel (hsum_floor_le k q i hk hq hi)
    have hcost_ok : ∀ u < T.X ^ b.1, ∀ q < T.Q ^ b.1,
        ratRepLe (ratSumRange b.1 (fun i =>
          ratSumRange T.A (fun a =>
            ratRepMul (false,
              decL.getD (((covL.getD u 0 * T.Q ^ b.1 + q) * b.1 + i) * T.A + a) 0, N)
              (tableDataCost d (digitAt T.X u i) (digitAt T.Q q i) a))))
          (ratRepMul (false, b.1, 1) (ratToRatRep D)) = true := by
      intro u hu q hq
      rw [ratRepLe_iff, ratRepToRat_mul, ratRepToRat_ratToRatRep, ratRepToRat_ratSumRange]
      have hrhs_eq : ratRepToRat (false, b.1, 1) * D = (b.1 : ℚ) * D := by
        simp [ratRepToRat]
      rw [hrhs_eq]
      have hcov_u : covL.getD u 0 = (labelOf (natToTuple T.hX b.1 u)).1 := by
        simp [covL, List.getD_eq_getElem?_getD, List.getElem?_range hu]
      let k_fin := labelOf (natToTuple T.hX b.1 u)
      have hk_mem : natToTuple T.hX b.1 u ∈ cov k_fin := Classical.choose_spec (hcov _)
      have hfeas_k := Classical.choose_spec (hfeas k_fin)
        (natToTuple T.hX b.1 u) hk_mem (natToTuple T.hQ b.1 q)
      have hlhs_leR :
          ((∑ i : Fin b.1, ratRepToRat (ratSumRange T.A (fun a =>
            ratRepMul (false,
              decL.getD (((covL.getD u 0 * T.Q ^ b.1 + q) * b.1 + i.1) * T.A + a) 0, N)
              (tableDataCost d (digitAt T.X u i.1) (digitAt T.Q q i.1) a))) : ℚ) : ℝ) ≤
          (b.1 : ℝ) * (D : ℝ) := by
        push_cast
        have hstep_i : ∀ i : Fin b.1,
            ((ratRepToRat (ratSumRange T.A (fun a =>
              ratRepMul (false,
                decL.getD (((covL.getD u 0 * T.Q ^ b.1 + q) * b.1 + i.1) * T.A + a) 0, N)
                (tableDataCost d (digitAt T.X u i.1) (digitAt T.Q q i.1) a))) : ℚ) : ℝ) ≤
            (∑ a : Fin T.A, (decOf k_fin (natToTuple T.hQ b.1 q) i).probs a *
              (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a : ℝ)) + (δ : ℝ) := by
          intro i
          rw [ratRepToRat_ratSumRange]
          push_cast
          let s := decOf k_fin (natToTuple T.hQ b.1 q) i
          have hterm_eq : ∀ a : Fin T.A,
              ((ratRepToRat (ratRepMul (false,
                decL.getD (((covL.getD u 0 * T.Q ^ b.1 + q) * b.1 + i.1) * T.A + a.1) 0, N)
                (tableDataCost d (digitAt T.X u i.1) (digitAt T.Q q i.1) a.1)) : ℚ) : ℝ) =
              ((decL.getD (((k_fin.1 * T.Q ^ b.1 + q) * b.1 + i.1) * T.A + a.1) 0 : ℝ) /
                (N : ℝ)) *
                (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a : ℝ) := by
            intro a
            rw [hcov_u, ratRepToRat_mul]
            have hce := hc_eq (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a
            have hxi : (natToTuple T.hX b.1 u i).1 = digitAt T.X u i.1 := rfl
            have hqi : (natToTuple T.hQ b.1 q i).1 = digitAt T.Q q i.1 := rfl
            rw [hxi, hqi] at hce
            rw [hce]
            have hp : ratRepToRat (false,
                decL.getD (((k_fin.1 * T.Q ^ b.1 + q) * b.1 + i.1) * T.A + a.1) 0, N) =
                (decL.getD (((k_fin.1 * T.Q ^ b.1 + q) * b.1 + i.1) * T.A + a.1) 0 : ℚ) /
                  (N : ℚ) := by
              simp [ratRepToRat, hN_pos.ne']
            rw [hp]
            push_cast
            rfl
          simp_rw [hterm_eq]
          let a0 : Fin T.A := ⟨0, T.hA⟩
          have ha0_cnt :
              (decL.getD (((k_fin.1 * T.Q ^ b.1 + q) * b.1 + i.1) * T.A + a0.1) 0 : ℝ) /
                (N : ℝ) ≤ s.probs a0 + (T.A : ℝ) / (N : ℝ) := by
            have hc0 := hcount_val k_fin.1 q i.1 a0.1 k_fin.2 hq i.2 a0.2
            simp only [a0, ↓reduceIte] at hc0
            rw [hc0]
            have hsub : N - ∑ a' : Fin T.A, (if a'.1 = 0 then 0 else
                Nat.floor ((N : ℝ) * s.probs a')) ≤ N := Nat.sub_le _ _
            have hle_sum :
                ((N - ∑ a' : Fin T.A, (if a'.1 = 0 then 0 else
                  Nat.floor ((N : ℝ) * s.probs a')) : ℕ) : ℝ) =
                (N : ℝ) - ∑ a' : Fin T.A, (if a'.1 = 0 then (0 : ℝ) else
                  ((Nat.floor ((N : ℝ) * s.probs a') : ℕ) : ℝ)) := by
              rw [Nat.cast_sub (hsum_floor_le k_fin.1 q i.1 k_fin.2 hq i.2)]
              push_cast
              rfl
            rw [hle_sum]
            have hfloor_lower :
                ∑ a' : Fin T.A, (if a'.1 = 0 then (0 : ℝ) else ((N : ℝ) * s.probs a' - 1)) ≤
                ∑ a' : Fin T.A, (if a'.1 = 0 then (0 : ℝ) else
                  ((Nat.floor ((N : ℝ) * s.probs a') : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum (fun a' _ => ?_)
              by_cases ha'0 : a'.1 = 0
              · simp [ha'0]
              · simp only [ha'0, ↓reduceIte]
                linarith [Nat.lt_floor_add_one ((N : ℝ) * s.probs a')]
            have hsum_s :
                ∑ a' : Fin T.A, (if a'.1 = 0 then (0 : ℝ) else ((N : ℝ) * s.probs a' - 1)) =
                (N : ℝ) * (1 - s.probs a0) - ((T.A : ℝ) - 1) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)]
              have h0' : (if a0.1 = 0 then (0 : ℝ) else (N : ℝ) * s.probs a0 - 1) = 0 := by
                simp [a0]
              rw [h0', zero_add]
              have hcongr : ∑ x ∈ Finset.univ.erase a0,
                  (if x.1 = 0 then (0 : ℝ) else (N : ℝ) * s.probs x - 1) =
                  ∑ x ∈ Finset.univ.erase a0, ((N : ℝ) * s.probs x - 1) := by
                refine Finset.sum_congr rfl (fun x hx => ?_)
                have hx0 : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
                simp [hx0]
              rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_fin, nsmul_eq_mul,
                mul_one]
              have hrest_probs : ∑ x ∈ Finset.univ.erase a0, s.probs x = 1 - s.probs a0 := by
                have := Finset.add_sum_erase Finset.univ s.probs (Finset.mem_univ a0)
                linarith [s.sum_one]
              rw [hrest_probs, Nat.cast_sub T.hA, Nat.cast_one]
            have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
            rw [div_le_iff₀ hN_posR]
            have hmul_rhs : (s.probs a0 + (T.A : ℝ) / (N : ℝ)) * (N : ℝ) =
                (N : ℝ) * s.probs a0 + (T.A : ℝ) := by
              field_simp [hN_posR.ne']
            rw [hmul_rhs]
            linarith
          have hrest_cnt : ∀ a : Fin T.A, a ≠ a0 →
              (decL.getD (((k_fin.1 * T.Q ^ b.1 + q) * b.1 + i.1) * T.A + a.1) 0 : ℝ) /
                (N : ℝ) ≤ s.probs a := by
            intro a ha_ne
            have ha_nz : a.1 ≠ 0 := fun h => ha_ne (Fin.ext h)
            have hca := hcount_val k_fin.1 q i.1 a.1 k_fin.2 hq i.2 a.2
            simp only [ha_nz, ↓reduceIte] at hca
            rw [hca]
            have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
            rw [div_le_iff₀ hN_posR, mul_comm (s.probs a) (N : ℝ)]
            exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (s.nonneg a))
          calc
            ∑ a : Fin T.A,
                ((decL.getD (((k_fin.1 * T.Q ^ b.1 + q) * b.1 + i.1) * T.A + a.1) 0 : ℝ) /
                  (N : ℝ)) * (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a : ℝ)
                ≤ ∑ a : Fin T.A,
                    ((if a = a0 then s.probs a0 + (T.A : ℝ) / (N : ℝ) else s.probs a) *
                      (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a : ℝ)) := by
                  refine Finset.sum_le_sum (fun a _ => ?_)
                  refine mul_le_mul_of_nonneg_right ?_
                    (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1)
                  by_cases ha : a = a0
                  · subst ha; simpa using ha0_cnt
                  · simp only [ha, ↓reduceIte]; exact hrest_cnt a ha
            _ = (∑ a : Fin T.A, s.probs a *
                  (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a : ℝ)) +
                ((T.A : ℝ) / (N : ℝ)) *
                  (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a0 : ℝ) := by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)]
                  have h1 : ∑ x ∈ Finset.univ.erase a0,
                      (if x = a0 then s.probs a0 + (T.A : ℝ) / (N : ℝ) else s.probs x) *
                        (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) x : ℝ) =
                      ∑ x ∈ Finset.univ.erase a0, s.probs x *
                        (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) x : ℝ) := by
                    refine Finset.sum_congr rfl (fun x hx => ?_)
                    simp [(Finset.mem_erase.mp hx).1]
                  rw [h1]
                  have h2 := Finset.add_sum_erase Finset.univ
                    (fun a => s.probs a *
                      (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a : ℝ))
                    (Finset.mem_univ a0)
                  simp only [↓reduceIte]
                  linarith
            _ ≤ (∑ a : Fin T.A, s.probs a *
                  (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a : ℝ)) +
                (δ : ℝ) := by
                  have hc_le1 : (T.c (natToTuple T.hX b.1 u i)
                      (natToTuple T.hQ b.1 q i) a0 : ℝ) ≤ 1 := by
                    exact_mod_cast (T.h_bounds _ _ _).2
                  have hNA_R : (T.A : ℝ) / (N : ℝ) ≤ (δ : ℝ) := by
                    have h := Rat.cast_le (K := ℝ).mpr hNA
                    push_cast at h
                    exact h
                  have hmul : ((T.A : ℝ) / (N : ℝ)) *
                      (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a0 : ℝ) ≤
                      (δ : ℝ) := by
                    calc
                      ((T.A : ℝ) / (N : ℝ)) *
                          (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a0 : ℝ)
                          ≤ ((T.A : ℝ) / (N : ℝ)) * 1 :=
                            mul_le_mul_of_nonneg_left hc_le1 (by positivity)
                      _ = (T.A : ℝ) / (N : ℝ) := mul_one _
                      _ ≤ (δ : ℝ) := hNA_R
                  linarith
        calc
          ∑ i : Fin b.1,
              ((ratRepToRat (ratSumRange T.A (fun a =>
                ratRepMul (false,
                  decL.getD (((covL.getD u 0 * T.Q ^ b.1 + q) * b.1 + i.1) * T.A + a) 0, N)
                  (tableDataCost d (digitAt T.X u i.1) (digitAt T.Q q i.1) a))) : ℚ) : ℝ)
              ≤ ∑ i : Fin b.1, ((∑ a : Fin T.A, (decOf k_fin (natToTuple T.hQ b.1 q) i).probs a *
                  (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a : ℝ)) + (δ : ℝ)) :=
                Finset.sum_le_sum (fun i _ => hstep_i i)
          _ = (∑ i : Fin b.1, ∑ a : Fin T.A, (decOf k_fin (natToTuple T.hQ b.1 q) i).probs a *
                  (T.c (natToTuple T.hX b.1 u i) (natToTuple T.hQ b.1 q i) a : ℝ)) +
                (b.1 : ℝ) * (δ : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ ≤ (b.1 : ℝ) * ((D - δ : ℚ) : ℝ) + (b.1 : ℝ) * (δ : ℝ) := by linarith
          _ = (b.1 : ℝ) * (D : ℝ) := by push_cast; ring
      exact_mod_cast hlhs_leR
    refine ⟨⟨⟨⟨⟨⟨⟨hr_lt, hK1⟩, ?_⟩, hcov_len⟩, hdec_len⟩, hcov_lt⟩, hsum_eq_N⟩, hcost_ok⟩
    rw [hr_den, hr_num]
    exact hb_pow
  · rintro ⟨w, hw⟩
    unfold checkRatJCover checkRatJCoverSums checkRatJCoverFeas checkRatJCoverRowCost at hw
    dsimp only at hw
    set p1 := Nat.unpair w
    set b_nat := p1.1 + 1
    set p2 := Nat.unpair p1.2
    set K := p2.1
    set p3 := Nat.unpair p2.2
    set N := p3.1 + 1
    set p4 := Nat.unpair p3.2
    set covL := decodeNatList p4.1
    set decL := decodeNatList p4.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, allRange_eq_true] at hw
    rcases hw with ⟨⟨⟨⟨⟨⟨⟨hr_lt, hK1⟩, hpow_lt⟩, hcov_len⟩, hdec_len⟩, hcov_lt⟩, hsum_N⟩, hfeas_chk⟩
    rw [hd_X] at hcov_len
    rw [hd_Q, hd_A] at hdec_len hsum_N
    rw [hd_X] at hcov_lt
    rw [hd_X, hd_Q, hd_A] at hfeas_chk
    have hr_pos : 0 < r := by
      rw [ratRepLt_iff, ratRepToRat_ratToRatRep] at hr_lt
      simpa [ratRepToRat] using hr_lt
    let b : ℕ+ := ⟨b_nat, Nat.succ_pos p1.1⟩
    have hK_pos : 0 < K := hK1
    let cov : Fin K → Finset (Word T.X b.1) := fun k =>
      Finset.univ.filter (fun u => covL.getD (tupleToNat T.X b.1 u) 0 = k.1)
    have hcov_all : ∀ u : Word T.X b.1, ∃ k : Fin K, u ∈ cov k := by
      intro u
      have hu_lt : tupleToNat T.X b.1 u < T.X ^ b.1 := tupleToNat_lt T.hX b.1 u
      have hk_lt : covL.getD (tupleToNat T.X b.1 u) 0 < K := hcov_lt _ hu_lt
      refine ⟨⟨covL.getD (tupleToNat T.X b.1 u) 0, hk_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hdec_feas : ∀ k : Fin K, ∃ dec : JDecoder T b.1, IsJFeasible T b D (cov k) dec := by
      intro k
      let dec : JDecoder T b.1 := fun q i =>
        let q_idx := tupleToNat T.Q b.1 q
        { probs := fun a =>
            (decL.getD (((k.1 * T.Q ^ b.1 + q_idx) * b.1 + i.1) * T.A + a.1) 0 : ℝ) / (N : ℝ)
          nonneg := fun a => by positivity
          sum_one := by
            let q_idx := tupleToNat T.Q b.1 q
            have hq_lt : q_idx < T.Q ^ b.1 := tupleToNat_lt T.hQ b.1 q
            have hs := hsum_N k.1 k.2 q_idx hq_lt i.1 i.2
            rw [sumRange_eq_fin_sum] at hs
            rw [← finset_sum_div]
            have hhsR : (∑ a : Fin T.A,
                (decL.getD (((k.1 * T.Q ^ b.1 + q_idx) * b.1 + i.1) * T.A + a.1) 0 : ℝ)) =
                (N : ℝ) := by exact_mod_cast hs
            rw [hhsR]
            exact div_self (by positivity) }
      refine ⟨dec, fun u hu q => ?_⟩
      have huk : covL.getD (tupleToNat T.X b.1 u) 0 = k.1 := (Finset.mem_filter.mp hu).2
      have hu_lt : tupleToNat T.X b.1 u < T.X ^ b.1 := tupleToNat_lt T.hX b.1 u
      have hq_lt : tupleToNat T.Q b.1 q < T.Q ^ b.1 := tupleToNat_lt T.hQ b.1 q
      have hchk := hfeas_chk (tupleToNat T.X b.1 u) hu_lt (tupleToNat T.Q b.1 q) hq_lt
      rw [ratRepLe_iff, ratRepToRat_ratSumRange, ratRepToRat_mul, ratRepToRat_ratToRatRep] at hchk
      have hrhs_eq : ratRepToRat (false, b_nat, 1) * D = (b.1 : ℚ) * D := by
        simp [ratRepToRat, b, b_nat]
      rw [hrhs_eq] at hchk
      have hchkR :
          ((∑ i : Fin b.1, ratRepToRat (ratSumRange T.A (fun a =>
            ratRepMul (false,
              decL.getD (((covL.getD (tupleToNat T.X b.1 u) 0 * T.Q ^ b.1 +
                tupleToNat T.Q b.1 q) * b.1 + i.1) * T.A + a) 0, N)
              (tableDataCost d (digitAt T.X (tupleToNat T.X b.1 u) i.1)
                (digitAt T.Q (tupleToNat T.Q b.1 q) i.1) a)))) : ℝ) ≤ (b.1 : ℝ) * (D : ℝ) := by
        exact_mod_cast hchk
      have hsum_eq :
          ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ) =
          (∑ i : Fin b.1, ratRepToRat (ratSumRange T.A (fun a =>
            ratRepMul (false,
              decL.getD (((covL.getD (tupleToNat T.X b.1 u) 0 * T.Q ^ b.1 +
                tupleToNat T.Q b.1 q) * b.1 + i.1) * T.A + a) 0, N)
              (tableDataCost d (digitAt T.X (tupleToNat T.X b.1 u) i.1)
                (digitAt T.Q (tupleToNat T.Q b.1 q) i.1) a))) : ℝ) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [ratRepToRat_ratSumRange]
        push_cast
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [ratRepToRat_mul, huk, digitAt_tupleToNat T.hX b.1 u i,
          digitAt_tupleToNat T.hQ b.1 q i, hc_eq (u i) (q i) a]
        have hp : ratRepToRat (false,
            decL.getD (((k.1 * T.Q ^ b.1 + tupleToNat T.Q b.1 q) * b.1 + i.1) * T.A + a.1) 0, N)
            = (decL.getD (((k.1 * T.Q ^ b.1 + tupleToNat T.Q b.1 q) * b.1 + i.1) *
              T.A + a.1) 0 : ℚ) / (N : ℚ) := by
          simp [ratRepToRat, N]
        rw [hp]
        push_cast
        rfl
      linarith
    have hJcov : HasJCoverSize T b D K := ⟨hK1, cov, hcov_all, hdec_feas⟩
    have hKJ_le : K_J T b D hD0.le ≤ K := by
      classical
      by_cases hle : K ≤ T.X ^ b.1
      · exact Nat.find_min' (exists_exact_J_cover T b D hD0.le) ⟨hle, hJcov⟩
      · exact le_trans (Nat.find_spec (exists_exact_J_cover T b D hD0.le)).1 (le_of_not_ge hle)
    have hKJ_pow : K_J T b D hD0.le ^ r.den < 2 ^ (b.1 * r.num.natAbs) := by
      have h1 : K_J T b D hD0.le ^ r.den ≤ K ^ r.den := Nat.pow_le_pow_left hKJ_le r.den
      have hr_den : (ratToRatRep r).2.2 = r.den := rfl
      have hr_num : (ratToRatRep r).2.1 = r.num.natAbs := rfl
      rw [hr_den, hr_num] at hpow_lt
      exact lt_of_le_of_lt h1 hpow_lt
    exact (R_J_lt_iff_exists_pow T D hD0.le hD1 r).mpr ⟨hr_pos, b, hKJ_pow⟩

/-- Language of encoded `(T, r)` pairs with `R_J T D < r`. -/
def LossTableRatLt (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ (T : LossTable) (r : ℚ),
    x = Nat.pair (encodeLossTable T) (encodeRat r) ∧ R_J T D hD0 < (r : ℝ)

/-- Language of encoded `(T, r)` pairs with `R_J T D ≥ r`. -/
def LossTableRatGe (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ (T : LossTable) (r : ℚ),
    x = Nat.pair (encodeLossTable T) (encodeRat r) ∧ (r : ℝ) ≤ R_J T D hD0

/-- Language of encoded `T` with `R_J T D < r₀` for fixed `r₀`. -/
def LossTableFixedLt (D r0 : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ T : LossTable, x = encodeLossTable T ∧ R_J T D hD0 < (r0 : ℝ)

/-- Language of encoded `T` with `R_J T D ≥ r₀` for fixed `r₀`. -/
def LossTableFixedGe (D r0 : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ T : LossTable, x = encodeLossTable T ∧ (r0 : ℝ) ≤ R_J T D hD0

def checkRatLtPair (D : RatRep) (x w : ℕ) : Bool :=
  Option.casesOn (decodeLossTableData (Nat.unpair x).1) false fun d =>
    Option.casesOn (decodeRatRep (Nat.unpair x).2) false fun r =>
      checkRatJCover d D r w

private lemma primrec_checkRatLtPair_some2 (D : RatRep) :
    Primrec₂ (fun (s : (ℕ × ℕ) × LossTableData) (r : RatRep) =>
      checkRatJCover s.2 D r s.1.2) := by
  unfold Primrec₂
  have hs : Primrec (fun q : ((ℕ × ℕ) × LossTableData) × RatRep => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hD : Primrec (fun _ : ((ℕ × ℕ) × LossTableData) × RatRep => D) := Primrec.const D
  have hr : Primrec (fun q : ((ℕ × ℕ) × LossTableData) × RatRep => q.2) := Primrec.snd
  have hw : Primrec (fun q : ((ℕ × ℕ) × LossTableData) × RatRep => q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hres := primrec_checkRatJCover.comp
    (Primrec.pair (Primrec.pair hs (Primrec.pair hD hr)) hw)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRatLtPair_some1 (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (pw : ℕ × ℕ) (d : LossTableData) =>
      Option.casesOn (decodeRatRep (Nat.unpair pw.1).2) false fun r =>
        checkRatJCover d D r pw.2) := by
  unfold Primrec₂
  have h2 : Primrec (fun q : (ℕ × ℕ) × LossTableData => decodeRatRep (Nat.unpair q.1.1).2) :=
    primrec_decodeRatRep.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp Primrec.fst)))
  have hres := Primrec.option_casesOn h2 (Primrec.const false) (primrec_checkRatLtPair_some2 D)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRatLtPair (D : RatRep) : Primrec₂ (checkRatLtPair D) := by
  unfold checkRatLtPair Primrec₂
  have h1 : Primrec (fun pw : ℕ × ℕ => decodeLossTableData (Nat.unpair pw.1).1) :=
    primrec_decodeLossTableData.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have hres := Primrec.option_casesOn h1 (Primrec.const false) (primrec_checkRatLtPair_some1 D)
  exact hres.of_eq (fun _ => rfl)

/-- §7.1 Upper bound: `{(T, r) | R_J(T, D) < r}` is in `Sigma01` for `0 < D < 1`. -/
theorem R_J_lt_in_Sigma01_core (D : ℚ) (hD0 : 0 < D) (hD1 : D < 1) :
    Sigma01 mathlibComputableModel (LossTableRatLt D hD0.le) ∧
    Sigma01 mathlibComputableModel (fun x =>
      ∃ r0 : ℚ, r0 = 1 ∧ LossTableFixedLt D r0 hD0.le x) := by
  let R_pair : ℕ → ℕ → Bool := checkRatLtPair (ratToRatRep D)
  have hR_pair_prim : Primrec₂ R_pair := primrec_checkRatLtPair (ratToRatRep D)
  have hR_pair_spec : ∀ x, LossTableRatLt D hD0.le x ↔ ∃ w, R_pair x w = true := by
    intro x
    constructor
    · rintro ⟨T, r, rfl, hlt⟩
      obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
      obtain ⟨w, hw⟩ := (R_J_lt_iff_exists_ratJCover T D hD0 hD1.le r _ hdec).mp hlt
      refine ⟨w, ?_⟩
      dsimp [R_pair]
      unfold checkRatLtPair
      rw [Nat.unpair_pair, hdec, decodeRatRep_encodeRat]
      exact hw
    · rintro ⟨w, hw⟩
      dsimp [R_pair] at hw
      unfold checkRatLtPair at hw
      cases hd : decodeLossTableData (Nat.unpair x).1 with
      | none => simp [hd] at hw
      | some d =>
        cases hr : decodeRatRep (Nat.unpair x).2 with
        | none => simp [hd, hr] at hw
        | some rRep =>
          simp only [hd, hr] at hw
          obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp _ d hd
          obtain ⟨_, r, hr_eq, rfl⟩ := (decodeRatRep_some_iff _ rRep).mp hr
          have hx : x = Nat.pair (encodeLossTable T) (encodeRat r) := by
            rw [← hT, ← hr_eq, Nat.pair_unpair]
          have hdec_T : decodeLossTableData (encodeLossTable T) = some d := by
            rw [← hT]; exact hd
          have hlt := (R_J_lt_iff_exists_ratJCover T D hD0 hD1.le r d hdec_T).mpr ⟨w, hw⟩
          exact ⟨T, r, hx, hlt⟩
  let R_fix : ℕ → ℕ → Bool := fun x w => R_pair (Nat.pair x (encodeRat 1)) w
  have hR_fix_prim : Primrec₂ R_fix :=
    hR_pair_prim.comp₂
      (Primrec₂.natPair.comp₂ Primrec₂.left (Primrec₂.const (encodeRat 1))) Primrec₂.right
  refine ⟨⟨R_pair, primrec_to_compPred2 hR_pair_prim, hR_pair_spec⟩,
    ⟨R_fix, primrec_to_compPred2 hR_fix_prim, fun x => ?_⟩⟩
  constructor
  · rintro ⟨r0, rfl, T, rfl, hlt⟩
    exact (hR_pair_spec (Nat.pair (encodeLossTable T) (encodeRat 1))).mp ⟨T, 1, rfl, hlt⟩
  · intro h
    obtain ⟨T, r, heq, hlt⟩ := (hR_pair_spec (Nat.pair x (encodeRat 1))).mpr h
    have hp := Nat.pair_eq_pair.mp heq
    have hr1 : r = 1 := by
      have h1 := decodeRatRep_encodeRat r
      have h2 := decodeRatRep_encodeRat 1
      rw [← hp.2] at h1
      rw [h1] at h2
      simp only [Option.some.injEq] at h2
      have h3 := congrArg ratRepToRat h2
      simpa [ratRepToRat_ratToRatRep] using h3
    subst hr1
    exact ⟨1, rfl, T, hp.1, hlt⟩

def checkRatLtFixed (D r0 : RatRep) (x w : ℕ) : Bool :=
  Option.casesOn (decodeLossTableData x) false fun d => checkRatJCover d D r0 w

private lemma primrec_checkRatLtFixed_some (D r0 : RatRep) :
    Primrec₂ (fun (pw : ℕ × ℕ) (d : LossTableData) => checkRatJCover d D r0 pw.2) := by
  unfold Primrec₂
  have hd : Primrec (fun q : (ℕ × ℕ) × LossTableData => q.2) := Primrec.snd
  have hD : Primrec (fun _ : (ℕ × ℕ) × LossTableData => D) := Primrec.const D
  have hr0 : Primrec (fun _ : (ℕ × ℕ) × LossTableData => r0) := Primrec.const r0
  have hw : Primrec (fun q : (ℕ × ℕ) × LossTableData => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hres := primrec_checkRatJCover.comp
    (Primrec.pair (Primrec.pair hd (Primrec.pair hD hr0)) hw)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRatLtFixed (D r0 : RatRep) :
    Primrec₂ (checkRatLtFixed D r0) := by
  unfold checkRatLtFixed Primrec₂
  have h1 : Primrec (fun pw : ℕ × ℕ => decodeLossTableData pw.1) :=
    primrec_decodeLossTableData.comp Primrec.fst
  have hres := Primrec.option_casesOn h1 (Primrec.const false)
    (primrec_checkRatLtFixed_some D r0)
  exact hres.of_eq (fun _ => rfl)

/-- §7.1 Upper bound for any fixed `r0 : ℚ`: `{T | R_J(T, D) < r0}` is in `Sigma01`. -/
theorem R_J_fixed_lt_in_Sigma01 (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) :
    Sigma01 mathlibComputableModel (LossTableFixedLt D r0 hD0.le) := by
  let R_fix : ℕ → ℕ → Bool := checkRatLtFixed (ratToRatRep D) (ratToRatRep r0)
  have hR_prim : Primrec₂ R_fix := primrec_checkRatLtFixed (ratToRatRep D) (ratToRatRep r0)
  refine ⟨R_fix, primrec_to_compPred2 hR_prim, fun x => ?_⟩
  constructor
  · rintro ⟨T, rfl, hlt⟩
    obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
    obtain ⟨w, hw⟩ := (R_J_lt_iff_exists_ratJCover T D hD0 hD1.le r0 _ hdec).mp hlt
    refine ⟨w, ?_⟩
    dsimp [R_fix]
    unfold checkRatLtFixed
    rw [hdec]
    exact hw
  · rintro ⟨w, hw⟩
    dsimp [R_fix] at hw
    unfold checkRatLtFixed at hw
    cases hd : decodeLossTableData x with
    | none => simp [hd] at hw
    | some d =>
      simp only [hd] at hw
      obtain ⟨T, rfl, _⟩ := decodeLossTableData_some_imp x d hd
      exact ⟨T, rfl, (R_J_lt_iff_exists_ratJCover T D hD0 hD1.le r0 d hd).mpr ⟨w, hw⟩⟩

lemma encodeRat_injective : Function.Injective encodeRat := by
  intro r1 r2 h
  have h1 := decodeRatRep_encodeRat r1
  have h2 := decodeRatRep_encodeRat r2
  rw [h, h2] at h1
  simp only [Option.some.injEq] at h1
  have h3 := congrArg ratRepToRat h1
  simpa [ratRepToRat_ratToRatRep] using h3.symm

lemma ratRepCanonical_eq_of_ratRepToRat_eq (a b : RatRep)
    (ha : ratRepCanonical a = true) (hb : ratRepCanonical b = true)
    (h : ratRepToRat a = ratRepToRat b) : a = b := by
  rw [← ratToRatRep_ratRepToRat_of_canonical a ha,
    ← ratToRatRep_ratRepToRat_of_canonical b hb, h]

lemma encodeLossTable_injective : Function.Injective encodeLossTable := by
  intro T1 T2 h
  obtain ⟨rs1, hdec1, _, hcost1⟩ := decodeLossTableData_encodeLossTable T1
  obtain ⟨rs2, hdec2, _, hcost2⟩ := decodeLossTableData_encodeLossTable T2
  rw [h, hdec2] at hdec1
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec1
  rcases hdec1 with ⟨hX, hQ, hA, hrs⟩
  cases T1 with
  | mk X1 Q1 A1 hX1 hQ1 hA1 c1 hb1 hm1 =>
    cases T2 with
    | mk X2 Q2 A2 hX2 hQ2 hA2 c2 hb2 hm2 =>
      dsimp at hX hQ hA hrs
      subst hX hQ hA hrs
      have hc : c1 = c2 := by
        funext i q a
        have e1 := hcost1 i q a
        have e2 := hcost2 i q a
        exact e1.symm.trans e2
      subst hc
      rfl

/-- §7.1 Upper bound: `{R_J ≥ r}` is in `Pi01` (both `(T, r)` and fixed `r0`). -/
theorem R_J_ge_in_Pi01_core (D r0 : ℚ) (hD0 : 0 < D) (hD1 : D < 1) :
    Pi01 mathlibComputableModel (LossTableRatGe D hD0.le) ∧
    Pi01 mathlibComputableModel (LossTableFixedGe D r0 hD0.le) := by
  obtain ⟨⟨R_pair, hR_pair_comp, hR_pair_spec⟩, _⟩ := R_J_lt_in_Sigma01_core D hD0 hD1
  obtain ⟨R_fix, hR_fix_comp, hR_fix_spec⟩ := R_J_fixed_lt_in_Sigma01 D r0 hD0 hD1
  let validPair : ℕ → Bool := fun x =>
    let p := Nat.unpair x
    (decodeLossTableData p.1).isSome && (decodeRatRep p.2).isSome
  have hvalidPair_prim : Primrec validPair :=
    Primrec.and.comp
      (Primrec.option_isSome.comp
        (primrec_decodeLossTableData.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.option_isSome.comp
        (primrec_decodeRatRep.comp (Primrec.snd.comp Primrec.unpair)))
  let R_ge_pair : ℕ → ℕ → Bool := fun x w => validPair x && !(R_pair x w)
  have hR_ge_pair_comp : mathlibComputableModel.ComputablePred2 R_ge_pair :=
    (Computable₂.comp Primrec.and.to_comp
      (hvalidPair_prim.to_comp.comp Computable.fst)
      (Primrec.not.to_comp.comp hR_pair_comp)).of_eq (fun _ => rfl)
  have hR_ge_pair_spec : ∀ x, LossTableRatGe D hD0.le x ↔ ∀ w, R_ge_pair x w = true := by
    intro x
    constructor
    · rintro ⟨T, r, rfl, hge⟩ w
      obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
      have hv : validPair (Nat.pair (encodeLossTable T) (encodeRat r)) = true := by
        simp [validPair, Nat.unpair_pair, hdec, decodeRatRep_encodeRat]
      have hn : R_pair (Nat.pair (encodeLossTable T) (encodeRat r)) w = false := by
        by_contra h
        have h' : R_pair (Nat.pair (encodeLossTable T) (encodeRat r)) w = true :=
          Bool.eq_true_of_not_eq_false h
        obtain ⟨T', r', heq, hlt⟩ := (hR_pair_spec _).mpr ⟨w, h'⟩
        have hp := Nat.pair_eq_pair.mp heq
        have hT := encodeLossTable_injective hp.1
        have hr := encodeRat_injective hp.2
        subst hT hr
        linarith
      simp [R_ge_pair, hv, hn]
    · intro hw
      have h0 := hw 0
      dsimp [R_ge_pair, validPair] at h0
      simp only [Bool.and_eq_true] at h0
      obtain ⟨⟨h1, h2⟩, _⟩ := h0
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨rRep, hr⟩ := Option.isSome_iff_exists.mp h2
      obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp _ d hd
      obtain ⟨_, r, hr_eq, _⟩ := (decodeRatRep_some_iff _ rRep).mp hr
      have hx : x = Nat.pair (encodeLossTable T) (encodeRat r) := by
        rw [← hT, ← hr_eq, Nat.pair_unpair]
      refine ⟨T, r, hx, ?_⟩
      by_contra hlt_not
      have hlt : R_J T D hD0.le < (r : ℝ) := lt_of_not_ge hlt_not
      obtain ⟨w, hRw⟩ := (hR_pair_spec x).mp ⟨T, r, hx, hlt⟩
      have hww := hw w
      dsimp [R_ge_pair] at hww
      rw [hRw] at hww
      simp at hww
  let validTbl : ℕ → Bool := fun x => (decodeLossTableData x).isSome
  have hvalidTbl_prim : Primrec validTbl :=
    Primrec.option_isSome.comp primrec_decodeLossTableData
  let R_ge_fix : ℕ → ℕ → Bool := fun x w => validTbl x && !(R_fix x w)
  have hR_ge_fix_comp : mathlibComputableModel.ComputablePred2 R_ge_fix :=
    (Computable₂.comp Primrec.and.to_comp
      (hvalidTbl_prim.to_comp.comp Computable.fst)
      (Primrec.not.to_comp.comp hR_fix_comp)).of_eq (fun _ => rfl)
  have hR_ge_fix_spec : ∀ x, LossTableFixedGe D r0 hD0.le x ↔ ∀ w, R_ge_fix x w = true := by
    intro x
    constructor
    · rintro ⟨T, rfl, hge⟩ w
      obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
      have hv : validTbl (encodeLossTable T) = true := by simp [validTbl, hdec]
      have hn : R_fix (encodeLossTable T) w = false := by
        by_contra h
        have h' : R_fix (encodeLossTable T) w = true := Bool.eq_true_of_not_eq_false h
        obtain ⟨T', heq, hlt⟩ := (hR_fix_spec _).mpr ⟨w, h'⟩
        have hT := encodeLossTable_injective heq
        subst hT
        linarith
      simp [R_ge_fix, hv, hn]
    · intro hw
      have h0 := hw 0
      dsimp [R_ge_fix, validTbl] at h0
      simp only [Bool.and_eq_true] at h0
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h0.1
      obtain ⟨T, rfl, _⟩ := decodeLossTableData_some_imp _ d hd
      refine ⟨T, rfl, ?_⟩
      by_contra hlt_not
      have hlt : R_J T D hD0.le < (r0 : ℝ) := lt_of_not_ge hlt_not
      obtain ⟨w, hRw⟩ := (hR_fix_spec (encodeLossTable T)).mp ⟨T, rfl, hlt⟩
      have hww := hw w
      dsimp [R_ge_fix] at hww
      rw [hRw] at hww
      simp at hww
  exact ⟨⟨R_ge_pair, hR_ge_pair_comp, hR_ge_pair_spec⟩,
    ⟨R_ge_fix, hR_ge_fix_comp, hR_ge_fix_spec⟩⟩

/-- Languages for `R_J ≤ r`, `R_J = r`, `R_J > r`, `R_J ≠ r` (§7.1). -/
def LossTableRatLe (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ (T : LossTable) (r : ℚ),
    x = Nat.pair (encodeLossTable T) (encodeRat r) ∧ R_J T D hD0 ≤ (r : ℝ)

def LossTableRatEq (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ (T : LossTable) (r : ℚ),
    x = Nat.pair (encodeLossTable T) (encodeRat r) ∧ R_J T D hD0 = (r : ℝ)

def LossTableRatGt (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ (T : LossTable) (r : ℚ),
    x = Nat.pair (encodeLossTable T) (encodeRat r) ∧ (r : ℝ) < R_J T D hD0

def LossTableRatNe (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ (T : LossTable) (r : ℚ),
    x = Nat.pair (encodeLossTable T) (encodeRat r) ∧ R_J T D hD0 ≠ (r : ℝ)

def checkRatLtShift (D : RatRep) (x k w : ℕ) : Bool :=
  Option.casesOn (decodeLossTableData (Nat.unpair x).1) false fun d =>
    Option.casesOn (decodeRatRep (Nat.unpair x).2) false fun r =>
      checkRatJCover d D (ratRepAdd r (false, 1, k + 1)) w

private lemma primrec_checkRatLtShift_some2 (D : RatRep) :
    Primrec₂ (fun (s : (ℕ × ℕ × ℕ) × LossTableData) (r : RatRep) =>
      checkRatJCover s.2 D (ratRepAdd r (false, 1, s.1.2.1 + 1)) s.1.2.2) := by
  unfold Primrec₂
  have hd : Primrec (fun q : ((ℕ × ℕ × ℕ) × LossTableData) × RatRep => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hD : Primrec (fun _ : ((ℕ × ℕ × ℕ) × LossTableData) × RatRep => D) := Primrec.const D
  have hr : Primrec (fun q : ((ℕ × ℕ × ℕ) × LossTableData) × RatRep => q.2) := Primrec.snd
  have hk : Primrec (fun q : ((ℕ × ℕ × ℕ) × LossTableData) × RatRep => q.1.1.2.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hfalse : Primrec (fun _ : ((ℕ × ℕ × ℕ) × LossTableData) × RatRep => false) :=
    Primrec.const false
  have hone : Primrec (fun _ : ((ℕ × ℕ × ℕ) × LossTableData) × RatRep => 1) := Primrec.const 1
  have hrPlus := primrec_ratRepAdd.comp hr (Primrec.pair hfalse (Primrec.pair hone hk))
  have hw : Primrec (fun q : ((ℕ × ℕ × ℕ) × LossTableData) × RatRep => q.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hres := primrec_checkRatJCover.comp
    (Primrec.pair (Primrec.pair hd (Primrec.pair hD hrPlus)) hw)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRatLtShift_some1 (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (t : ℕ × ℕ × ℕ) (d : LossTableData) =>
      Option.casesOn (decodeRatRep (Nat.unpair t.1).2) false fun r =>
        checkRatJCover d D (ratRepAdd r (false, 1, t.2.1 + 1)) t.2.2) := by
  unfold Primrec₂
  have hr : Primrec (fun q : (ℕ × ℕ × ℕ) × LossTableData => decodeRatRep (Nat.unpair q.1.1).2) :=
    primrec_decodeRatRep.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp Primrec.fst)))
  have hres := Primrec.option_casesOn hr (Primrec.const false) (primrec_checkRatLtShift_some2 D)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRatLtShift (D : RatRep) :
    Primrec (fun t : ℕ × ℕ × ℕ => checkRatLtShift D t.1 t.2.1 t.2.2) := by
  unfold checkRatLtShift
  have hd : Primrec (fun t : ℕ × ℕ × ℕ => decodeLossTableData (Nat.unpair t.1).1) :=
    primrec_decodeLossTableData.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have hres := Primrec.option_casesOn hd (Primrec.const false) (primrec_checkRatLtShift_some1 D)
  exact hres.of_eq (fun _ => rfl)

/-- §7.1 Upper bounds: `R_J ≤ r`, `R_J = r` in `Pi02`; `R_J > r`, `R_J ≠ r` in `Sigma02`. -/
theorem R_J_le_eq_in_Pi02_core (D : ℚ) (hD0 : 0 < D) (hD1 : D < 1) :
    Pi02 mathlibComputableModel (LossTableRatLe D hD0.le) ∧
    Pi02 mathlibComputableModel (LossTableRatEq D hD0.le) ∧
    Sigma02 mathlibComputableModel (LossTableRatGt D hD0.le) ∧
    Sigma02 mathlibComputableModel (LossTableRatNe D hD0.le) := by
  obtain ⟨⟨R_lt, hR_lt_comp, hR_lt_spec⟩, _⟩ := R_J_lt_in_Sigma01_core D hD0 hD1
  obtain ⟨⟨R_ge, hR_ge_comp, hR_ge_spec⟩, _⟩ := R_J_ge_in_Pi01_core D 1 hD0 hD1
  let validPair : ℕ → Bool := fun x =>
    let p := Nat.unpair x
    (decodeLossTableData p.1).isSome && (decodeRatRep p.2).isSome
  have hvalidPair_prim : Primrec validPair :=
    Primrec.and.comp
      (Primrec.option_isSome.comp
        (primrec_decodeLossTableData.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.option_isSome.comp
        (primrec_decodeRatRep.comp (Primrec.snd.comp Primrec.unpair)))
  let checkLtShift : ℕ → ℕ → ℕ → Bool := checkRatLtShift (ratToRatRep D)
  have hcheckLtShift_prim :
      Primrec (fun t : ℕ × ℕ × ℕ => checkLtShift t.1 t.2.1 t.2.2) :=
    primrec_checkRatLtShift (ratToRatRep D)
  have hrPlus_eq : ∀ (r : ℚ) (k : ℕ),
      ratRepAdd (ratToRatRep r) (false, 1, k + 1) =
        ratToRatRep (r + 1 / ((k + 1 : ℕ) : ℚ)) := by
    intro r k
    have hcan1 : ratRepCanonical (ratRepAdd (ratToRatRep r) (false, 1, k + 1)) = true := by
      unfold ratRepAdd
      dsimp only
      split_ifs <;> exact ratRepCanonical_normRatRep _ _ _
    have hcan2 := ratToRatRep_canonical (r + 1 / ((k + 1 : ℕ) : ℚ))
    have hrat : ratRepToRat (ratRepAdd (ratToRatRep r) (false, 1, k + 1)) =
        ratRepToRat (ratToRatRep (r + 1 / ((k + 1 : ℕ) : ℚ))) := by
      rw [ratRepToRat_add, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
      simp [ratRepToRat]
    exact ratRepCanonical_eq_of_ratRepToRat_eq _ _ hcan1 hcan2 hrat
  have hcheckLtShift_spec : ∀ (T : LossTable) (r : ℚ) (k : ℕ),
      R_J T D hD0.le < ((r + 1 / ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) ↔
        ∃ w, checkLtShift (Nat.pair (encodeLossTable T) (encodeRat r)) k w = true := by
    intro T r k
    obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
    have hiff := R_J_lt_iff_exists_ratJCover T D hD0 hD1.le (r + 1 / ((k + 1 : ℕ) : ℚ)) _ hdec
    rw [hiff]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      dsimp [checkLtShift]
      unfold checkRatLtShift
      rw [Nat.unpair_pair, hdec, decodeRatRep_encodeRat]
      dsimp only
      rw [hrPlus_eq]
      exact hw
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      dsimp [checkLtShift] at hw
      unfold checkRatLtShift at hw
      rw [Nat.unpair_pair, hdec, decodeRatRep_encodeRat] at hw
      dsimp only at hw
      rw [hrPlus_eq] at hw
      exact hw
  have hle_iff : ∀ x, LossTableRatLe D hD0.le x ↔ ∀ k, ∃ w, checkLtShift x k w = true := by
    intro x
    constructor
    · rintro ⟨T, r, rfl, hle⟩ k
      have hk_posR : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hlt : R_J T D hD0.le < ((r + 1 / ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
        push_cast
        linarith
      exact (hcheckLtShift_spec T r k).mp hlt
    · intro hall
      obtain ⟨w0, hw0⟩ := hall 0
      dsimp [checkLtShift] at hw0
      unfold checkRatLtShift at hw0
      cases hd : decodeLossTableData (Nat.unpair x).1 with
      | none => simp [hd] at hw0
      | some d =>
        cases hr : decodeRatRep (Nat.unpair x).2 with
        | none => simp [hd, hr] at hw0
        | some rRep =>
          simp only [hd, hr] at hw0
          obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp _ d hd
          obtain ⟨_, r, hr_eq, _⟩ := (decodeRatRep_some_iff _ rRep).mp hr
          have hx : x = Nat.pair (encodeLossTable T) (encodeRat r) := by
            rw [← hT, ← hr_eq, Nat.pair_unpair]
          refine ⟨T, r, hx, ?_⟩
          refine le_of_forall_pos_lt_add (fun ε hε => ?_)
          obtain ⟨k : ℕ, hk⟩ := exists_nat_one_div_lt hε
          have hlt_k : R_J T D hD0.le < ((r + 1 / ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
            rw [hcheckLtShift_spec T r k, ← hx]
            exact hall k
          push_cast at hlt_k
          linarith
  have hle_pi02 : Pi02 mathlibComputableModel (LossTableRatLe D hD0.le) :=
    ⟨checkLtShift, primrec_to_compPred3 hcheckLtShift_prim, hle_iff⟩
  -- `R_J = r` in `Pi02`
  let R_eq : ℕ → ℕ → ℕ → Bool := fun x i w =>
    let p := Nat.unpair i
    checkLtShift x p.1 w && R_ge x p.2
  have hR_eq_comp : mathlibComputableModel.ComputablePred3 R_eq :=
    (Computable₂.comp Primrec.and.to_comp
      (hcheckLtShift_prim.to_comp.comp
        (Computable.pair Computable.fst
          (Computable.pair (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp
            (Computable.fst.comp Computable.snd)))
            (Computable.snd.comp Computable.snd))))
      (hR_ge_comp.comp
        (Computable.pair Computable.fst
          (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp
            (Computable.fst.comp Computable.snd)))))).of_eq (fun p => by dsimp [R_eq])
  have heq_iff : ∀ x, LossTableRatEq D hD0.le x ↔ ∀ i, ∃ w, R_eq x i w = true := by
    intro x
    constructor
    · rintro ⟨T, r, rfl, heq⟩ i
      obtain ⟨w, hw⟩ := (hle_iff _).mp ⟨T, r, rfl, heq.le⟩ (Nat.unpair i).1
      have hge := (hR_ge_spec _).mp ⟨T, r, rfl, heq.ge⟩ (Nat.unpair i).2
      exact ⟨w, by simp [R_eq, hw, hge]⟩
    · intro hall
      have hle_x : LossTableRatLe D hD0.le x := by
        rw [hle_iff]
        intro k
        obtain ⟨w, hw⟩ := hall (Nat.pair k 0)
        simp only [R_eq, Nat.unpair_pair, Bool.and_eq_true] at hw
        exact ⟨w, hw.1⟩
      have hge_x : LossTableRatGe D hD0.le x := by
        rw [hR_ge_spec]
        intro w'
        obtain ⟨w, hw⟩ := hall (Nat.pair 0 w')
        simp only [R_eq, Nat.unpair_pair, Bool.and_eq_true] at hw
        exact hw.2
      obtain ⟨T, r, hx, hle⟩ := hle_x
      obtain ⟨T', r', hx', hge⟩ := hge_x
      rw [hx] at hx'
      have hp := Nat.pair_eq_pair.mp hx'
      have hT := encodeLossTable_injective hp.1
      have hr := encodeRat_injective hp.2
      subst hT hr
      exact ⟨T, r, hx, le_antisymm hle hge⟩
  have heq_pi02 : Pi02 mathlibComputableModel (LossTableRatEq D hD0.le) :=
    ⟨R_eq, hR_eq_comp, heq_iff⟩
  -- `R_J > r` in `Sigma02`
  let R_gt : ℕ → ℕ → ℕ → Bool := fun x k w => validPair x && !(checkLtShift x k w)
  have hR_gt_prim : Primrec (fun t : ℕ × ℕ × ℕ => R_gt t.1 t.2.1 t.2.2) :=
    Primrec.and.comp (hvalidPair_prim.comp Primrec.fst) (Primrec.not.comp hcheckLtShift_prim)
  have hR_gt_comp : mathlibComputableModel.ComputablePred3 R_gt :=
    primrec_to_compPred3 hR_gt_prim
  have hgt_iff : ∀ x, LossTableRatGt D hD0.le x ↔ ∃ k, ∀ w, R_gt x k w = true := by
    intro x
    constructor
    · rintro ⟨T, r, rfl, hgt⟩
      obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
      have hv : validPair (Nat.pair (encodeLossTable T) (encodeRat r)) = true := by
        simp [validPair, Nat.unpair_pair, hdec, decodeRatRep_encodeRat]
      have hnot_le : ¬ LossTableRatLe D hD0.le (Nat.pair (encodeLossTable T) (encodeRat r)) := by
        rintro ⟨T', r', heq, hle⟩
        have hp := Nat.pair_eq_pair.mp heq
        have hT := encodeLossTable_injective hp.1
        have hr := encodeRat_injective hp.2
        subst hT hr
        linarith
      rw [hle_iff] at hnot_le
      push Not at hnot_le
      obtain ⟨k, hk⟩ := hnot_le
      refine ⟨k, fun w => ?_⟩
      simp [R_gt, hv, hk w]
    · rintro ⟨k, hk⟩
      have hk0 := hk 0
      dsimp [R_gt, validPair] at hk0
      simp only [Bool.and_eq_true] at hk0
      obtain ⟨⟨h1, h2⟩, _⟩ := hk0
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨rRep, hr⟩ := Option.isSome_iff_exists.mp h2
      obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp _ d hd
      obtain ⟨_, r, hr_eq, _⟩ := (decodeRatRep_some_iff _ rRep).mp hr
      have hx : x = Nat.pair (encodeLossTable T) (encodeRat r) := by
        rw [← hT, ← hr_eq, Nat.pair_unpair]
      refine ⟨T, r, hx, ?_⟩
      by_contra hle_not
      have hle : R_J T D hD0.le ≤ (r : ℝ) := le_of_not_gt hle_not
      obtain ⟨w, hw⟩ := (hle_iff x).mp ⟨T, r, hx, hle⟩ k
      have hkw := hk w
      dsimp [R_gt] at hkw
      rw [hw] at hkw
      simp at hkw
  have hgt_sigma02 : Sigma02 mathlibComputableModel (LossTableRatGt D hD0.le) :=
    ⟨R_gt, hR_gt_comp, hgt_iff⟩
  -- `R_J ≠ r` in `Sigma02`
  let R_ne : ℕ → ℕ → ℕ → Bool := fun x i w =>
    let p := Nat.unpair i
    if p.1 = 0 then R_lt x p.2 else R_gt x p.2 w
  have hR_ne_comp : mathlibComputableModel.ComputablePred3 R_ne := by
    let cond : ℕ × ℕ × ℕ → Bool := fun t => decide ((Nat.unpair t.2.1).1 = 0)
    have hcond_prim : Primrec cond :=
      (PrimrecRel.decide Primrec.eq).comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const 0)
    have hpair1 : Computable (fun t : ℕ × ℕ × ℕ => (t.1, (Nat.unpair t.2.1).2)) :=
      Computable.pair Computable.fst
        (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp
          (Computable.fst.comp Computable.snd)))
    have hf : Computable (fun t : ℕ × ℕ × ℕ => R_lt t.1 (Nat.unpair t.2.1).2) :=
      (hR_lt_comp.comp hpair1).of_eq (fun _ => rfl)
    have hpair2 : Computable (fun t : ℕ × ℕ × ℕ => (t.1, (Nat.unpair t.2.1).2, t.2.2)) :=
      Computable.pair Computable.fst
        (Computable.pair
          (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp
            (Computable.fst.comp Computable.snd)))
          (Computable.snd.comp Computable.snd))
    have hg : Computable (fun t : ℕ × ℕ × ℕ => R_gt t.1 (Nat.unpair t.2.1).2 t.2.2) :=
      (hR_gt_comp.comp hpair2).of_eq (fun _ => rfl)
    refine (Computable.cond hcond_prim.to_comp hf hg).of_eq (fun t => ?_)
    dsimp [R_ne, cond]
    by_cases h0 : (Nat.unpair t.2.1).1 = 0 <;> simp [h0]
  have hne_iff : ∀ x, LossTableRatNe D hD0.le x ↔ ∃ i, ∀ w, R_ne x i w = true := by
    intro x
    constructor
    · rintro ⟨T, r, rfl, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨w, hw⟩ := (hR_lt_spec _).mp ⟨T, r, rfl, hlt⟩
        refine ⟨Nat.pair 0 w, fun _ => ?_⟩
        simp [R_ne, Nat.unpair_pair, hw]
      · obtain ⟨k, hk⟩ := (hgt_iff _).mp ⟨T, r, rfl, hgt⟩
        refine ⟨Nat.pair 1 k, fun w => ?_⟩
        simp [R_ne, Nat.unpair_pair, hk w]
    · rintro ⟨i, hi⟩
      dsimp [R_ne] at hi
      by_cases h0 : (Nat.unpair i).1 = 0
      · have hi0 := hi 0
        simp only [h0, ↓reduceIte] at hi0
        obtain ⟨T, r, hx, hlt⟩ := (hR_lt_spec x).mpr ⟨(Nat.unpair i).2, hi0⟩
        exact ⟨T, r, hx, ne_of_lt hlt⟩
      · have hiw : ∀ w, R_gt x (Nat.unpair i).2 w = true := by
          intro w
          have := hi w
          simpa [h0] using this
        obtain ⟨T, r, hx, hgt⟩ := (hgt_iff x).mpr ⟨(Nat.unpair i).2, hiw⟩
        exact ⟨T, r, hx, ne_of_gt hgt⟩
  exact ⟨hle_pi02, heq_pi02, hgt_sigma02, ⟨R_ne, hR_ne_comp, hne_iff⟩⟩

/-- Helper checking `0 < y` and `2^(-p/q) < y` for `p : ℕ, q > 0`. -/
def ratPow2NegLt (y : RatRep) (p q : ℕ) : Bool :=
  ratRepLt (false, 0, 1) y && decide (0 < q) && decide (y.2.2 ^ q < y.2.1 ^ q * 2 ^ p)

/-- Helper checking `0 < y` and `y < 2^(-p/q)` for `p : ℕ, q > 0`. -/
def ratPow2NegGt (y : RatRep) (p q : ℕ) : Bool :=
  ratRepLt (false, 0, 1) y && decide (0 < q) && decide (y.2.1 ^ q * 2 ^ p < y.2.2 ^ q)

/-- Helper checking `0 < y` and `2^(p/q) < y` for `p : ℕ, q > 0`. -/
def ratPow2PosLt (y : RatRep) (p q : ℕ) : Bool :=
  ratRepLt (false, 0, 1) y && decide (0 < q) && decide (2 ^ p * y.2.2 ^ q < y.2.1 ^ q)

lemma ratRep_pos_parts {y : RatRep} (hy : ratRepLt (false, 0, 1) y = true) :
    y.1 = false ∧ 0 < y.2.1 ∧ 0 < y.2.2 ∧
      (ratRepToRat y : ℝ) = (y.2.1 : ℝ) / (y.2.2 : ℝ) := by
  rw [ratRepLt_iff] at hy
  have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
  rw [h0] at hy
  unfold ratRepToRat at hy ⊢
  by_cases hd : y.2.2 = 0
  · simp [hd] at hy
  · cases hs : y.1
    · simp only [hs, hd, ↓reduceIte, Bool.false_eq_true] at hy ⊢
      have hn : 0 < y.2.1 := by
        by_contra hno
        have hn0 : y.2.1 = 0 := by omega
        simp [hn0] at hy
      exact ⟨trivial, hn, Nat.pos_of_ne_zero hd, by push_cast; rfl⟩
    · simp only [hs, hd, ↓reduceIte, neg_pos] at hy
      have hnn : 0 ≤ (y.2.1 : ℚ) / (y.2.2 : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith

lemma ratPow2NegLt_iff (y : RatRep) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    ratPow2NegLt y p q = true ↔
      0 < (ratRepToRat y : ℝ) ∧ (2 : ℝ) ^ (-(p : ℝ) / (q : ℝ)) < (ratRepToRat y : ℝ) := by
  unfold ratPow2NegLt
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hy_pos, _⟩, hpow⟩
    obtain ⟨_, hn, hd, hyR⟩ := ratRep_pos_parts hy_pos
    have hposR : 0 < (ratRepToRat y : ℝ) := by rw [hyR]; positivity
    refine ⟨hposR, ?_⟩
    have hpowR : (y.2.2 : ℝ) ^ q < (y.2.1 : ℝ) ^ q * (2 : ℝ) ^ p := by exact_mod_cast hpow
    have hd_pos : (0 : ℝ) < (y.2.2 : ℝ) ^ q := by positivity
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hdiv : ((2 : ℝ) ^ p)⁻¹ < ((y.2.1 : ℝ) / (y.2.2 : ℝ)) ^ q := by
      rw [div_pow, inv_eq_one_div, div_lt_div_iff₀ h2p_pos hd_pos, one_mul]
      linarith
    have hpow_lhs : ((2 : ℝ) ^ (-(p : ℝ) / (q : ℝ))) ^ q = ((2 : ℝ) ^ p)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hexp : -(p : ℝ) / (q : ℝ) * (q : ℝ) = -(p : ℝ) := by field_simp [hqR]
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [← hpow_lhs, ← hyR] at hdiv
    exact lt_of_pow_lt_pow_left₀ q hposR.le hdiv
  · rintro ⟨hposR, hlt⟩
    have hy_pos : ratRepLt (false, 0, 1) y = true := by
      rw [ratRepLt_iff]
      have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
      rw [h0]
      exact Rat.cast_pos.mp hposR
    obtain ⟨_, hn, hd, hyR⟩ := ratRep_pos_parts hy_pos
    refine ⟨⟨hy_pos, hq⟩, ?_⟩
    have hpow_lt : ((2 : ℝ) ^ (-(p : ℝ) / (q : ℝ))) ^ q < (ratRepToRat y : ℝ) ^ q :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) hq.ne'
    have hpow_lhs : ((2 : ℝ) ^ (-(p : ℝ) / (q : ℝ))) ^ q = ((2 : ℝ) ^ p)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hexp : -(p : ℝ) / (q : ℝ) * (q : ℝ) = -(p : ℝ) := by field_simp [hqR]
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hpow_lhs, hyR, div_pow, inv_eq_one_div,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hpow_lt
    have hpowR : (y.2.2 : ℝ) ^ q < (y.2.1 : ℝ) ^ q * (2 : ℝ) ^ p := by linarith
    exact_mod_cast hpowR

lemma ratPow2NegGt_iff (y : RatRep) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    ratPow2NegGt y p q = true ↔
      0 < (ratRepToRat y : ℝ) ∧ (ratRepToRat y : ℝ) < (2 : ℝ) ^ (-(p : ℝ) / (q : ℝ)) := by
  unfold ratPow2NegGt
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hy_pos, _⟩, hpow⟩
    obtain ⟨_, hn, hd, hyR⟩ := ratRep_pos_parts hy_pos
    have hposR : 0 < (ratRepToRat y : ℝ) := by rw [hyR]; positivity
    refine ⟨hposR, ?_⟩
    have hpowR : (y.2.1 : ℝ) ^ q * (2 : ℝ) ^ p < (y.2.2 : ℝ) ^ q := by exact_mod_cast hpow
    have hdiv : ((y.2.1 : ℝ) / (y.2.2 : ℝ)) ^ q < ((2 : ℝ) ^ p)⁻¹ := by
      rw [div_pow, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      linarith
    have hpow_rhs : ((2 : ℝ) ^ (-(p : ℝ) / (q : ℝ))) ^ q = ((2 : ℝ) ^ p)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hexp : -(p : ℝ) / (q : ℝ) * (q : ℝ) = -(p : ℝ) := by field_simp [hqR]
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [← hpow_rhs, ← hyR] at hdiv
    exact lt_of_pow_lt_pow_left₀ q (Real.rpow_nonneg (by norm_num) _) hdiv
  · rintro ⟨hposR, hlt⟩
    have hy_pos : ratRepLt (false, 0, 1) y = true := by
      rw [ratRepLt_iff]
      have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
      rw [h0]
      exact Rat.cast_pos.mp hposR
    obtain ⟨_, hn, hd, hyR⟩ := ratRep_pos_parts hy_pos
    refine ⟨⟨hy_pos, hq⟩, ?_⟩
    have hpow_lt : (ratRepToRat y : ℝ) ^ q < ((2 : ℝ) ^ (-(p : ℝ) / (q : ℝ))) ^ q :=
      pow_lt_pow_left₀ hlt hposR.le hq.ne'
    have hpow_rhs : ((2 : ℝ) ^ (-(p : ℝ) / (q : ℝ))) ^ q = ((2 : ℝ) ^ p)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hexp : -(p : ℝ) / (q : ℝ) * (q : ℝ) = -(p : ℝ) := by field_simp [hqR]
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hpow_rhs, hyR, div_pow, inv_eq_one_div,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hpow_lt
    have hpowR : (y.2.1 : ℝ) ^ q * (2 : ℝ) ^ p < (y.2.2 : ℝ) ^ q := by linarith
    exact_mod_cast hpowR

lemma ratPow2PosLt_iff (y : RatRep) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    ratPow2PosLt y p q = true ↔
      0 < (ratRepToRat y : ℝ) ∧ (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) < (ratRepToRat y : ℝ) := by
  unfold ratPow2PosLt
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hy_pos, _⟩, hpow⟩
    obtain ⟨_, hn, hd, hyR⟩ := ratRep_pos_parts hy_pos
    have hposR : 0 < (ratRepToRat y : ℝ) := by rw [hyR]; positivity
    refine ⟨hposR, ?_⟩
    have hpowR : (2 : ℝ) ^ p * (y.2.2 : ℝ) ^ q < (y.2.1 : ℝ) ^ q := by exact_mod_cast hpow
    have hdiv : (2 : ℝ) ^ p < ((y.2.1 : ℝ) / (y.2.2 : ℝ)) ^ q := by
      rw [div_pow, lt_div_iff₀ (by positivity)]
      linarith
    have hpow_lhs : ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (2 : ℝ) ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hexp : (p : ℝ) / (q : ℝ) * (q : ℝ) = (p : ℝ) := by field_simp [hqR]
      rw [hexp, Real.rpow_natCast]
    rw [← hpow_lhs, ← hyR] at hdiv
    exact lt_of_pow_lt_pow_left₀ q hposR.le hdiv
  · rintro ⟨hposR, hlt⟩
    have hy_pos : ratRepLt (false, 0, 1) y = true := by
      rw [ratRepLt_iff]
      have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
      rw [h0]
      exact Rat.cast_pos.mp hposR
    obtain ⟨_, hn, hd, hyR⟩ := ratRep_pos_parts hy_pos
    refine ⟨⟨hy_pos, hq⟩, ?_⟩
    have hpow_lt : ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q < (ratRepToRat y : ℝ) ^ q :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) hq.ne'
    have hpow_lhs : ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (2 : ℝ) ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hexp : (p : ℝ) / (q : ℝ) * (q : ℝ) = (p : ℝ) := by field_simp [hqR]
      rw [hexp, Real.rpow_natCast]
    rw [hpow_lhs, hyR, div_pow, lt_div_iff₀ (by positivity)] at hpow_lt
    exact_mod_cast hpow_lt

lemma primrec_ratPow2NegLt :
    Primrec (fun t : RatRep × ℕ × ℕ => ratPow2NegLt t.1 t.2.1 t.2.2) := by
  unfold ratPow2NegLt
  have hy : Primrec (fun t : RatRep × ℕ × ℕ => t.1) := Primrec.fst
  have hp : Primrec (fun t : RatRep × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun t : RatRep × ℕ × ℕ => t.2.2) := Primrec.snd.comp Primrec.snd
  have h1 := primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) hy
  have h2 := (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) hq
  have h3 := (PrimrecRel.decide Primrec.nat_lt).comp
    (primrec_nat_pow.comp (Primrec.snd.comp (Primrec.snd.comp hy)) hq)
    (Primrec.nat_mul.comp
      (primrec_nat_pow.comp (Primrec.fst.comp (Primrec.snd.comp hy)) hq)
      (primrec_nat_pow.comp (Primrec.const 2) hp))
  exact Primrec.and.comp (Primrec.and.comp h1 h2) h3

lemma primrec_ratPow2NegGt :
    Primrec (fun t : RatRep × ℕ × ℕ => ratPow2NegGt t.1 t.2.1 t.2.2) := by
  unfold ratPow2NegGt
  have hy : Primrec (fun t : RatRep × ℕ × ℕ => t.1) := Primrec.fst
  have hp : Primrec (fun t : RatRep × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun t : RatRep × ℕ × ℕ => t.2.2) := Primrec.snd.comp Primrec.snd
  have h1 := primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) hy
  have h2 := (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) hq
  have h3 := (PrimrecRel.decide Primrec.nat_lt).comp
    (Primrec.nat_mul.comp
      (primrec_nat_pow.comp (Primrec.fst.comp (Primrec.snd.comp hy)) hq)
      (primrec_nat_pow.comp (Primrec.const 2) hp))
    (primrec_nat_pow.comp (Primrec.snd.comp (Primrec.snd.comp hy)) hq)
  exact Primrec.and.comp (Primrec.and.comp h1 h2) h3

lemma primrec_ratPow2PosLt :
    Primrec (fun t : RatRep × ℕ × ℕ => ratPow2PosLt t.1 t.2.1 t.2.2) := by
  unfold ratPow2PosLt
  have hy : Primrec (fun t : RatRep × ℕ × ℕ => t.1) := Primrec.fst
  have hp : Primrec (fun t : RatRep × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun t : RatRep × ℕ × ℕ => t.2.2) := Primrec.snd.comp Primrec.snd
  have h1 := primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) hy
  have h2 := (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) hq
  have h3 := (PrimrecRel.decide Primrec.nat_lt).comp
    (Primrec.nat_mul.comp (primrec_nat_pow.comp (Primrec.const 2) hp)
      (primrec_nat_pow.comp (Primrec.snd.comp (Primrec.snd.comp hy)) hq))
    (primrec_nat_pow.comp (Primrec.fst.comp (Primrec.snd.comp hy)) hq)
  exact Primrec.and.comp (Primrec.and.comp h1 h2) h3

/-- Compute upper-vector rhs sum `∑_u μ_u l_g(u)` for `checkGridNotUpper`. -/
def checkGridNotUpperRhs (b N_l g N_mu Xb : ℕ) (muFlat : List ℕ) : RatRep :=
  let L_cnt := b * N_l + 1
  ratSumRange Xb (fun u =>
    ratRepMul (false, muFlat.getD u 0, N_mu) (false, digitAt L_cnt g u, N_l))

/-- Compute marginal minimum sum `∑_i min_a ∑_u μ_u c(x_u, q_i, a)` for `checkGridNotUpper`. -/
def checkGridNotUpperLhs (d : LossTableData) (b N_mu Xb : ℕ)
    (muFlat qFlat : List ℕ) : RatRep :=
  ratSumRange b (fun i =>
    let qi := qFlat.getD i 0
    ratMinRange d.2.2.1 (fun a =>
      ratSumRange Xb (fun u =>
        ratRepMul (false, muFlat.getD u 0, N_mu)
          (tableDataCost d (digitAt d.1 u i) qi a)))
      (false, b, 1))

/-- Check `μ ∉ U_b(l_g)` via a rational `μ` and `qVec : Fin b → Fin Q` (`ratSum`). -/
def checkGridNotUpper (d : LossTableData) (b N_l g N_mu : ℕ)
    (muFlat qFlat : List ℕ) : Bool :=
  let Q := d.2.1
  let Xb := d.1 ^ b
  (decide (sumRange Xb (fun u => muFlat.getD u 0) = N_mu)) &&
  (allRange b (fun i => decide (qFlat.getD i 0 < Q))) &&
  ratRepLt (checkGridNotUpperRhs b N_l g N_mu Xb muFlat)
    (checkGridNotUpperLhs d b N_mu Xb muFlat qFlat)

/-- Check one `l_g` grid point in `checkVbLt`. -/
def checkVbLtStep (d : LossTableData) (b N_P N_l N_mu : ℕ) (s θ yErr : RatRep)
    (pCounts : List ℕ) (yU : List RatRep) (muAll qAll : List ℕ) (g : ℕ) : Bool :=
  let Xb := d.1 ^ b
  let L_cnt := b * N_l + 1
  let yOk := allRange Xb (fun u =>
    let mu_num := digitAt L_cnt g u
    let yu := yU.getD (g * Xb + u) (false, 0, 1)
    ratPow2NegLt yu (s.2.1 * mu_num) (s.2.2 * N_l))
  let sum_val := ratRepMul yErr (ratSumRange Xb (fun u =>
    ratRepMul (false, pCounts.getD u 0, N_P)
      (yU.getD (g * Xb + u) (false, 0, 1))))
  let caseA := yOk && ratRepLt sum_val θ
  let muSlice := (muAll.drop (g * Xb)).take Xb
  let qSlice := (qAll.drop (g * b)).take b
  let caseB := checkGridNotUpper d b N_l g N_mu muSlice qSlice
  caseA || caseB

/-- Check `V_b(T, b, s) < θ` for `s ≥ 0, θ > 0` via finite `l`-grid and `μ`-witnesses. -/
def checkVbLt (d : LossTableData) (b : ℕ) (s θ : RatRep) (w : ℕ) : Bool :=
  let X := d.1
  let Xb := X ^ b
  let p1 := Nat.unpair w
  let N_P := p1.1 + 1
  let p2 := Nat.unpair p1.2
  let N_l := p2.1 + 1
  let p3 := Nat.unpair p2.2
  let N_mu := p3.1 + 1
  let p4 := Nat.unpair p3.2
  let yErrCode := p4.1
  let p5 := Nat.unpair p4.2
  let pCounts := decodeNatList p5.1
  let p6 := Nat.unpair p5.2
  let yUCodes := decodeNatList p6.1
  let p7 := Nat.unpair p6.2
  let muAll := decodeNatList p7.1
  let qAll := decodeNatList p7.2
  let L_cnt := b * N_l + 1
  let G_sz := L_cnt ^ Xb
  Option.casesOn (decodeRatRep yErrCode) false (fun yErr =>
    Option.casesOn (decodeRatList yUCodes) false (fun yU =>
      decide (0 < b) &&
      ratRepLe (false, 0, 1) s && decide (0 < s.2.2) &&
      ratRepLt (false, 0, 1) θ &&
      decide (pCounts.length = Xb) &&
      decide (sumRange Xb (fun u => pCounts.getD u 0) = N_P) &&
      decide (yU.length = G_sz * Xb) &&
      decide (muAll.length = G_sz * Xb) &&
      decide (qAll.length = G_sz * b) &&
      ratPow2PosLt yErr (s.2.1 * b) (s.2.2 * N_l) &&
      allRange G_sz (checkVbLtStep d b N_P N_l N_mu s θ yErr pCounts yU muAll qAll)))

/-- Decoder action-sum normalization check at grid point `g` for `checkVbGt`. -/
def checkVbGtDecOk (Qb b A N_dec g : ℕ) (decAll : List ℕ) : Bool :=
  allRange Qb (fun q =>
    allRange b (fun i =>
      decide (sumRange A (fun a => decAll.getD (((g * Qb + q) * b + i) * A + a) 0) = N_dec)))

/-- Rational block cost for `(u, q)` at grid point `g` in `checkVbGt`. -/
def checkVbGtCostUQ (d : LossTableData) (b Qb N_dec g u q : ℕ) (decAll : List ℕ) : RatRep :=
  ratSumRange b (fun i =>
    ratSumRange d.2.2.1 (fun a =>
      let cnt := decAll.getD (((g * Qb + q) * b + i) * d.2.2.1 + a) 0
      ratRepMul (false, cnt, N_dec)
        (tableDataCost d (digitAt d.1 u i) (digitAt d.2.1 q i) a)))

/-- Exponential-bound verification `zOk` at grid point `g` in `checkVbGt`. -/
def checkVbGtZOk (d : LossTableData) (b Qb Xb N_dec g : ℕ) (s : RatRep)
    (decAll : List ℕ) (zL : List RatRep) : Bool :=
  allRange Xb (fun u =>
    let zu := zL.getD (g * Xb + u) (false, 0, 1)
    allRange Qb (fun q =>
      let cost_uq := checkVbGtCostUQ d b Qb N_dec g u q decAll
      ratPow2NegGt zu (s.2.1 * cost_uq.2.1) (s.2.2 * cost_uq.2.2) &&
        ratRepLe (false, 0, 1) cost_uq && decide (0 < cost_uq.2.2)))

/-- Single `P`-grid point check in `checkVbGt`. -/
def checkVbGtStep (d : LossTableData) (b Qb Xb N_P N_dec : ℕ) (s θ δ : RatRep)
    (decAll : List ℕ) (zL : List RatRep) (g : ℕ) : Bool :=
  if sumRange Xb (fun u => digitAt (N_P + 1) g u) = N_P then
    let decOk := checkVbGtDecOk Qb b d.2.2.1 N_dec g decAll
    let zOk := checkVbGtZOk d b Qb Xb N_dec g s decAll zL
    let sum_val := ratSumRange Xb (fun u =>
      ratRepMul (false, digitAt (N_P + 1) g u, N_P) (zL.getD (g * Xb + u) (false, 0, 1)))
    decOk && zOk && ratRepLt (ratRepAdd θ δ) sum_val
  else true

/-- Check `V_b(T, b, s) > θ` for `s ≥ 0, θ > 0` via finite `P`-grid and `JDecoder` witnesses. -/
def checkVbGt (d : LossTableData) (b : ℕ) (s θ : RatRep) (w : ℕ) : Bool :=
  let X := d.1
  let Q := d.2.1
  let A := d.2.2.1
  let Xb := X ^ b
  let Qb := Q ^ b
  let p1 := Nat.unpair w
  let N_P := p1.1 + 1
  let p2 := Nat.unpair p1.2
  let N_dec := p2.1 + 1
  let p3 := Nat.unpair p2.2
  let δCode := p3.1
  let p4 := Nat.unpair p3.2
  let decAll := decodeNatList p4.1
  let zAll := decodeNatList p4.2
  let M_P := (N_P + 1) ^ Xb
  Option.casesOn (decodeRatRep δCode) false (fun δ =>
    Option.casesOn (decodeRatList zAll) false (fun zL =>
      decide (0 < b) &&
      ratRepLe (false, 0, 1) s && decide (0 < s.2.2) &&
      ratRepLt (false, 0, 1) θ &&
      ratRepLt (false, 0, 1) δ &&
      ratRepLe (false, 4 * Xb, N_P) δ &&
      decide (decAll.length = M_P * Qb * b * A) &&
      decide (zL.length = M_P * Xb) &&
      allRange M_P (checkVbGtStep d b Qb Xb N_P N_dec s θ δ decAll zL)))

lemma primrec_list_drop : Primrec₂ (List.drop : ℕ → List ℕ → List ℕ) :=
  Primrec.list_drop

lemma primrec_list_take : Primrec₂ (List.take : ℕ → List ℕ → List ℕ) :=
  Primrec.list_take

private lemma primrec_checkGridNotUpperRhs :
    Primrec (fun t : (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      checkGridNotUpperRhs t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2 t.2) := by
  unfold checkGridNotUpperRhs
  let T := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ
  have hb : Primrec (fun t : T => t.1.1) := Primrec.fst.comp Primrec.fst
  have hNl : Primrec (fun t : T => t.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hg : Primrec (fun t : T => t.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hNmu : Primrec (fun t : T => t.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hXb : Primrec (fun t : T => t.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hmu : Primrec (fun t : T => t.2) := Primrec.snd
  have hLcnt : Primrec (fun t : T => t.1.1 * t.1.2.1 + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp hb hNl)
  refine primrec_ratSumRange hXb (Primrec₂.mk ?_)
  have hm := Primrec.pair (Primrec.const false)
    (Primrec.pair ((Primrec.list_getD 0).comp (hmu.comp Primrec.fst) Primrec.snd)
      (hNmu.comp Primrec.fst))
  have hdig := primrec_digitAt.comp (Primrec.pair (hLcnt.comp Primrec.fst)
    (Primrec.pair (hg.comp Primrec.fst) Primrec.snd))
  exact primrec_ratRepMul.comp hm
    (Primrec.pair (Primrec.const false) (Primrec.pair hdig (hNl.comp Primrec.fst)))

private lemma primrec_checkGridNotUpperLhs_u :
    Primrec₂ (fun (s : (((LossTableData × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ) (u : ℕ) =>
      ratRepMul (false, s.1.1.2.1.getD u 0, s.1.1.1.2.2.1)
        (tableDataCost s.1.1.1.1 (digitAt s.1.1.1.1.1 u s.1.2)
          (s.1.1.2.2.getD s.1.2 0) s.2)) := by
  unfold Primrec₂
  let Q := ((((LossTableData × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ
  have st : Primrec (fun p : Q => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have si : Primrec (fun p : Q => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have sa : Primrec (fun p : Q => p.1.2) := Primrec.snd.comp Primrec.fst
  have su : Primrec (fun p : Q => p.2) := Primrec.snd
  have hd : Primrec (fun p : Q => p.1.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp st)
  have hX : Primrec (fun p : Q => p.1.1.1.1.1.1) := Primrec.fst.comp hd
  have hNmu : Primrec (fun p : Q => p.1.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp st)))
  have hmu : Primrec (fun p : Q => p.1.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp st)
  have hq : Primrec (fun p : Q => p.1.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp st)
  have hfalse : Primrec (fun _ : Q => false) := Primrec.const false
  have hprob := Primrec.pair hfalse
    (Primrec.pair ((Primrec.list_getD 0).comp hmu su) hNmu)
  have hxi := primrec_digitAt.comp (Primrec.pair hX (Primrec.pair su si))
  have hqi := (Primrec.list_getD 0).comp hq si
  have hcost := primrec_tableDataCost.comp
    (Primrec.pair hd (Primrec.pair hxi (Primrec.pair hqi sa)))
  exact primrec_ratRepMul.comp hprob hcost

private lemma primrec_checkGridNotUpperLhs_a :
    Primrec₂ (fun (s : ((LossTableData × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) (a : ℕ) =>
      ratSumRange s.1.1.2.2.2 (fun u =>
        ratRepMul (false, s.1.2.1.getD u 0, s.1.1.2.2.1)
          (tableDataCost s.1.1.1 (digitAt s.1.1.1.1 u s.2) (s.1.2.2.getD s.2 0) a))) := by
  unfold Primrec₂
  have hXb : Primrec (fun p : (((LossTableData × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
      p.1.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  exact primrec_ratSumRange hXb primrec_checkGridNotUpperLhs_u

private lemma primrec_checkGridNotUpperLhs_i :
    Primrec₂ (fun (t : (LossTableData × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) (i : ℕ) =>
      ratMinRange t.1.1.2.2.1 (fun a =>
        ratSumRange t.1.2.2.2 (fun u =>
          ratRepMul (false, t.2.1.getD u 0, t.1.2.2.1)
            (tableDataCost t.1.1 (digitAt t.1.1.1 u i) (t.2.2.getD i 0) a)))
        (false, t.1.2.1, 1)) := by
  unfold Primrec₂
  let Q := ((LossTableData × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ
  have hA : Primrec (fun p : Q => p.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hb : Primrec (fun p : Q => p.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hfalse : Primrec (fun _ : Q => false) := Primrec.const false
  have hone : Primrec (fun _ : Q => 1) := Primrec.const 1
  exact primrec_ratMinRange hA primrec_checkGridNotUpperLhs_a
    (Primrec.pair hfalse (Primrec.pair hb hone))

private lemma primrec_checkGridNotUpperLhs :
    Primrec (fun t : (LossTableData × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) =>
      checkGridNotUpperLhs t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2.1 t.2.2) := by
  unfold checkGridNotUpperLhs
  have hb : Primrec (fun t : (LossTableData × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) => t.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  exact primrec_ratSumRange hb primrec_checkGridNotUpperLhs_i

lemma primrec_checkGridNotUpper :
    Primrec (fun t : (LossTableData × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) =>
      checkGridNotUpper t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2 t.2.1 t.2.2) := by
  unfold checkGridNotUpper
  let T := (LossTableData × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
  have hd : Primrec (fun t : T => t.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun t : T => t.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hNl : Primrec (fun t : T => t.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hg : Primrec (fun t : T => t.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hNmu : Primrec (fun t : T => t.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hmu : Primrec (fun t : T => t.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun t : T => t.2.2) := Primrec.snd.comp Primrec.snd
  have hX : Primrec (fun t : T => t.1.1.1) := Primrec.fst.comp hd
  have hQ : Primrec (fun t : T => t.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hd)
  have hXb : Primrec (fun t : T => t.1.1.1 ^ t.1.2.1) := primrec_nat_pow.comp hX hb
  have hc1_f : Primrec₂ (fun (t : T) (u : ℕ) => t.2.1.getD u 0) :=
    Primrec₂.mk ((Primrec.list_getD 0).comp (hmu.comp Primrec.fst) Primrec.snd)
  have hc1 := (PrimrecRel.decide Primrec.eq).comp (primrec_sumRange hXb hc1_f) hNmu
  have hc2_f : Primrec₂ (fun (t : T) (i : ℕ) => decide (t.2.2.getD i 0 < t.1.1.2.1)) :=
    Primrec₂.mk ((PrimrecRel.decide Primrec.nat_lt).comp
      ((Primrec.list_getD 0).comp (hq.comp Primrec.fst) Primrec.snd) (hQ.comp Primrec.fst))
  have hc2 := primrec_allRange hb hc2_f
  have hrhs := primrec_checkGridNotUpperRhs.comp
    (Primrec.pair (Primrec.pair hb (Primrec.pair hNl (Primrec.pair hg (Primrec.pair hNmu hXb))))
      hmu)
  have hlhs := primrec_checkGridNotUpperLhs.comp
    (Primrec.pair (Primrec.pair hd (Primrec.pair hb (Primrec.pair hNmu hXb))) (Primrec.pair hmu hq))
  exact Primrec.and.comp (Primrec.and.comp hc1 hc2) (primrec_ratRepLt.comp hrhs hlhs)

private lemma primrec_checkVbLtStep_yOk :
    Primrec₂ (fun (p : ((LossTableData × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
        (List ℕ × List RatRep × List ℕ × List ℕ)) × ℕ) (u : ℕ) =>
      ratPow2NegLt (p.1.2.2.2.1.getD (p.2 * (p.1.1.1.1 ^ p.1.1.2.1) + u) (false, 0, 1))
        (p.1.2.1.1.2.1 * digitAt (p.1.1.2.1 * p.1.1.2.2.2.1 + 1) p.2 u)
        (p.1.2.1.1.2.2 * p.1.1.2.2.2.1)) := by
  unfold Primrec₂
  let P := ((LossTableData × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
    (List ℕ × List RatRep × List ℕ × List ℕ)) × ℕ
  let Q := P × ℕ
  have qp : Primrec (fun q : Q => q.1) := Primrec.fst
  have qu : Primrec (fun q : Q => q.2) := Primrec.snd
  have hq1 : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp qp)
  have hq2 : Primrec (fun q : Q => q.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp qp))
  have hq3 : Primrec (fun q : Q => q.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp qp))
  have hb : Primrec (fun q : Q => q.1.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hq1)
  have hNl : Primrec (fun q : Q => q.1.1.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hq1)))
  have hX : Primrec (fun q : Q => q.1.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp hq1)
  have hXb : Primrec (fun q : Q => q.1.1.1.1.1 ^ q.1.1.1.2.1) := primrec_nat_pow.comp hX hb
  have hg : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp qp
  have hs : Primrec (fun q : Q => q.1.1.2.1.1) := Primrec.fst.comp hq2
  have hyU : Primrec (fun q : Q => q.1.1.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hq3)
  have hLcnt : Primrec (fun q : Q => q.1.1.1.2.1 * q.1.1.1.2.2.2.1 + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp hb hNl)
  have qyu := (Primrec.list_getD (false, 0, 1)).comp hyU
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hg hXb) qu)
  have qdig := primrec_digitAt.comp (Primrec.pair hLcnt (Primrec.pair hg qu))
  have qp_exp := Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp hs)) qdig
  have qq_exp := Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.snd.comp hs)) hNl
  have hres := primrec_ratPow2NegLt.comp (Primrec.pair qyu (Primrec.pair qp_exp qq_exp))
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkVbLtStep_sum :
    Primrec₂ (fun (p : ((LossTableData × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
        (List ℕ × List RatRep × List ℕ × List ℕ)) × ℕ) (u : ℕ) =>
      ratRepMul (false, p.1.2.2.1.getD u 0, p.1.1.2.2.1)
        (p.1.2.2.2.1.getD (p.2 * (p.1.1.1.1 ^ p.1.1.2.1) + u) (false, 0, 1))) := by
  unfold Primrec₂
  let P := ((LossTableData × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
    (List ℕ × List RatRep × List ℕ × List ℕ)) × ℕ
  let Q := P × ℕ
  have qp : Primrec (fun q : Q => q.1) := Primrec.fst
  have qu : Primrec (fun q : Q => q.2) := Primrec.snd
  have hq1 : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp qp)
  have hq3 : Primrec (fun q : Q => q.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp qp))
  have hb : Primrec (fun q : Q => q.1.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hq1)
  have hNP : Primrec (fun q : Q => q.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hq1))
  have hX : Primrec (fun q : Q => q.1.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp hq1)
  have hXb : Primrec (fun q : Q => q.1.1.1.1.1 ^ q.1.1.1.2.1) := primrec_nat_pow.comp hX hb
  have hg : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp qp
  have hpC : Primrec (fun q : Q => q.1.1.2.2.1) := Primrec.fst.comp hq3
  have hyU : Primrec (fun q : Q => q.1.1.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hq3)
  have hfalse : Primrec (fun _ : Q => false) := Primrec.const false
  have qpu := Primrec.pair hfalse (Primrec.pair ((Primrec.list_getD 0).comp hpC qu) hNP)
  have qyu := (Primrec.list_getD (false, 0, 1)).comp hyU
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hg hXb) qu)
  have hres := primrec_ratRepMul.comp qpu qyu
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkVbLtStep :
    Primrec (fun p :
      ((LossTableData × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
        (List ℕ × List RatRep × List ℕ × List ℕ)) × ℕ =>
      checkVbLtStep p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2
        p.1.2.1.1 p.1.2.1.2.1 p.1.2.1.2.2 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
        p.1.2.2.2.2.2 p.2) := by
  unfold checkVbLtStep
  let P := ((LossTableData × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
    (List ℕ × List RatRep × List ℕ × List ℕ)) × ℕ
  have hq1 : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hq2 : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq3 : Primrec (fun p : P => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hg : Primrec (fun p : P => p.2) := Primrec.snd
  have hd : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp hq1
  have hb : Primrec (fun p : P => p.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hq1)
  have hNl : Primrec (fun p : P => p.1.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hq1)))
  have hNmu : Primrec (fun p : P => p.1.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hq1)))
  have hθ : Primrec (fun p : P => p.1.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hq2)
  have hyErr : Primrec (fun p : P => p.1.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hq2)
  have hmuAll : Primrec (fun p : P => p.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hq3))
  have hqAll : Primrec (fun p : P => p.1.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hq3))
  have hXb_raw := primrec_nat_pow.comp (Primrec.fst.comp hd) hb
  have hXb : Primrec (fun p : P => p.1.1.1.1 ^ p.1.1.2.1) := hXb_raw.of_eq (fun _ => rfl)
  have hyOk := primrec_allRange hXb primrec_checkVbLtStep_yOk
  have hsumVal := primrec_ratRepMul.comp hyErr (primrec_ratSumRange hXb primrec_checkVbLtStep_sum)
  have hcaseA := Primrec.and.comp hyOk (primrec_ratRepLt.comp hsumVal hθ)
  have hmuSlice := primrec_list_take.comp hXb
    (primrec_list_drop.comp (Primrec.nat_mul.comp hg hXb) hmuAll)
  have hqSlice := primrec_list_take.comp hb
    (primrec_list_drop.comp (Primrec.nat_mul.comp hg hb) hqAll)
  have hcaseB := primrec_checkGridNotUpper.comp
    (Primrec.pair (Primrec.pair hd (Primrec.pair hb (Primrec.pair hNl (Primrec.pair hg hNmu))))
      (Primrec.pair hmuSlice hqSlice))
  have hres := Primrec.or.comp hcaseA hcaseB
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkVbLt_pSum :
    Primrec₂ (fun (c : (((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep) × List RatRep)
        (u : ℕ) =>
      (decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair
        (Nat.unpair c.1.1.2).2).2).2).2).1).getD u 0) := by
  unfold Primrec₂
  let Q := ((((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep) × List RatRep) × ℕ
  have ct : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hp5 : Primrec (fun q : Q =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair q.1.1.1.2).2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp ct)))))))))
  have hpCounts := primrec_decodeNatList.comp (Primrec.fst.comp hp5)
  have hres := (Primrec.list_getD 0).comp hpCounts Primrec.snd
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkVbLt_step :
    Primrec₂ (fun (c : (((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep) × List RatRep)
        (g : ℕ) =>
      let t := c.1.1
      let d := t.1.1
      let b := t.1.2.1
      let s := t.1.2.2.1
      let θ := t.1.2.2.2
      let p1 := Nat.unpair t.2
      let N_P := p1.1 + 1
      let p2 := Nat.unpair p1.2
      let N_l := p2.1 + 1
      let p3 := Nat.unpair p2.2
      let N_mu := p3.1 + 1
      let p4 := Nat.unpair p3.2
      let p5 := Nat.unpair p4.2
      let pCounts := decodeNatList p5.1
      let p6 := Nat.unpair p5.2
      let p7 := Nat.unpair p6.2
      let muAll := decodeNatList p7.1
      let qAll := decodeNatList p7.2
      checkVbLtStep d b N_P N_l N_mu s θ c.1.2 pCounts c.2 muAll qAll g) := by
  unfold Primrec₂
  dsimp only
  let Q := ((((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep) × List RatRep) × ℕ
  have rp : Primrec (fun r : Q => r.1) := Primrec.fst
  have ct : Primrec (fun r : Q => r.1.1.1) := Primrec.fst.comp (Primrec.fst.comp rp)
  have cyErr : Primrec (fun r : Q => r.1.1.2) := Primrec.snd.comp (Primrec.fst.comp rp)
  have cyU : Primrec (fun r : Q => r.1.2) := Primrec.snd.comp rp
  have hd : Primrec (fun r : Q => r.1.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp ct)
  have hb : Primrec (fun r : Q => r.1.1.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp ct))
  have hs : Primrec (fun r : Q => r.1.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp ct)))
  have hθ : Primrec (fun r : Q => r.1.1.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp ct)))
  have hp1 : Primrec (fun r : Q => Nat.unpair r.1.1.1.2) :=
    Primrec.unpair.comp (Primrec.snd.comp ct)
  have hNP : Primrec (fun r : Q => (Nat.unpair r.1.1.1.2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp hp1)
  have hp2 : Primrec (fun r : Q => Nat.unpair (Nat.unpair r.1.1.1.2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp1)
  have hNl : Primrec (fun r : Q => (Nat.unpair (Nat.unpair r.1.1.1.2).2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp hp2)
  have hp3 : Primrec (fun r : Q => Nat.unpair (Nat.unpair (Nat.unpair r.1.1.1.2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp2)
  have hNmu : Primrec (fun r : Q =>
      (Nat.unpair (Nat.unpair (Nat.unpair r.1.1.1.2).2).2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp hp3)
  have hp4 : Primrec (fun r : Q =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair r.1.1.1.2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp3)
  have hp5 : Primrec (fun r : Q =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair r.1.1.1.2).2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp4)
  have hpCounts := primrec_decodeNatList.comp (Primrec.fst.comp hp5)
  have hp6 : Primrec (fun r : Q =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair
        (Nat.unpair r.1.1.1.2).2).2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp5)
  have hp7 : Primrec (fun r : Q =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair
        (Nat.unpair r.1.1.1.2).2).2).2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp6)
  have hmuAll := primrec_decodeNatList.comp (Primrec.fst.comp hp7)
  have hqAll := primrec_decodeNatList.comp (Primrec.snd.comp hp7)
  have r1 := Primrec.pair hd (Primrec.pair hb (Primrec.pair hNP (Primrec.pair hNl hNmu)))
  have r2 := Primrec.pair hs (Primrec.pair hθ cyErr)
  have r3 := Primrec.pair hpCounts (Primrec.pair cyU (Primrec.pair hmuAll hqAll))
  have hres := primrec_checkVbLtStep.comp
    (Primrec.pair (Primrec.pair r1 (Primrec.pair r2 r3)) Primrec.snd)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkVbLt_some2 :
    Primrec₂ (fun (p : ((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep)
        (yU : List RatRep) =>
      let t := p.1
      let d := t.1.1
      let b := t.1.2.1
      let s := t.1.2.2.1
      let θ := t.1.2.2.2
      let Xb := d.1 ^ b
      let p1 := Nat.unpair t.2
      let N_P := p1.1 + 1
      let p2 := Nat.unpair p1.2
      let N_l := p2.1 + 1
      let p3 := Nat.unpair p2.2
      let N_mu := p3.1 + 1
      let p4 := Nat.unpair p3.2
      let p5 := Nat.unpair p4.2
      let pCounts := decodeNatList p5.1
      let p6 := Nat.unpair p5.2
      let p7 := Nat.unpair p6.2
      let muAll := decodeNatList p7.1
      let qAll := decodeNatList p7.2
      let G_sz := (b * N_l + 1) ^ Xb
      let yErr := p.2
      decide (0 < b) && ratRepLe (false, 0, 1) s && decide (0 < s.2.2) &&
      ratRepLt (false, 0, 1) θ && decide (pCounts.length = Xb) &&
      decide (sumRange Xb (fun u => pCounts.getD u 0) = N_P) &&
      decide (yU.length = G_sz * Xb) && decide (muAll.length = G_sz * Xb) &&
      decide (qAll.length = G_sz * b) && ratPow2PosLt yErr (s.2.1 * b) (s.2.2 * N_l) &&
      allRange G_sz (checkVbLtStep d b N_P N_l N_mu s θ yErr pCounts yU muAll qAll)) := by
  unfold Primrec₂
  dsimp only
  let C := (((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep) × List RatRep
  have ct : Primrec (fun c : C => c.1.1) := Primrec.fst.comp Primrec.fst
  have cyErr : Primrec (fun c : C => c.1.2) := Primrec.snd.comp Primrec.fst
  have cyU : Primrec (fun c : C => c.2) := Primrec.snd
  have hd : Primrec (fun c : C => c.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp ct)
  have hb : Primrec (fun c : C => c.1.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp ct))
  have hs : Primrec (fun c : C => c.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp ct)))
  have hθ : Primrec (fun c : C => c.1.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp ct)))
  have hXb_raw := primrec_nat_pow.comp (Primrec.fst.comp hd) hb
  have hXb : Primrec (fun c : C => c.1.1.1.1.1 ^ c.1.1.1.2.1) := hXb_raw.of_eq (fun _ => rfl)
  have hp1 : Primrec (fun c : C => Nat.unpair c.1.1.2) :=
    Primrec.unpair.comp (Primrec.snd.comp ct)
  have hNP : Primrec (fun c : C => (Nat.unpair c.1.1.2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp hp1)
  have hp2 : Primrec (fun c : C => Nat.unpair (Nat.unpair c.1.1.2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp1)
  have hNl : Primrec (fun c : C => (Nat.unpair (Nat.unpair c.1.1.2).2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp hp2)
  have hp3 : Primrec (fun c : C => Nat.unpair (Nat.unpair (Nat.unpair c.1.1.2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp2)
  have hp4 : Primrec (fun c : C =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair c.1.1.2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp3)
  have hp5 : Primrec (fun c : C =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair c.1.1.2).2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp4)
  have hpCounts := primrec_decodeNatList.comp (Primrec.fst.comp hp5)
  have hp6 : Primrec (fun c : C =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair
        (Nat.unpair c.1.1.2).2).2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp5)
  have hp7 : Primrec (fun c : C =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair
        (Nat.unpair c.1.1.2).2).2).2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp6)
  have hmuAll := primrec_decodeNatList.comp (Primrec.fst.comp hp7)
  have hqAll := primrec_decodeNatList.comp (Primrec.snd.comp hp7)
  have hGsz_raw := primrec_nat_pow.comp (Primrec.succ.comp (Primrec.nat_mul.comp hb hNl)) hXb
  have hGsz : Primrec (fun c : C =>
      (c.1.1.1.2.1 * ((Nat.unpair (Nat.unpair c.1.1.2).2).1 + 1) + 1) ^
        (c.1.1.1.1.1 ^ c.1.1.1.2.1)) := hGsz_raw.of_eq (fun _ => rfl)
  have hzero : Primrec (fun _ : C => 0) := Primrec.const 0
  have hzRat : Primrec (fun _ : C => (false, 0, 1)) := Primrec.const (false, 0, 1)
  have hb_pos := (PrimrecRel.decide Primrec.nat_lt).comp hzero hb
  have hs_nn := primrec_ratRepLe.comp hzRat hs
  have hs_den := (PrimrecRel.decide Primrec.nat_lt).comp
    hzero (Primrec.snd.comp (Primrec.snd.comp hs))
  have hθ_pos := primrec_ratRepLt.comp hzRat hθ
  have hp_len := (PrimrecRel.decide Primrec.eq).comp (Primrec.list_length.comp hpCounts) hXb
  have hp_sum := (PrimrecRel.decide Primrec.eq).comp
    (primrec_sumRange hXb primrec_checkVbLt_pSum) hNP
  have hy_len := (PrimrecRel.decide Primrec.eq).comp
    (Primrec.list_length.comp cyU) (Primrec.nat_mul.comp hGsz hXb)
  have hmu_len := (PrimrecRel.decide Primrec.eq).comp
    (Primrec.list_length.comp hmuAll) (Primrec.nat_mul.comp hGsz hXb)
  have hq_len := (PrimrecRel.decide Primrec.eq).comp
    (Primrec.list_length.comp hqAll) (Primrec.nat_mul.comp hGsz hb)
  have hyErr_ok := primrec_ratPow2PosLt.comp (Primrec.pair cyErr (Primrec.pair
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp hs)) hb)
    (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.snd.comp hs)) hNl)))
  have hstep := primrec_allRange hGsz primrec_checkVbLt_step
  have hres := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp (Primrec.and.comp hb_pos hs_nn) hs_den) hθ_pos)
      hp_len) hp_sum) hy_len) hmu_len) hq_len) hyErr_ok) hstep
  exact hres.of_eq (fun _ => by dsimp only)

private lemma primrec_checkVbLt_some1 :
    Primrec₂ (σ := Bool) (fun (t : (LossTableData × ℕ × RatRep × RatRep) × ℕ) (yErr : RatRep) =>
      Option.casesOn (decodeRatList (decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair
        (Nat.unpair (Nat.unpair (Nat.unpair t.2).2).2).2).2).2).1)) false
        (fun yU =>
          let d := t.1.1
          let b := t.1.2.1
          let s := t.1.2.2.1
          let θ := t.1.2.2.2
          let Xb := d.1 ^ b
          let p1 := Nat.unpair t.2
          let N_P := p1.1 + 1
          let p2 := Nat.unpair p1.2
          let N_l := p2.1 + 1
          let p3 := Nat.unpair p2.2
          let N_mu := p3.1 + 1
          let p4 := Nat.unpair p3.2
          let p5 := Nat.unpair p4.2
          let pCounts := decodeNatList p5.1
          let p6 := Nat.unpair p5.2
          let p7 := Nat.unpair p6.2
          let muAll := decodeNatList p7.1
          let qAll := decodeNatList p7.2
          let G_sz := (b * N_l + 1) ^ Xb
          decide (0 < b) && ratRepLe (false, 0, 1) s && decide (0 < s.2.2) &&
          ratRepLt (false, 0, 1) θ && decide (pCounts.length = Xb) &&
          decide (sumRange Xb (fun u => pCounts.getD u 0) = N_P) &&
          decide (yU.length = G_sz * Xb) && decide (muAll.length = G_sz * Xb) &&
          decide (qAll.length = G_sz * b) && ratPow2PosLt yErr (s.2.1 * b) (s.2.2 * N_l) &&
          allRange G_sz (checkVbLtStep d b N_P N_l N_mu s θ yErr pCounts yU muAll qAll))) := by
  unfold Primrec₂
  let Q := ((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep
  have hyUOpt : Primrec (fun q : Q =>
      decodeRatList (decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair
        (Nat.unpair (Nat.unpair q.1.2).2).2).2).2).2).1)) :=
    primrec_decodeRatList.comp (primrec_decodeNatList.comp (Primrec.fst.comp
      (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
        (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
          (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
            (Primrec.snd.comp Primrec.fst))))))))))))))
  have hres := Primrec.option_casesOn hyUOpt (Primrec.const false) primrec_checkVbLt_some2
  exact hres.of_eq (fun _ => by dsimp only)

lemma primrec_checkVbLt :
    Primrec (fun t : (LossTableData × ℕ × RatRep × RatRep) × ℕ =>
      checkVbLt t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2) := by
  unfold checkVbLt
  have hyErrOpt : Primrec (fun t : (LossTableData × ℕ × RatRep × RatRep) × ℕ =>
      decodeRatRep (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair t.2).2).2).2).1) :=
    primrec_decodeRatRep.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
        (Primrec.unpair.comp Primrec.snd))))))))
  have hres := Primrec.option_casesOn hyErrOpt (Primrec.const false) primrec_checkVbLt_some1
  exact hres.of_eq (fun _ => by dsimp only)

private lemma primrec_checkVbGtDecOk :
    Primrec (fun p : (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      checkVbGtDecOk p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) := by
  unfold checkVbGtDecOk
  let P := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ
  have hQb : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hA : Primrec (fun p : P => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hNdec : Primrec (fun p : P => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hg : Primrec (fun p : P => p.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hdecAll : Primrec (fun p : P => p.2) := Primrec.snd
  have hsum : Primrec₂ (fun (r : (P × ℕ) × ℕ) (a : ℕ) =>
      r.1.1.2.getD (((r.1.1.1.2.2.2.2 * r.1.1.1.1 + r.1.2) * r.1.1.1.2.1 + r.2) *
        r.1.1.1.2.2.1 + a) 0) := by
    refine Primrec₂.mk ?_
    have sp : Primrec (fun s : (((P × ℕ) × ℕ) × ℕ) => s.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have sq : Primrec (fun s : (((P × ℕ) × ℕ) × ℕ) => s.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have si : Primrec (fun s : (((P × ℕ) × ℕ) × ℕ) => s.1.2) := Primrec.snd.comp Primrec.fst
    have hidx := Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (hg.comp sp) (hQb.comp sp)) sq)
            (hb.comp sp))
          si)
        (hA.comp sp))
      Primrec.snd
    exact (Primrec.list_getD 0).comp (hdecAll.comp sp) hidx
  have hi : Primrec₂ (fun (r : P × ℕ) (i : ℕ) =>
      decide (sumRange r.1.1.2.2.1 (fun a => r.1.2.getD
        (((r.1.1.2.2.2.2 * r.1.1.1 + r.2) * r.1.1.2.1 + i) * r.1.1.2.2.1 + a) 0) =
        r.1.1.2.2.2.1)) :=
    Primrec₂.mk ((PrimrecRel.decide Primrec.eq).comp
      (primrec_sumRange (hA.comp (Primrec.fst.comp Primrec.fst)) hsum)
      (hNdec.comp (Primrec.fst.comp Primrec.fst)))
  exact primrec_allRange hQb (Primrec₂.mk (primrec_allRange (hb.comp Primrec.fst) hi))

private lemma primrec_checkVbGtCostUQ :
    Primrec (fun p : (LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      checkVbGtCostUQ p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
        p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2 p.2) := by
  unfold checkVbGtCostUQ
  let P := (LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ
  have hd : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hQb : Primrec (fun p : P => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hNdec : Primrec (fun p : P => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hg : Primrec (fun p : P => p.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hu : Primrec (fun p : P => p.1.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
  have hq : Primrec (fun p : P => p.1.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
  have hdecAll : Primrec (fun p : P => p.2) := Primrec.snd
  have hX : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp hd
  have hQ : Primrec (fun p : P => p.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hd)
  have hA : Primrec (fun p : P => p.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hd))
  have hterm : Primrec₂ (fun (r : P × ℕ) (a : ℕ) =>
      let cnt := r.1.2.getD (((r.1.1.2.2.2.2.1 * r.1.1.2.2.1 + r.1.1.2.2.2.2.2.2) *
        r.1.1.2.1 + r.2) * r.1.1.1.2.2.1 + a) 0
      ratRepMul (false, cnt, r.1.1.2.2.2.1) (tableDataCost r.1.1.1
        (digitAt r.1.1.1.1 r.1.1.2.2.2.2.2.1 r.2)
        (digitAt r.1.1.1.2.1 r.1.1.2.2.2.2.2.2 r.2) a)) := by
    refine Primrec₂.mk ?_
    have sp : Primrec (fun s : (P × ℕ) × ℕ => s.1.1) := Primrec.fst.comp Primrec.fst
    have si : Primrec (fun s : (P × ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
    have hidx := Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (hg.comp sp) (hQb.comp sp)) (hq.comp sp))
            (hb.comp sp))
          si)
        (hA.comp sp))
      Primrec.snd
    have hcnt := (Primrec.list_getD 0).comp (hdecAll.comp sp) hidx
    have hprob := Primrec.pair (Primrec.const false) (Primrec.pair hcnt (hNdec.comp sp))
    have hxi := primrec_digitAt.comp (Primrec.pair (hX.comp sp) (Primrec.pair (hu.comp sp) si))
    have hqi := primrec_digitAt.comp (Primrec.pair (hQ.comp sp) (Primrec.pair (hq.comp sp) si))
    have hcost := primrec_tableDataCost.comp (Primrec.pair (hd.comp sp)
      (Primrec.pair hxi (Primrec.pair hqi Primrec.snd)))
    exact primrec_ratRepMul.comp hprob hcost
  exact primrec_ratSumRange hb (Primrec₂.mk (primrec_ratSumRange (hA.comp Primrec.fst) hterm))

private lemma primrec_checkVbGtZOk :
    Primrec (fun p : (LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ) × RatRep × (List ℕ × List RatRep) =>
      checkVbGtZOk p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2
        p.2.1 p.2.2.1 p.2.2.2) := by
  unfold checkVbGtZOk
  let P := (LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ) × RatRep × (List ℕ × List RatRep)
  have hd : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hQb : Primrec (fun p : P => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hXb : Primrec (fun p : P => p.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hNdec : Primrec (fun p : P => p.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hg : Primrec (fun p : P => p.1.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hs : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hdecAll : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hzL : Primrec (fun p : P => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hpair : Primrec₂ (fun (r : P × ℕ) (q : ℕ) =>
      let zu := r.1.2.2.2.getD (r.1.1.2.2.2.2.2 * r.1.1.2.2.2.1 + r.2) (false, 0, 1)
      let cost_uq := checkVbGtCostUQ r.1.1.1 r.1.1.2.1 r.1.1.2.2.1 r.1.1.2.2.2.2.1
        r.1.1.2.2.2.2.2 r.2 q r.1.2.2.1
      ratPow2NegGt zu (r.1.2.1.2.1 * cost_uq.2.1) (r.1.2.1.2.2 * cost_uq.2.2) &&
        ratRepLe (false, 0, 1) cost_uq && decide (0 < cost_uq.2.2)) := by
    refine Primrec₂.mk ?_
    have sp : Primrec (fun s : (P × ℕ) × ℕ => s.1.1) := Primrec.fst.comp Primrec.fst
    have su : Primrec (fun s : (P × ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
    have sq : Primrec (fun s : (P × ℕ) × ℕ => s.2) := Primrec.snd
    have hzu := (Primrec.list_getD (false, 0, 1)).comp (hzL.comp sp)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (hg.comp sp) (hXb.comp sp)) su)
    have hcost := primrec_checkVbGtCostUQ.comp (Primrec.pair
      (Primrec.pair (hd.comp sp) (Primrec.pair (hb.comp sp) (Primrec.pair (hQb.comp sp)
        (Primrec.pair (hNdec.comp sp) (Primrec.pair (hg.comp sp) (Primrec.pair su sq))))))
      (hdecAll.comp sp))
    have hp_exp := Primrec.nat_mul.comp
      (Primrec.fst.comp (Primrec.snd.comp (hs.comp sp))) (Primrec.fst.comp (Primrec.snd.comp hcost))
    have hq_exp := Primrec.nat_mul.comp
      (Primrec.snd.comp (Primrec.snd.comp (hs.comp sp))) (Primrec.snd.comp (Primrec.snd.comp hcost))
    have hc1 := primrec_ratPow2NegGt.comp (Primrec.pair hzu (Primrec.pair hp_exp hq_exp))
    have hc2 := primrec_ratRepLe.comp (Primrec.const (false, 0, 1)) hcost
    have hc3 := (PrimrecRel.decide Primrec.nat_lt).comp
      (Primrec.const 0) (Primrec.snd.comp (Primrec.snd.comp hcost))
    exact Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3
  exact primrec_allRange hXb (Primrec₂.mk (primrec_allRange (hQb.comp Primrec.fst) hpair))

private lemma primrec_checkVbGtStep_cond :
    Primrec₂ (fun (p : ((LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
        (List ℕ × List RatRep)) × ℕ) (u : ℕ) =>
      digitAt (p.1.1.2.2.2.2.1 + 1) p.2 u) := by
  unfold Primrec₂
  let P := ((LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
    (List ℕ × List RatRep)) × ℕ
  have hNP1 : Primrec (fun s : P × ℕ => s.1.1.1.2.2.2.2.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))
  have hg : Primrec (fun s : P × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
  have hres := primrec_digitAt.comp (Primrec.pair hNP1 (Primrec.pair hg Primrec.snd))
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkVbGtStep_sum :
    Primrec₂ (fun (p : ((LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
        (List ℕ × List RatRep)) × ℕ) (u : ℕ) =>
      ratRepMul (false, digitAt (p.1.1.2.2.2.2.1 + 1) p.2 u, p.1.1.2.2.2.2.1)
        (p.1.2.2.2.getD (p.2 * p.1.1.2.2.2.1 + u) (false, 0, 1))) := by
  unfold Primrec₂
  let P := ((LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
    (List ℕ × List RatRep)) × ℕ
  let Q := P × ℕ
  have sp : Primrec (fun s : Q => s.1) := Primrec.fst
  have su : Primrec (fun s : Q => s.2) := Primrec.snd
  have hq1 : Primrec (fun s : Q => s.1.1.1) := Primrec.fst.comp (Primrec.fst.comp sp)
  have hXb : Primrec (fun s : Q => s.1.1.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hq1)))
  have hNP : Primrec (fun s : Q => s.1.1.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp hq1))))
  have hg : Primrec (fun s : Q => s.1.2) := Primrec.snd.comp sp
  have hzL : Primrec (fun s : Q => s.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp sp)))
  have hfalse : Primrec (fun _ : Q => false) := Primrec.const false
  have hpu := Primrec.pair hfalse (Primrec.pair
    (primrec_digitAt.comp (Primrec.pair (Primrec.succ.comp hNP) (Primrec.pair hg su))) hNP)
  have hzu := (Primrec.list_getD (false, 0, 1)).comp hzL
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hg hXb) su)
  have hres := primrec_ratRepMul.comp hpu hzu
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkVbGtStep :
    Primrec (fun p :
      ((LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
        (List ℕ × List RatRep)) × ℕ =>
      checkVbGtStep p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2.1
        p.1.1.2.2.2.2.2 p.1.2.1.1 p.1.2.1.2.1 p.1.2.1.2.2 p.1.2.2.1 p.1.2.2.2 p.2) := by
  unfold checkVbGtStep
  let P := ((LossTableData × ℕ × ℕ × ℕ × ℕ × ℕ) × (RatRep × RatRep × RatRep) ×
    (List ℕ × List RatRep)) × ℕ
  have hq1 : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hq2 : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq3 : Primrec (fun p : P => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hg : Primrec (fun p : P => p.2) := Primrec.snd
  have hd : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp hq1
  have hb : Primrec (fun p : P => p.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hq1)
  have hQb : Primrec (fun p : P => p.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hq1))
  have hXb : Primrec (fun p : P => p.1.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hq1)))
  have hNP : Primrec (fun p : P => p.1.1.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp hq1))))
  have hNdec : Primrec (fun p : P => p.1.1.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp hq1))))
  have hs : Primrec (fun p : P => p.1.2.1.1) := Primrec.fst.comp hq2
  have hθ : Primrec (fun p : P => p.1.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hq2)
  have hδ : Primrec (fun p : P => p.1.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hq2)
  have hdecAll : Primrec (fun p : P => p.1.2.2.1) := Primrec.fst.comp hq3
  have hzL : Primrec (fun p : P => p.1.2.2.2) := Primrec.snd.comp hq3
  have hA : Primrec (fun p : P => p.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hd))
  have hcond := Primrec.eq.comp (primrec_sumRange hXb primrec_checkVbGtStep_cond) hNP
  have hdecOk := primrec_checkVbGtDecOk.comp (Primrec.pair
    (Primrec.pair hQb (Primrec.pair hb (Primrec.pair hA (Primrec.pair hNdec hg)))) hdecAll)
  have hzOk := primrec_checkVbGtZOk.comp (Primrec.pair
    (Primrec.pair hd (Primrec.pair hb (Primrec.pair hQb
      (Primrec.pair hXb (Primrec.pair hNdec hg)))))
    (Primrec.pair hs (Primrec.pair hdecAll hzL)))
  have hsumVal := primrec_ratSumRange hXb primrec_checkVbGtStep_sum
  have hbody := Primrec.and.comp (Primrec.and.comp hdecOk hzOk)
    (primrec_ratRepLt.comp (primrec_ratRepAdd.comp hθ hδ) hsumVal)
  have hres := Primrec.ite hcond hbody (Primrec.const true)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkVbGt_step :
    Primrec₂ (fun (c : (((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep) × List RatRep)
        (g : ℕ) =>
      let t := c.1.1
      let d := t.1.1
      let b := t.1.2.1
      let s := t.1.2.2.1
      let θ := t.1.2.2.2
      let Xb := d.1 ^ b
      let Qb := d.2.1 ^ b
      let p1 := Nat.unpair t.2
      let N_P := p1.1 + 1
      let p2 := Nat.unpair p1.2
      let N_dec := p2.1 + 1
      let p3 := Nat.unpair p2.2
      let p4 := Nat.unpair p3.2
      let decAll := decodeNatList p4.1
      checkVbGtStep d b Qb Xb N_P N_dec s θ c.1.2 decAll c.2 g) := by
  unfold Primrec₂
  dsimp only
  let Q := ((((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep) × List RatRep) × ℕ
  have rp : Primrec (fun r : Q => r.1) := Primrec.fst
  have ct : Primrec (fun r : Q => r.1.1.1) := Primrec.fst.comp (Primrec.fst.comp rp)
  have cδ : Primrec (fun r : Q => r.1.1.2) := Primrec.snd.comp (Primrec.fst.comp rp)
  have czL : Primrec (fun r : Q => r.1.2) := Primrec.snd.comp rp
  have hd : Primrec (fun r : Q => r.1.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp ct)
  have hb : Primrec (fun r : Q => r.1.1.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp ct))
  have hs : Primrec (fun r : Q => r.1.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp ct)))
  have hθ : Primrec (fun r : Q => r.1.1.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp ct)))
  have hXb_raw := primrec_nat_pow.comp (Primrec.fst.comp hd) hb
  have hXb : Primrec (fun r : Q => r.1.1.1.1.1.1 ^ r.1.1.1.1.2.1) := hXb_raw.of_eq (fun _ => rfl)
  have hQb_raw := primrec_nat_pow.comp (Primrec.fst.comp (Primrec.snd.comp hd)) hb
  have hQb : Primrec (fun r : Q => r.1.1.1.1.1.2.1 ^ r.1.1.1.1.2.1) :=
    hQb_raw.of_eq (fun _ => rfl)
  have hp1 : Primrec (fun r : Q => Nat.unpair r.1.1.1.2) :=
    Primrec.unpair.comp (Primrec.snd.comp ct)
  have hNP : Primrec (fun r : Q => (Nat.unpair r.1.1.1.2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp hp1)
  have hp2 : Primrec (fun r : Q => Nat.unpair (Nat.unpair r.1.1.1.2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp1)
  have hNdec : Primrec (fun r : Q => (Nat.unpair (Nat.unpair r.1.1.1.2).2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp hp2)
  have hp3 : Primrec (fun r : Q => Nat.unpair (Nat.unpair (Nat.unpair r.1.1.1.2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp2)
  have hp4 : Primrec (fun r : Q =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair r.1.1.1.2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp3)
  have hdecAll := primrec_decodeNatList.comp (Primrec.fst.comp hp4)
  have r1 := Primrec.pair hd (Primrec.pair hb
    (Primrec.pair hQb (Primrec.pair hXb (Primrec.pair hNP hNdec))))
  have r2 := Primrec.pair hs (Primrec.pair hθ cδ)
  have r3 := Primrec.pair hdecAll czL
  have hres := primrec_checkVbGtStep.comp
    (Primrec.pair (Primrec.pair r1 (Primrec.pair r2 r3)) Primrec.snd)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkVbGt_some2 :
    Primrec₂ (fun (p : ((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep)
        (zL : List RatRep) =>
      let t := p.1
      let d := t.1.1
      let b := t.1.2.1
      let s := t.1.2.2.1
      let θ := t.1.2.2.2
      let Xb := d.1 ^ b
      let Qb := d.2.1 ^ b
      let p1 := Nat.unpair t.2
      let N_P := p1.1 + 1
      let p2 := Nat.unpair p1.2
      let N_dec := p2.1 + 1
      let p3 := Nat.unpair p2.2
      let p4 := Nat.unpair p3.2
      let decAll := decodeNatList p4.1
      let M_P := (N_P + 1) ^ Xb
      let δ := p.2
      decide (0 < b) && ratRepLe (false, 0, 1) s && decide (0 < s.2.2) &&
      ratRepLt (false, 0, 1) θ && ratRepLt (false, 0, 1) δ &&
      ratRepLe (false, 4 * Xb, N_P) δ &&
      decide (decAll.length = M_P * Qb * b * d.2.2.1) &&
      decide (zL.length = M_P * Xb) &&
      allRange M_P (checkVbGtStep d b Qb Xb N_P N_dec s θ δ decAll zL)) := by
  unfold Primrec₂
  dsimp only
  let C := (((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep) × List RatRep
  have ct : Primrec (fun c : C => c.1.1) := Primrec.fst.comp Primrec.fst
  have cδ : Primrec (fun c : C => c.1.2) := Primrec.snd.comp Primrec.fst
  have czL : Primrec (fun c : C => c.2) := Primrec.snd
  have hd : Primrec (fun c : C => c.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp ct)
  have hb : Primrec (fun c : C => c.1.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp ct))
  have hs : Primrec (fun c : C => c.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp ct)))
  have hθ : Primrec (fun c : C => c.1.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp ct)))
  have hA : Primrec (fun c : C => c.1.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hd))
  have hXb_raw := primrec_nat_pow.comp (Primrec.fst.comp hd) hb
  have hXb : Primrec (fun c : C => c.1.1.1.1.1 ^ c.1.1.1.2.1) := hXb_raw.of_eq (fun _ => rfl)
  have hQb_raw := primrec_nat_pow.comp (Primrec.fst.comp (Primrec.snd.comp hd)) hb
  have hQb : Primrec (fun c : C => c.1.1.1.1.2.1 ^ c.1.1.1.2.1) :=
    hQb_raw.of_eq (fun _ => rfl)
  have hp1 : Primrec (fun c : C => Nat.unpair c.1.1.2) :=
    Primrec.unpair.comp (Primrec.snd.comp ct)
  have hNP : Primrec (fun c : C => (Nat.unpair c.1.1.2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp hp1)
  have hp2 : Primrec (fun c : C => Nat.unpair (Nat.unpair c.1.1.2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp1)
  have hp3 : Primrec (fun c : C => Nat.unpair (Nat.unpair (Nat.unpair c.1.1.2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp2)
  have hp4 : Primrec (fun c : C =>
      Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair c.1.1.2).2).2).2) :=
    Primrec.unpair.comp (Primrec.snd.comp hp3)
  have hdecAll := primrec_decodeNatList.comp (Primrec.fst.comp hp4)
  have hMP_raw := primrec_nat_pow.comp (Primrec.succ.comp hNP) hXb
  have hMP : Primrec (fun c : C =>
      ((Nat.unpair c.1.1.2).1 + 1 + 1) ^ (c.1.1.1.1.1 ^ c.1.1.1.2.1)) :=
    hMP_raw.of_eq (fun _ => rfl)
  have hzero : Primrec (fun _ : C => 0) := Primrec.const 0
  have hzRat : Primrec (fun _ : C => (false, 0, 1)) := Primrec.const (false, 0, 1)
  have hfalse : Primrec (fun _ : C => false) := Primrec.const false
  have hfour : Primrec (fun _ : C => 4) := Primrec.const 4
  have hb_pos := (PrimrecRel.decide Primrec.nat_lt).comp hzero hb
  have hs_nn := primrec_ratRepLe.comp hzRat hs
  have hs_den := (PrimrecRel.decide Primrec.nat_lt).comp
    hzero (Primrec.snd.comp (Primrec.snd.comp hs))
  have hθ_pos := primrec_ratRepLt.comp hzRat hθ
  have hδ_pos := primrec_ratRepLt.comp hzRat cδ
  have hδ_grid := primrec_ratRepLe.comp
    (Primrec.pair hfalse (Primrec.pair (Primrec.nat_mul.comp hfour hXb) hNP)) cδ
  have hdec_len := (PrimrecRel.decide Primrec.eq).comp
    (Primrec.list_length.comp hdecAll)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hMP hQb) hb) hA)
  have hz_len := (PrimrecRel.decide Primrec.eq).comp
    (Primrec.list_length.comp czL) (Primrec.nat_mul.comp hMP hXb)
  have hstep := primrec_allRange hMP primrec_checkVbGt_step
  have hres := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      hb_pos hs_nn) hs_den) hθ_pos) hδ_pos) hδ_grid) hdec_len) hz_len) hstep
  exact hres.of_eq (fun _ => by dsimp only)

private lemma primrec_checkVbGt_some1 :
    Primrec₂ (σ := Bool) (fun (t : (LossTableData × ℕ × RatRep × RatRep) × ℕ) (δ : RatRep) =>
      Option.casesOn (decodeRatList (decodeNatList
        (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair t.2).2).2).2).2)) false
        (fun zL =>
          let d := t.1.1
          let b := t.1.2.1
          let s := t.1.2.2.1
          let θ := t.1.2.2.2
          let Xb := d.1 ^ b
          let Qb := d.2.1 ^ b
          let p1 := Nat.unpair t.2
          let N_P := p1.1 + 1
          let p2 := Nat.unpair p1.2
          let N_dec := p2.1 + 1
          let p3 := Nat.unpair p2.2
          let p4 := Nat.unpair p3.2
          let decAll := decodeNatList p4.1
          let M_P := (N_P + 1) ^ Xb
          decide (0 < b) && ratRepLe (false, 0, 1) s && decide (0 < s.2.2) &&
          ratRepLt (false, 0, 1) θ && ratRepLt (false, 0, 1) δ &&
          ratRepLe (false, 4 * Xb, N_P) δ &&
          decide (decAll.length = M_P * Qb * b * d.2.2.1) &&
          decide (zL.length = M_P * Xb) &&
          allRange M_P (checkVbGtStep d b Qb Xb N_P N_dec s θ δ decAll zL))) := by
  unfold Primrec₂
  let Q := ((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep
  have hzOpt : Primrec (fun q : Q =>
      decodeRatList (decodeNatList
        (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair q.1.2).2).2).2).2)) :=
    primrec_decodeRatList.comp (primrec_decodeNatList.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
        (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
          (Primrec.snd.comp Primrec.fst))))))))))
  have hres := Primrec.option_casesOn hzOpt (Primrec.const false) primrec_checkVbGt_some2
  exact hres.of_eq (fun _ => by dsimp only)

lemma primrec_checkVbGt :
    Primrec (fun t : (LossTableData × ℕ × RatRep × RatRep) × ℕ =>
      checkVbGt t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2) := by
  unfold checkVbGt
  have hδOpt : Primrec (fun t : (LossTableData × ℕ × RatRep × RatRep) × ℕ =>
      decodeRatRep (Nat.unpair (Nat.unpair (Nat.unpair t.2).2).2).1) :=
    primrec_decodeRatRep.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))))
  have hres := Primrec.option_casesOn hδOpt (Primrec.const false) primrec_checkVbGt_some1
  exact hres.of_eq (fun _ => by dsimp only)

lemma exists_rat_probDist_l1_close {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp : IsProbDist p) {N : ℕ} (hN : 0 < N) :
    ∃ m : α → ℕ, (∑ x : α, m x = N) ∧
      ∑ x : α, |p x - (m x : ℝ) / (N : ℝ)| ≤ 2 * (Fintype.card α : ℝ) / (N : ℝ) := by
  classical
  let x0 : α := Classical.arbitrary α
  let m : α → ℕ := fun x =>
    if x = x0 then N - ∑ y : α, if y = x0 then 0 else Nat.floor ((N : ℝ) * p y)
    else Nat.floor ((N : ℝ) * p x)
  have hsum_floor_le : (∑ y : α, if y = x0 then 0 else Nat.floor ((N : ℝ) * p y)) ≤ N := by
    have hleR : ((∑ y : α, if y = x0 then 0 else Nat.floor ((N : ℝ) * p y) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc
        ∑ y : α, (if y = x0 then (0 : ℝ) else ((Nat.floor ((N : ℝ) * p y) : ℕ) : ℝ))
            ≤ ∑ y : α, (N : ℝ) * p y := by
              refine Finset.sum_le_sum (fun y _ => ?_)
              by_cases hy : y = x0
              · simp only [hy, ↓reduceIte]
                exact mul_nonneg (Nat.cast_nonneg N) (hp.1 x0)
              · simp only [hy, ↓reduceIte]
                exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hp.1 y))
        _ = (N : ℝ) * ∑ y : α, p y := (Finset.mul_sum _ _ _).symm
        _ = (N : ℝ) := by rw [hp.2, mul_one]
    exact_mod_cast hleR
  have hsum_m : ∑ x : α, m x = N := by
    rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ x0)]
    have hx0_eq : m x0 = N - ∑ y : α, if y = x0 then 0 else Nat.floor ((N : ℝ) * p y) := by
      simp [m]
    have hrest : ∑ x ∈ Finset.univ.erase x0, m x =
        ∑ y : α, if y = x0 then 0 else Nat.floor ((N : ℝ) * p y) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun y => if y = x0 then 0 else Nat.floor ((N : ℝ) * p y)) (Finset.mem_univ x0)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hne := (Finset.mem_erase.mp hx).1
      simp [m, hne]
    rw [hx0_eq, hrest]
    exact Nat.sub_add_cancel hsum_floor_le
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrest_err : ∀ x : α, x ≠ x0 → |p x - (m x : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
    intro x hx
    have hmx : (m x : ℝ) = ((Nat.floor ((N : ℝ) * p x) : ℕ) : ℝ) := by simp [m, hx]
    rw [hmx]
    have h1 : (Nat.floor ((N : ℝ) * p x) : ℝ) ≤ (N : ℝ) * p x :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hp.1 x))
    have h2 : (N : ℝ) * p x - 1 < (Nat.floor ((N : ℝ) * p x) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((N : ℝ) * p x)]
    have hnn : 0 ≤ p x - (Nat.floor ((N : ℝ) * p x) : ℝ) / (N : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ hN_posR, mul_comm (p x) (N : ℝ)]
      exact h1
    have hle : p x - (Nat.floor ((N : ℝ) * p x) : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
      have hsub : p x * (N : ℝ) - (Nat.floor ((N : ℝ) * p x) : ℝ) ≤ 1 := by linarith
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN_posR]
      linarith
    rw [abs_of_nonneg hnn]
    exact hle
  have hx0_err : |p x0 - (m x0 : ℝ) / (N : ℝ)| ≤ (Fintype.card α : ℝ) / (N : ℝ) := by
    have hsum_diff : p x0 - (m x0 : ℝ) / (N : ℝ) =
        - ∑ x ∈ Finset.univ.erase x0, (p x - (m x : ℝ) / (N : ℝ)) := by
      have hp1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ x0)
      have hm1 : (m x0 : ℝ) / (N : ℝ) +
          ∑ x ∈ Finset.univ.erase x0, (m x : ℝ) / (N : ℝ) = 1 := by
        rw [← finset_sum_div, ← Nat.cast_sum, ← add_div, ← Nat.cast_add,
          Finset.add_sum_erase Finset.univ m (Finset.mem_univ x0), hsum_m,
          div_self hN_posR.ne']
      rw [Finset.sum_sub_distrib]
      linarith [hp.2]
    rw [hsum_diff, abs_neg]
    calc
      |∑ x ∈ Finset.univ.erase x0, (p x - (m x : ℝ) / (N : ℝ))|
          ≤ ∑ x ∈ Finset.univ.erase x0, |p x - (m x : ℝ) / (N : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.univ.erase x0, (1 / (N : ℝ)) :=
            Finset.sum_le_sum (fun x hx => hrest_err x (Finset.mem_erase.mp hx).1)
      _ = ((Finset.univ.erase x0).card : ℝ) * (1 / (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card α : ℝ) / (N : ℝ) := by
            have hc : ((Finset.univ.erase x0).card : ℝ) ≤ (Fintype.card α : ℝ) := by
              exact_mod_cast (Finset.card_le_univ (Finset.univ.erase x0))
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right hc hN_posR.le
  refine ⟨m, hsum_m, ?_⟩
  rw [← Finset.add_sum_erase Finset.univ (fun x => |p x - (m x : ℝ) / (N : ℝ)|)
    (Finset.mem_univ x0)]
  have hrest_sum : ∑ x ∈ Finset.univ.erase x0, |p x - (m x : ℝ) / (N : ℝ)| ≤
      (Fintype.card α : ℝ) / (N : ℝ) := by
    calc
      ∑ x ∈ Finset.univ.erase x0, |p x - (m x : ℝ) / (N : ℝ)|
          ≤ ∑ _x ∈ Finset.univ.erase x0, (1 / (N : ℝ)) :=
            Finset.sum_le_sum (fun x hx => hrest_err x (Finset.mem_erase.mp hx).1)
      _ ≤ (Fintype.card α : ℝ) / (N : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
            have hc : ((Finset.univ.erase x0).card : ℝ) ≤ (Fintype.card α : ℝ) := by
              exact_mod_cast (Finset.card_le_univ (Finset.univ.erase x0))
            exact div_le_div_of_nonneg_right hc hN_posR.le
  have htot : (Fintype.card α : ℝ) / (N : ℝ) + (Fintype.card α : ℝ) / (N : ℝ) =
      2 * (Fintype.card α : ℝ) / (N : ℝ) := by ring
  linarith

private lemma list_foldr_append_last {α : Type*} (L : List (List α)) (x : List α) :
    (L ++ [x]).foldr (· ++ ·) [] = L.foldr (· ++ ·) [] ++ x := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, List.append_assoc]

private lemma list_drop_length_append {α : Type*} (L1 L2 : List α) :
    (L1 ++ L2).drop L1.length = L2 := by
  induction L1 with
  | nil => simp
  | cons a L1 ih => simp [ih]

private lemma list_drop_take_append_le {α : Type*} (L1 L2 : List α) {m k : ℕ}
    (hm : m + k ≤ L1.length) :
    ((L1 ++ L2).drop m).take k = (L1.drop m).take k := by
  induction L1 generalizing m k with
  | nil =>
    simp only [List.length_nil] at hm
    have hk : k = 0 := by omega
    subst hk
    simp
  | cons a L1 ih =>
    cases m with
    | zero =>
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.cons_append, List.drop_zero, List.take_succ_cons]
        congr 1
        simp only [List.length_cons, zero_add] at hm
        have := ih (m := 0) (k := k') (by omega)
        simpa using this
    | succ m' =>
      simp only [List.cons_append, List.drop_succ_cons]
      simp only [List.length_cons] at hm
      exact ih (by omega)

private lemma list_flatten_range_props {α : Type*} (G K : ℕ) (F : ℕ → List α)
    (hF : ∀ g < G, (F g).length = K) :
    let flat := ((List.range G).map F).foldr (· ++ ·) []
    flat.length = G * K ∧
    (∀ g < G, (flat.drop (g * K)).take K = F g) ∧
    (∀ g < G, ∀ j < K, ∀ d : α, flat.getD (g * K + j) d = (F g).getD j d) := by
  induction G with
  | zero =>
    refine ⟨by simp, fun g hg => False.elim (by omega), fun g hg => False.elim (by omega)⟩
  | succ m ih =>
    have ihm := ih (fun g hg => hF g (Nat.lt_succ_of_lt hg))
    set flat_m := ((List.range m).map F).foldr (· ++ ·) []
    have hflat : ((List.range (m + 1)).map F).foldr (· ++ ·) [] = flat_m ++ F m := by
      rw [List.range_succ, List.map_append, List.map_singleton, list_foldr_append_last]
    have hFm : (F m).length = K := hF m (Nat.lt_succ_self m)
    have hlen_m : flat_m.length = m * K := ihm.1
    refine ⟨?_, ?_, ?_⟩
    · rw [hflat, List.length_append, hlen_m, hFm, Nat.succ_mul]
    · intro g hg
      rw [hflat]
      by_cases hgm : g < m
      · have hm_le : g * K + K ≤ flat_m.length := by
          rw [hlen_m, ← Nat.succ_mul]
          exact Nat.mul_le_mul_right K hgm
        rw [list_drop_take_append_le flat_m (F m) hm_le]
        exact ihm.2.1 g hgm
      · have hge : g = m := by omega
        rw [hge, ← hlen_m, list_drop_length_append, ← hFm, List.take_length]
    · intro g hg j hj d
      rw [hflat]
      by_cases hgm : g < m
      · have hidx_lt : g * K + j < flat_m.length := by
          rw [hlen_m]
          have h1 : g * K + j < g * K + K := Nat.add_lt_add_left hj (g * K)
          have h2 : g * K + K ≤ m * K := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right K hgm
          omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt]
        exact ihm.2.2 g hgm j hj d
      · have hge : g = m := by omega
        rw [hge]
        have hlen_le : flat_m.length ≤ m * K + j := by rw [hlen_m]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen_le, hlen_m,
          Nat.add_sub_cancel_left]

lemma ratRepAdd_canonical (a b : RatRep) :
    ratRepCanonical (ratRepAdd a b) = true := by
  unfold ratRepAdd
  dsimp only
  split_ifs <;> exact ratRepCanonical_normRatRep _ _ _

lemma ratSumRange_canonical (n : ℕ) (f : ℕ → RatRep) :
    ratRepCanonical (ratSumRange n f) = true := by
  cases n with
  | zero => simp [ratSumRange, ratRepCanonical]
  | succ m =>
    unfold ratSumRange
    cases hL : ((List.range (m + 1)).map f) with
    | nil =>
      have hlen : ((List.range (m + 1)).map f).length = m + 1 := by simp
      rw [hL] at hlen
      simp at hlen
    | cons a l =>
      rw [List.foldr_cons]
      exact ratRepAdd_canonical _ _

lemma ratSumRange_nonneg_canon (n : ℕ) (f : ℕ → RatRep)
    (hf : ∀ i < n, 0 ≤ ratRepToRat (f i)) :
    (ratSumRange n f).1 = false ∧ 0 < (ratSumRange n f).2.2 := by
  have hcan := ratSumRange_canonical n f
  have hnn : 0 ≤ ratRepToRat (ratSumRange n f) := by
    rw [ratRepToRat_ratSumRange]
    exact Finset.sum_nonneg (fun i _ => hf i.1 i.2)
  exact ratRepCanonical_nonneg_fields hcan hnn

lemma ratRepToRat_of_nonneg {r : RatRep} (hle : ratRepLe (false, 0, 1) r = true)
    (hden : 0 < r.2.2) :
    (ratRepToRat r : ℝ) = (r.2.1 : ℝ) / (r.2.2 : ℝ) := by
  rw [ratRepLe_iff] at hle
  have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
  rw [h0] at hle
  unfold ratRepToRat
  simp only [hden.ne', ↓reduceIte]
  cases hr1 : r.1
  · simp
  · unfold ratRepToRat at hle
    simp only [hden.ne', hr1, ↓reduceIte] at hle
    have hr_nn : (0 : ℚ) ≤ (r.2.1 : ℚ) / (r.2.2 : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hr_eq0 : (r.2.1 : ℚ) / (r.2.2 : ℚ) = 0 := by linarith
    have hnum0 : r.2.1 = 0 := by
      have hdenQ : (0 : ℚ) < (r.2.2 : ℚ) := Nat.cast_pos.mpr hden
      have h1 : (r.2.1 : ℚ) = 0 :=
        (div_eq_zero_iff.mp hr_eq0).elim id (fun h => False.elim (by linarith))
      exact_mod_cast h1
    simp [hnum0]

lemma exists_ratRep_between {a b : ℝ} (hab : a < b) :
    ∃ r : RatRep, ratRepCanonical r = true ∧
      a < (ratRepToRat r : ℝ) ∧ (ratRepToRat r : ℝ) < b := by
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  refine ⟨ratToRatRep q, ratToRatRep_canonical q, ?_, ?_⟩
  · simpa [ratRepToRat_ratToRatRep] using hqa
  · simpa [ratRepToRat_ratToRatRep] using hqb

lemma decodeRatList_map_encodeRat_of_canonical (L : List RatRep)
    (hL : ∀ r ∈ L, ratRepCanonical r = true) :
    decodeRatList ((L.map ratRepToRat).map encodeRat) = some L := by
  rw [decodeRatList_map_encodeRat, List.map_map]
  congr 1
  exact list_map_eq_self (fun r hr => ratToRatRep_ratRepToRat_of_canonical r (hL r hr))

private lemma checkGridNotUpper_sound (T : LossTable) {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d)
    (b : ℕ+) {N_l g N_mu : ℕ} (hNl : 0 < N_l) (hNmu : 0 < N_mu)
    (muFlat qFlat : List ℕ)
    (hchk : checkGridNotUpper d b.1 N_l g N_mu muFlat qFlat = true) :
    ¬ IsUpperVector T b
      (fun u => (digitAt (b.1 * N_l + 1) g (tupleToNat T.X b.1 u) : ℝ) / (N_l : ℝ)) := by
  obtain ⟨rs, hdec, hrs_len, hcost⟩ := decodeLossTableData_encodeLossTable T
  rw [hd] at hdec
  simp only [Option.some.injEq] at hdec
  subst hdec
  unfold checkGridNotUpper checkGridNotUpperRhs checkGridNotUpperLhs at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, allRange_iff, ratRepLt_iff] at hchk
  rcases hchk with ⟨⟨hsum, hq_ok⟩, hlt⟩
  let eX := wordEquivFin T.X b.1 T.hX
  have hNmuR : (0 : ℝ) < (N_mu : ℝ) := Nat.cast_pos.mpr hNmu
  have hNlR : (0 : ℝ) < (N_l : ℝ) := Nat.cast_pos.mpr hNl
  let μ : Word T.X b.1 → ℝ := fun u => (muFlat.getD (eX u).1 0 : ℝ) / (N_mu : ℝ)
  have hμ_prob : IsProbDist μ := by
    refine ⟨fun u => div_nonneg (Nat.cast_nonneg _) hNmuR.le, ?_⟩
    dsimp [μ]
    rw [← finset_sum_div, Fintype.sum_equiv eX _ (fun idx : Fin (T.X ^ b.1) =>
      (muFlat.getD idx.1 0 : ℝ)) (fun _ => rfl)]
    have hnat : (∑ idx : Fin (T.X ^ b.1), muFlat.getD idx.1 0) = N_mu := by
      rw [← sumRange_eq_sum_fin (T.X ^ b.1) (fun u => muFlat.getD u 0)]
      exact hsum
    have hR : (∑ idx : Fin (T.X ^ b.1), (muFlat.getD idx.1 0 : ℝ)) = (N_mu : ℝ) := by
      exact_mod_cast hnat
    rw [hR, div_self hNmuR.ne']
  let qVec : Fin b.1 → Fin T.Q := fun i => ⟨qFlat.getD i.1 0, hq_ok i.1 i.2⟩
  let l_g : Word T.X b.1 → ℝ := fun u =>
    (digitAt (b.1 * N_l + 1) g (tupleToNat T.X b.1 u) : ℝ) / (N_l : ℝ)
  have hltR :
      (ratRepToRat (ratSumRange (T.X ^ b.1) (fun u =>
        ratRepMul (false, muFlat.getD u 0, N_mu)
          (false, digitAt (b.1 * N_l + 1) g u, N_l))) : ℝ) <
      (ratRepToRat (ratSumRange b.1 (fun i =>
        ratMinRange T.A (fun a =>
          ratSumRange (T.X ^ b.1) (fun u =>
            ratRepMul (false, muFlat.getD u 0, N_mu)
              (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i) (qFlat.getD i 0) a)))
          (false, b.1, 1))) : ℝ) := by
    exact_mod_cast hlt
  have hrhs_eq :
      (ratRepToRat (ratSumRange (T.X ^ b.1) (fun u =>
        ratRepMul (false, muFlat.getD u 0, N_mu)
          (false, digitAt (b.1 * N_l + 1) g u, N_l))) : ℝ) =
        ∑ u : Word T.X b.1, μ u * l_g u := by
    rw [ratRepToRat_ratSumRange]
    push_cast
    rw [Fintype.sum_equiv eX _ (fun idx : Fin (T.X ^ b.1) =>
      (ratRepToRat (ratRepMul (false, muFlat.getD idx.1 0, N_mu)
        (false, digitAt (b.1 * N_l + 1) g idx.1, N_l)) : ℝ)) (fun u => by
      rw [ratRepToRat_mul]
      push_cast
      have h1 : (ratRepToRat (false, muFlat.getD (eX u).1 0, N_mu) : ℝ) = μ u := by
        simp [ratRepToRat, hNmu.ne', μ]
      have h2 : (ratRepToRat (false, digitAt (b.1 * N_l + 1) g (eX u).1, N_l) : ℝ) = l_g u := by
        simp [ratRepToRat, hNl.ne', l_g, eX, wordEquivFin]
      rw [h1, h2])]
  have hlhs_eq :
      (ratRepToRat (ratSumRange b.1 (fun i =>
        ratMinRange T.A (fun a =>
          ratSumRange (T.X ^ b.1) (fun u =>
            ratRepMul (false, muFlat.getD u 0, N_mu)
              (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i) (qFlat.getD i 0) a)))
          (false, b.1, 1))) : ℝ) =
        ∑ i : Fin b.1, h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
          (qVec i) := by
    rw [ratRepToRat_ratSumRange]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hrow : ∀ a : Fin T.A,
        (ratRepToRat (ratSumRange (T.X ^ b.1) (fun u =>
          ratRepMul (false, muFlat.getD u 0, N_mu)
            (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i.1) (qFlat.getD i.1 0) a.1))) : ℝ) =
          ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
            (T.c x (qVec i) a : ℝ) := by
      intro a
      rw [ratRepToRat_ratSumRange]
      push_cast
      have hterm_u : ∀ u : Word T.X b.1,
          (ratRepToRat (ratRepMul (false, muFlat.getD (eX u).1 0, N_mu)
            (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X (eX u).1 i.1)
              (qFlat.getD i.1 0) a.1)) : ℝ) =
            μ u * (T.c (u i) (qVec i) a : ℝ) := by
        intro u
        rw [ratRepToRat_mul]
        push_cast
        have h1 : (ratRepToRat (false, muFlat.getD (eX u).1 0, N_mu) : ℝ) = μ u := by
          simp [ratRepToRat, hNmu.ne', μ]
        have hu_dig : digitAt T.X (eX u).1 i.1 = (u i).1 := by
          exact digitAt_tupleToNat T.hX b.1 u i
        have h2 : (ratRepToRat (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X (eX u).1 i.1)
            (qFlat.getD i.1 0) a.1) : ℝ) = (T.c (u i) (qVec i) a : ℝ) := by
          have hfin : (⟨digitAt T.X (eX u).1 i.1, digitAt_lt T.hX (eX u).1 i.1⟩ : Fin T.X) =
              u i := Fin.ext hu_dig
          have hqfin : (⟨qFlat.getD i.1 0, hq_ok i.1 i.2⟩ : Fin T.Q) = qVec i := rfl
          have hc := hcost ⟨digitAt T.X (eX u).1 i.1, digitAt_lt T.hX (eX u).1 i.1⟩
            (qVec i) a
          dsimp [qVec] at hc ⊢
          rw [hfin] at hc
          exact_mod_cast hc
        rw [h1, h2]
      rw [← Fintype.sum_equiv eX (fun u : Word T.X b.1 => μ u * (T.c (u i) (qVec i) a : ℝ))
        _ (fun u => (hterm_u u).symm)]
      calc
        ∑ u : Word T.X b.1, μ u * (T.c (u i) (qVec i) a : ℝ)
            = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                (if u i = x then μ u * (T.c x (qVec i) a : ℝ) else 0) := by
              refine Finset.sum_congr rfl (fun u _ => by simp)
        _ = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
              (if u i = x then μ u * (T.c x (qVec i) a : ℝ) else 0) := Finset.sum_comm
        _ = ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
              (T.c x (qVec i) a : ℝ) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            by_cases hux : u i = x <;> simp [hux]
    let f_a : ℕ → RatRep := fun a =>
      ratSumRange (T.X ^ b.1) (fun u =>
        ratRepMul (false, muFlat.getD u 0, N_mu)
          (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i.1) (qFlat.getD i.1 0) a))
    have hinit : ∀ a : Fin T.A,
        ratRepToRat (f_a a.1) ≤ ratRepToRat (false, b.1, 1) := by
      intro a
      have hleR : (ratRepToRat (f_a a.1) : ℝ) ≤ (ratRepToRat (false, b.1, 1) : ℝ) := by
        dsimp [f_a]
        rw [hrow a]
        have hmarg := marginal_isProbDist hμ_prob i
        have hle1 : ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
            (T.c x (qVec i) a : ℝ) ≤ 1 := by
          calc
            ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                (T.c x (qVec i) a : ℝ)
                ≤ ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) * 1 :=
                  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
                    (by exact_mod_cast (T.h_bounds x (qVec i) a).2) (hmarg.1 x))
            _ = 1 := by simpa using hmarg.2
        have hb1 : (1 : ℝ) ≤ (ratRepToRat (false, b.1, 1) : ℝ) := by
          have hbpos : (1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast b.2
          simpa [ratRepToRat] using hbpos
        linarith
      exact Rat.cast_le.mp hleR
    have hmin := ratRepToRat_ratMinRange_pos T.hA f_a (false, b.1, 1) hinit
    change ((ratRepToRat (ratMinRange T.A f_a (false, b.1, 1)) : ℚ) : ℝ) = _
    rw [hmin]
    unfold h_q
    have hinf_eq :
        (Finset.univ.inf' (fin_univ_nonempty T.hA) (fun a : Fin T.A =>
          (ratRepToRat (f_a a.1) : ℝ))) =
          ((Finset.univ.inf' (fin_univ_nonempty T.hA) (fun a : Fin T.A =>
            ratRepToRat (f_a a.1)) : ℚ) : ℝ) := by
      rw [rat_cast_finset_inf' (fin_univ_nonempty T.hA)]
    rw [← hinf_eq]
    exact finset_inf'_congr _ _ rfl (fun a _ => hrow a)
  rw [hrhs_eq, hlhs_eq] at hltR
  intro hl_up
  have hup := hl_up.2.2 μ hμ_prob
  have hsum_le : ∑ i : Fin b.1,
      h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qVec i) ≤
      ∑ i : Fin b.1, UMT2.g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) :=
    Finset.sum_le_sum (fun i _ => Finset.le_sup' (fun q => h_q T _ q) (Finset.mem_univ (qVec i)))
  linarith

private lemma checkGridNotUpper_complete (T : LossTable) {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d)
    (b : ℕ+) {N_l g : ℕ} (hNl : 0 < N_l)
    (hnot : ¬ IsUpperVector T b
      (fun u => (digitAt (b.1 * N_l + 1) g (tupleToNat T.X b.1 u) : ℝ) / (N_l : ℝ))) :
    ∃ N_mu : ℕ, ∃ muFlat qFlat : List ℕ,
      0 < N_mu ∧ muFlat.length = T.X ^ b.1 ∧ qFlat.length = b.1 ∧
      sumRange (T.X ^ b.1) (fun u => muFlat.getD u 0) = N_mu ∧
      checkGridNotUpper d b.1 N_l g N_mu muFlat qFlat = true := by
  obtain ⟨rs, hdec, hrs_len, hcost⟩ := decodeLossTableData_encodeLossTable T
  rw [hd] at hdec
  simp only [Option.some.injEq] at hdec
  subst hdec
  let eX := wordEquivFin T.X b.1 T.hX
  let l_g : Word T.X b.1 → ℝ := fun u =>
    (digitAt (b.1 * N_l + 1) g (tupleToNat T.X b.1 u) : ℝ) / (N_l : ℝ)
  have hNlR : (0 : ℝ) < (N_l : ℝ) := Nat.cast_pos.mpr hNl
  have hl_bounds : ∀ u : Word T.X b.1, 0 ≤ l_g u ∧ l_g u ≤ (b.1 : ℝ) := by
    intro u
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNlR.le, ?_⟩
    rw [div_le_iff₀ hNlR]
    have hdig : digitAt (b.1 * N_l + 1) g (tupleToNat T.X b.1 u) ≤ b.1 * N_l := by
      exact Nat.le_of_lt_succ (digitAt_lt (Nat.succ_pos _) g _)
    exact_mod_cast hdig
  have hfail : ∃ μ : Word T.X b.1 → ℝ, IsProbDist μ ∧
      ∑ u : Word T.X b.1, μ u * l_g u <
        ∑ i : Fin b.1, UMT2.g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) := by
    by_contra hok
    push Not at hok
    exact hnot ⟨fun u => (hl_bounds u).1, fun u => (hl_bounds u).2, hok⟩
  obtain ⟨μ, hμ, hstrict⟩ := hfail
  have hq_ex : ∀ i : Fin b.1, ∃ qi : Fin T.Q,
      UMT2.g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) =
        h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) qi := by
    intro i
    obtain ⟨qi, _, hqi⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
      (fun q => h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) q)
    exact ⟨qi, hqi⟩
  let qVec : Fin b.1 → Fin T.Q := fun i => Classical.choose (hq_ex i)
  have hq_spec : ∀ i : Fin b.1,
      UMT2.g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) =
        h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qVec i) :=
    fun i => Classical.choose_spec (hq_ex i)
  let gap : ℝ :=
    (∑ i : Fin b.1, h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qVec i)) -
      ∑ u : Word T.X b.1, μ u * l_g u
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    have hsum_eq : ∑ i : Fin b.1,
        h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qVec i) =
        ∑ i : Fin b.1, UMT2.g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) :=
      Finset.sum_congr rfl (fun i _ => (hq_spec i).symm)
    linarith
  have : Nonempty (Word T.X b.1) := word_nonempty T b
  have hcard : (Fintype.card (Word T.X b.1) : ℝ) = ((T.X ^ b.1 : ℕ) : ℝ) := by
    simp
  obtain ⟨N_mu, hN_mu_gt⟩ := exists_nat_gt (4 * (b.1 : ℝ) * ((T.X ^ b.1 : ℕ) : ℝ) / gap)
  have hN_mu_posR : (0 : ℝ) < (N_mu : ℝ) := by
    have hpos : 0 < 4 * (b.1 : ℝ) * ((T.X ^ b.1 : ℕ) : ℝ) / gap := by
      have hXb_pos : (0 : ℝ) < ((T.X ^ b.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos T.hX b.1)
      have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
      positivity
    linarith
  have hN_mu : 0 < N_mu := by exact_mod_cast hN_mu_posR
  obtain ⟨m, hm_sum, hm_err⟩ := exists_rat_probDist_l1_close μ hμ hN_mu
  have hε_bound : 2 * (b.1 : ℝ) * ∑ u : Word T.X b.1, |μ u - (m u : ℝ) / (N_mu : ℝ)| < gap := by
    have hm_err' : ∑ u : Word T.X b.1, |μ u - (m u : ℝ) / (N_mu : ℝ)| ≤
        2 * ((T.X ^ b.1 : ℕ) : ℝ) / (N_mu : ℝ) := by
      rwa [← hcard]
    have hmul : 2 * (b.1 : ℝ) * ∑ u : Word T.X b.1, |μ u - (m u : ℝ) / (N_mu : ℝ)| ≤
        4 * (b.1 : ℝ) * ((T.X ^ b.1 : ℕ) : ℝ) / (N_mu : ℝ) := by
      calc
        2 * (b.1 : ℝ) * ∑ u : Word T.X b.1, |μ u - (m u : ℝ) / (N_mu : ℝ)|
            ≤ 2 * (b.1 : ℝ) * (2 * ((T.X ^ b.1 : ℕ) : ℝ) / (N_mu : ℝ)) :=
              mul_le_mul_of_nonneg_left hm_err' (by positivity)
        _ = 4 * (b.1 : ℝ) * ((T.X ^ b.1 : ℕ) : ℝ) / (N_mu : ℝ) := by ring
    have hlt_gap : 4 * (b.1 : ℝ) * ((T.X ^ b.1 : ℕ) : ℝ) / (N_mu : ℝ) < gap := by
      rw [div_lt_iff₀ hN_mu_posR]
      have h1 := (div_lt_iff₀ hgap_pos).mp hN_mu_gt
      linarith
    linarith
  let muFlat : List ℕ := (List.range (T.X ^ b.1)).map (fun idx => m (natToTuple T.hX b.1 idx))
  let qFlat : List ℕ := (List.range b.1).map (fun i =>
    if h : i < b.1 then (qVec ⟨i, h⟩).1 else 0)
  have hmu_len : muFlat.length = T.X ^ b.1 := by simp [muFlat]
  have hq_len : qFlat.length = b.1 := by simp [qFlat]
  have hmu_get : ∀ idx < T.X ^ b.1, muFlat.getD idx 0 = m (natToTuple T.hX b.1 idx) := by
    intro idx hidx
    dsimp [muFlat]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
    rfl
  have hq_get : ∀ i : Fin b.1, qFlat.getD i.1 0 = (qVec i).1 := by
    intro i
    dsimp [qFlat]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2]
    simp [i.2]
  have hsum_mu : sumRange (T.X ^ b.1) (fun u => muFlat.getD u 0) = N_mu := by
    rw [sumRange_eq_sum_fin]
    have heq : ∑ idx : Fin (T.X ^ b.1), muFlat.getD idx.1 0 =
        ∑ idx : Fin (T.X ^ b.1), m (natToTuple T.hX b.1 idx.1) :=
      Finset.sum_congr rfl (fun idx _ => hmu_get idx.1 idx.2)
    rw [heq, ← Fintype.sum_equiv eX (fun u => m u)
      (fun idx : Fin (T.X ^ b.1) => m (natToTuple T.hX b.1 idx.1))
      (fun u => by simp [eX, wordEquivFin, natToTuple_tupleToNat])]
    exact hm_sum
  refine ⟨N_mu, muFlat, qFlat, hN_mu, hmu_len, hq_len, hsum_mu, ?_⟩
  unfold checkGridNotUpper checkGridNotUpperRhs checkGridNotUpperLhs
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, allRange_iff, ratRepLt_iff]
  refine ⟨⟨hsum_mu, fun i hi => by rw [hq_get ⟨i, hi⟩]; exact (qVec ⟨i, hi⟩).2⟩, ?_⟩
  let μ' : Word T.X b.1 → ℝ := fun u => (m u : ℝ) / (N_mu : ℝ)
  have hμ'_prob : IsProbDist μ' := by
    refine ⟨fun u => div_nonneg (Nat.cast_nonneg _) hN_mu_posR.le, ?_⟩
    dsimp [μ']
    rw [← finset_sum_div, ← Nat.cast_sum, hm_sum, div_self hN_mu_posR.ne']
  have hrhs_diff : ∑ u : Word T.X b.1, μ' u * l_g u - ∑ u : Word T.X b.1, μ u * l_g u ≤
      (b.1 : ℝ) * ∑ u : Word T.X b.1, |μ u - μ' u| := by
    calc
      ∑ u : Word T.X b.1, μ' u * l_g u - ∑ u : Word T.X b.1, μ u * l_g u
          = ∑ u : Word T.X b.1, (μ' u - μ u) * l_g u := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun u _ => by ring)
      _ ≤ ∑ u : Word T.X b.1, |(μ' u - μ u) * l_g u| :=
            Finset.sum_le_sum (fun u _ => le_abs_self _)
      _ ≤ ∑ u : Word T.X b.1, |μ u - μ' u| * (b.1 : ℝ) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            rw [abs_mul, abs_sub_comm, abs_of_nonneg (hl_bounds u).1]
            exact mul_le_mul_of_nonneg_left (hl_bounds u).2 (abs_nonneg _)
      _ = (b.1 : ℝ) * ∑ u : Word T.X b.1, |μ u - μ' u| := by rw [← Finset.sum_mul, mul_comm]
  have hlhs_diff :
      (∑ i : Fin b.1, h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qVec i)) -
      (∑ i : Fin b.1, h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ' u else 0) (qVec i)) ≤
        (b.1 : ℝ) * ∑ u : Word T.X b.1, |μ u - μ' u| := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ i : Fin b.1,
          (h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qVec i) -
            h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ' u else 0) (qVec i))
          ≤ ∑ _i : Fin b.1, ∑ u : Word T.X b.1, |μ u - μ' u| := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            unfold h_q
            rw [sub_le_comm]
            refine Finset.le_inf' (fin_univ_nonempty T.hA) _ (fun a _ => ?_)
            have hinf_le := Finset.inf'_le (fun a' : Fin T.A =>
              ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                (T.c x (qVec i) a' : ℝ)) (Finset.mem_univ a)
            have hswap_mu : ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                (T.c x (qVec i) a : ℝ) =
                ∑ u : Word T.X b.1, μ u * (T.c (u i) (qVec i) a : ℝ) := by
              calc
                ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                    (T.c x (qVec i) a : ℝ)
                    = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
                        (if u i = x then μ u * (T.c x (qVec i) a : ℝ) else 0) := by
                      refine Finset.sum_congr rfl (fun x _ => ?_)
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl (fun u _ => by by_cases h : u i = x <;> simp [h])
                _ = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                      (if u i = x then μ u * (T.c x (qVec i) a : ℝ) else 0) := Finset.sum_comm
                _ = ∑ u : Word T.X b.1, μ u * (T.c (u i) (qVec i) a : ℝ) :=
                      Finset.sum_congr rfl (fun u _ => by simp)
            have hswap_mu' : ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ' u else 0) *
                (T.c x (qVec i) a : ℝ) =
                ∑ u : Word T.X b.1, μ' u * (T.c (u i) (qVec i) a : ℝ) := by
              calc
                ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ' u else 0) *
                    (T.c x (qVec i) a : ℝ)
                    = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
                        (if u i = x then μ' u * (T.c x (qVec i) a : ℝ) else 0) := by
                      refine Finset.sum_congr rfl (fun x _ => ?_)
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl (fun u _ => by by_cases h : u i = x <;> simp [h])
                _ = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                      (if u i = x then μ' u * (T.c x (qVec i) a : ℝ) else 0) := Finset.sum_comm
                _ = ∑ u : Word T.X b.1, μ' u * (T.c (u i) (qVec i) a : ℝ) :=
                      Finset.sum_congr rfl (fun u _ => by simp)
            have hdiff_a : ∑ u : Word T.X b.1, μ u * (T.c (u i) (qVec i) a : ℝ) -
                ∑ u : Word T.X b.1, μ' u * (T.c (u i) (qVec i) a : ℝ) ≤
                ∑ u : Word T.X b.1, |μ u - μ' u| := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_le_sum (fun u _ => ?_)
              have heq : μ u * (T.c (u i) (qVec i) a : ℝ) -
                  μ' u * (T.c (u i) (qVec i) a : ℝ) =
                  (μ u - μ' u) * (T.c (u i) (qVec i) a : ℝ) := by ring
              rw [heq]
              calc
                (μ u - μ' u) * (T.c (u i) (qVec i) a : ℝ)
                    ≤ |μ u - μ' u| * (T.c (u i) (qVec i) a : ℝ) :=
                      mul_le_mul_of_nonneg_right (le_abs_self _)
                        (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1)
                _ ≤ |μ u - μ' u| * 1 :=
                      mul_le_mul_of_nonneg_left (by exact_mod_cast (T.h_bounds _ _ _).2)
                        (abs_nonneg _)
                _ = |μ u - μ' u| := mul_one _
            linarith
      _ = (b.1 : ℝ) * ∑ u : Word T.X b.1, |μ u - μ' u| := by simp
  have hstrict' : ∑ u : Word T.X b.1, μ' u * l_g u <
      ∑ i : Fin b.1, h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ' u else 0) (qVec i) := by
    dsimp [gap] at hε_bound
    linarith
  have hrhs_eq' :
      (ratRepToRat (ratSumRange (T.X ^ b.1) (fun u =>
        ratRepMul (false, muFlat.getD u 0, N_mu)
          (false, digitAt (b.1 * N_l + 1) g u, N_l))) : ℝ) =
        ∑ u : Word T.X b.1, μ' u * l_g u := by
    rw [ratRepToRat_ratSumRange]
    push_cast
    rw [Fintype.sum_equiv eX _ (fun idx : Fin (T.X ^ b.1) =>
      (ratRepToRat (ratRepMul (false, muFlat.getD idx.1 0, N_mu)
        (false, digitAt (b.1 * N_l + 1) g idx.1, N_l)) : ℝ)) (fun u => by
      rw [ratRepToRat_mul]
      push_cast
      have h1 : (ratRepToRat (false, muFlat.getD (eX u).1 0, N_mu) : ℝ) = μ' u := by
        have hm' := hmu_get (eX u).1 (eX u).2
        have hnat_eq : natToTuple T.hX b.1 (eX u).1 = u := natToTuple_tupleToNat T.hX b.1 u
        rw [hnat_eq] at hm'
        rw [hm']
        simp only [ratRepToRat, hN_mu.ne', Bool.false_eq_true, ↓reduceIte, μ']
        push_cast
        rfl
      have h2 : (ratRepToRat (false, digitAt (b.1 * N_l + 1) g (eX u).1, N_l) : ℝ) = l_g u := by
        simp [ratRepToRat, hNl.ne', l_g, eX, wordEquivFin]
      rw [h1, h2])]
  have hlhs_eq' :
      (ratRepToRat (ratSumRange b.1 (fun i =>
        ratMinRange T.A (fun a =>
          ratSumRange (T.X ^ b.1) (fun u =>
            ratRepMul (false, muFlat.getD u 0, N_mu)
              (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i) (qFlat.getD i 0) a)))
          (false, b.1, 1))) : ℝ) =
        ∑ i : Fin b.1, h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ' u else 0)
          (qVec i) := by
    rw [ratRepToRat_ratSumRange]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hrow : ∀ a : Fin T.A,
        (ratRepToRat (ratSumRange (T.X ^ b.1) (fun u =>
          ratRepMul (false, muFlat.getD u 0, N_mu)
            (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i.1) (qFlat.getD i.1 0) a.1))) : ℝ) =
          ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ' u else 0) *
            (T.c x (qVec i) a : ℝ) := by
      intro a
      rw [ratRepToRat_ratSumRange]
      push_cast
      have hterm_u : ∀ u : Word T.X b.1,
          (ratRepToRat (ratRepMul (false, muFlat.getD (eX u).1 0, N_mu)
            (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X (eX u).1 i.1)
              (qFlat.getD i.1 0) a.1)) : ℝ) =
            μ' u * (T.c (u i) (qVec i) a : ℝ) := by
        intro u
        rw [ratRepToRat_mul]
        push_cast
        have h1 : (ratRepToRat (false, muFlat.getD (eX u).1 0, N_mu) : ℝ) = μ' u := by
          have hm' := hmu_get (eX u).1 (eX u).2
          have hnat_eq : natToTuple T.hX b.1 (eX u).1 = u := natToTuple_tupleToNat T.hX b.1 u
          rw [hnat_eq] at hm'
          rw [hm']
          simp only [ratRepToRat, hN_mu.ne', Bool.false_eq_true, ↓reduceIte, μ']
          push_cast
          rfl
        have hu_dig : digitAt T.X (eX u).1 i.1 = (u i).1 := digitAt_tupleToNat T.hX b.1 u i
        have h2 : (ratRepToRat (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X (eX u).1 i.1)
            (qFlat.getD i.1 0) a.1) : ℝ) = (T.c (u i) (qVec i) a : ℝ) := by
          have hqeq : qFlat.getD i.1 0 = (qVec i).1 := hq_get i
          rw [hu_dig, hqeq]
          exact_mod_cast hcost (u i) (qVec i) a
        rw [h1, h2]
      rw [← Fintype.sum_equiv eX (fun u : Word T.X b.1 => μ' u * (T.c (u i) (qVec i) a : ℝ))
        _ (fun u => (hterm_u u).symm)]
      calc
        ∑ u : Word T.X b.1, μ' u * (T.c (u i) (qVec i) a : ℝ)
            = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                (if u i = x then μ' u * (T.c x (qVec i) a : ℝ) else 0) :=
              Finset.sum_congr rfl (fun u _ => by simp)
        _ = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
              (if u i = x then μ' u * (T.c x (qVec i) a : ℝ) else 0) := Finset.sum_comm
        _ = ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ' u else 0) *
              (T.c x (qVec i) a : ℝ) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun u _ => by by_cases hux : u i = x <;> simp [hux])
    have hinit : ∀ a : Fin T.A,
        ratRepToRat (ratSumRange (T.X ^ b.1) (fun u =>
          ratRepMul (false, muFlat.getD u 0, N_mu)
            (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i.1) (qFlat.getD i.1 0) a.1))) ≤
          ratRepToRat (false, b.1, 1) := by
      intro a
      have hleR :
          (ratRepToRat (ratSumRange (T.X ^ b.1) (fun u =>
            ratRepMul (false, muFlat.getD u 0, N_mu)
              (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i.1)
                (qFlat.getD i.1 0) a.1))) : ℝ) ≤ (ratRepToRat (false, b.1, 1) : ℝ) := by
        rw [hrow a]
        have hmarg := marginal_isProbDist hμ'_prob i
        have hle1 : ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ' u else 0) *
            (T.c x (qVec i) a : ℝ) ≤ 1 := by
          calc
            ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ' u else 0) *
                (T.c x (qVec i) a : ℝ)
                ≤ ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ' u else 0) * 1 :=
                  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
                    (by exact_mod_cast (T.h_bounds x (qVec i) a).2) (hmarg.1 x))
            _ = 1 := by simpa using hmarg.2
        have hb1 : (1 : ℝ) ≤ (ratRepToRat (false, b.1, 1) : ℝ) := by
          have hbpos : (1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast b.2
          simpa [ratRepToRat] using hbpos
        linarith
      exact Rat.cast_le.mp hleR
    let f_a : ℕ → RatRep := fun a =>
      ratSumRange (T.X ^ b.1) (fun u =>
        ratRepMul (false, muFlat.getD u 0, N_mu)
          (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i.1) (qFlat.getD i.1 0) a))
    have hinit' : ∀ a : Fin T.A,
        ratRepToRat (f_a a.1) ≤ ratRepToRat (false, b.1, 1) := hinit
    have hmin := ratRepToRat_ratMinRange_pos T.hA f_a (false, b.1, 1) hinit'
    change ((ratRepToRat (ratMinRange T.A f_a (false, b.1, 1)) : ℚ) : ℝ) = _
    rw [hmin]
    unfold h_q
    have hinf_eq :
        (Finset.univ.inf' (fin_univ_nonempty T.hA) (fun a : Fin T.A =>
          (ratRepToRat (f_a a.1) : ℝ))) =
          ((Finset.univ.inf' (fin_univ_nonempty T.hA) (fun a : Fin T.A =>
            ratRepToRat (f_a a.1)) : ℚ) : ℝ) := by
      rw [rat_cast_finset_inf' (fin_univ_nonempty T.hA)]
    rw [← hinf_eq]
    exact finset_inf'_congr _ _ rfl (fun a _ => hrow a)
  refine (Rat.cast_lt (K := ℝ)).mp ?_
  rw [hrhs_eq', hlhs_eq']
  exact hstrict'

private lemma prod_div_mul_self (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, 0 < f i) :
    ∀ g < n, 0 < (∏ j : Fin n, f j.1) / f g ∧
      ((∏ j : Fin n, f j.1) / f g) * f g = ∏ j : Fin n, f j.1 := by
  intro g hg
  have hprod_pos : 0 < ∏ j : Fin n, f j.1 := Finset.prod_pos (fun j _ => hf j.1)
  have hdvd : f g ∣ ∏ j : Fin n, f j.1 :=
    Finset.dvd_prod_of_mem (fun j : Fin n => f j.1) (Finset.mem_univ (⟨g, hg⟩ : Fin n))
  have hmul : ((∏ j : Fin n, f j.1) / f g) * f g = ∏ j : Fin n, f j.1 :=
    Nat.div_mul_cancel hdvd
  have hk_pos : 0 < (∏ j : Fin n, f j.1) / f g :=
    Nat.div_pos (Nat.le_of_dvd hprod_pos hdvd) (hf g)
  exact ⟨hk_pos, hmul⟩

private lemma checkGridNotUpper_scale (d : LossTableData) (b N_l g N_mu k : ℕ)
    (hk : 0 < k) (hNmu : 0 < N_mu) (muFlat qFlat : List ℕ)
    (hchk : checkGridNotUpper d b N_l g N_mu muFlat qFlat = true) :
    checkGridNotUpper d b N_l g (k * N_mu) (muFlat.map (fun x => k * x)) qFlat = true := by
  unfold checkGridNotUpper checkGridNotUpperRhs checkGridNotUpperLhs at hchk ⊢
  dsimp only at hchk ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, allRange_iff, ratRepLt_iff] at hchk ⊢
  rcases hchk with ⟨⟨hsum, hq⟩, hlt⟩
  have hsum_sc :
      sumRange (d.1 ^ b) (fun u => (muFlat.map (fun x => k * x)).getD u 0) = k * N_mu := by
    rw [sumRange_eq_sum_fin]
    rw [sumRange_eq_sum_fin] at hsum
    have hterm : ∀ u : Fin (d.1 ^ b),
        (muFlat.map (fun x => k * x)).getD u.1 0 = k * muFlat.getD u.1 0 := by
      intro u
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases h : muFlat[u.1]? with
      | none => simp
      | some v => simp
    rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.mul_sum, hsum]
  refine ⟨⟨hsum_sc, hq⟩, ?_⟩
  have hfrac : ∀ u : ℕ,
      ratRepToRat (false, (muFlat.map (fun x => k * x)).getD u 0, k * N_mu) =
        ratRepToRat (false, muFlat.getD u 0, N_mu) := by
    intro u
    have hget : (muFlat.map (fun x => k * x)).getD u 0 = k * muFlat.getD u 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases h : muFlat[u]? <;> simp
    rw [hget]
    have hkn : k * N_mu ≠ 0 := Nat.mul_ne_zero hk.ne' hNmu.ne'
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have hnQ : (N_mu : ℚ) ≠ 0 := by exact_mod_cast hNmu.ne'
    simp only [ratRepToRat, hkn, hNmu.ne', ↓reduceIte, Nat.cast_mul]
    field_simp [hkQ, hnQ]
  have hrhs :
      ratRepToRat (ratSumRange (d.1 ^ b) (fun u =>
        ratRepMul (false, (muFlat.map (fun x => k * x)).getD u 0, k * N_mu)
          (false, digitAt (b * N_l + 1) g u, N_l))) =
      ratRepToRat (ratSumRange (d.1 ^ b) (fun u =>
        ratRepMul (false, muFlat.getD u 0, N_mu)
          (false, digitAt (b * N_l + 1) g u, N_l))) := by
    rw [ratRepToRat_ratSumRange, ratRepToRat_ratSumRange]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [ratRepToRat_mul, ratRepToRat_mul, hfrac u.1]
  have hlhs :
      ratRepToRat (ratSumRange b (fun i =>
        ratMinRange d.2.2.1 (fun a =>
          ratSumRange (d.1 ^ b) (fun u =>
            ratRepMul (false, (muFlat.map (fun x => k * x)).getD u 0, k * N_mu)
              (tableDataCost d (digitAt d.1 u i) (qFlat.getD i 0) a)))
          (false, b, 1))) =
      ratRepToRat (ratSumRange b (fun i =>
        ratMinRange d.2.2.1 (fun a =>
          ratSumRange (d.1 ^ b) (fun u =>
            ratRepMul (false, muFlat.getD u 0, N_mu)
              (tableDataCost d (digitAt d.1 u i) (qFlat.getD i 0) a)))
          (false, b, 1))) := by
    rw [ratRepToRat_ratSumRange, ratRepToRat_ratSumRange]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ratRepToRat_ratMinRange, ratRepToRat_ratMinRange]
    refine finset_inf'_congr _ _ rfl (fun o _ => ?_)
    rcases o with _ | a
    · rfl
    · dsimp only
      rw [ratRepToRat_ratSumRange, ratRepToRat_ratSumRange]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [ratRepToRat_mul, ratRepToRat_mul, hfrac u.1]
  rw [hrhs, hlhs]
  exact hlt

lemma V_b_lt_iff_exists_checkVbLt (T : LossTable) {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d)
    (b : ℕ+) {s θ : RatRep} (hs_nn : ratRepLe (false, 0, 1) s = true)
    (hs_den : 0 < s.2.2) (hθ : 0 < ratRepToRat θ) :
    V_b T b (ratRepToRat s) < (ratRepToRat θ : ℝ) ↔
      ∃ w : ℕ, checkVbLt d b.1 s θ w = true := by
  obtain ⟨rs, hdec, hrs_len, hcost⟩ := decodeLossTableData_encodeLossTable T
  rw [hd] at hdec
  simp only [Option.some.injEq] at hdec
  subst hdec
  have hsR_nn : (0 : ℝ) ≤ (ratRepToRat s : ℝ) := by
    rw [ratRepLe_iff] at hs_nn
    have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
    rw [h0] at hs_nn
    exact Rat.cast_nonneg.mpr hs_nn
  have hsR_eq : (ratRepToRat s : ℝ) = (s.2.1 : ℝ) / (s.2.2 : ℝ) :=
    ratRepToRat_of_nonneg hs_nn hs_den
  have hθR_pos : (0 : ℝ) < (ratRepToRat θ : ℝ) := Rat.cast_pos.mpr hθ
  let eX := wordEquivFin T.X b.1 T.hX
  constructor
  · intro hVb
    unfold V_b at hVb
    have hne_outer :
        { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
          v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
            IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^
              (-(ratRepToRat s : ℝ) * l u) } }.Nonempty := by
      let u0 : Word T.X b.1 := (word_nonempty T b).some
      exact ⟨_, fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩
    obtain ⟨v, ⟨P, hP, rfl⟩, hv_lt⟩ := (csInf_lt_iff
      ⟨0, by
        rintro v ⟨P', hP', rfl⟩
        exact le_csSup_of_le (by
          refine ⟨1, fun w ⟨l, hl, hw⟩ => ?_⟩
          rw [hw]
          calc
            ∑ u, P' u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u)
                ≤ ∑ u, P' u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                  (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsR_nn) (hl.1 u))) (hP'.1 u))
            _ = 1 := by simpa using hP'.2)
          ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
          (Finset.sum_nonneg (fun u _ => mul_nonneg (hP'.1 u)
            (Real.rpow_nonneg (by norm_num) _)))⟩ hne_outer).mp hVb
    set v := sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
      IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^
        (-(ratRepToRat s : ℝ) * l u) }
    have hv_nn : 0 ≤ v := by
      have hbdd : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^
            (-(ratRepToRat s : ℝ) * l u) } := by
        refine ⟨1, fun w ⟨l, hl, hw⟩ => ?_⟩
        rw [hw]
        calc
          ∑ u, P u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u)
              ≤ ∑ u, P u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsR_nn) (hl.1 u))) (hP.1 u))
          _ = 1 := by simpa using hP.2
      exact le_csSup_of_le hbdd ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
        (Finset.sum_nonneg (fun u _ => mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)))
    let gap : ℝ := (ratRepToRat θ : ℝ) - v
    have hgap_pos : 0 < gap := sub_pos.mpr hv_lt
    have : Nonempty (Word T.X b.1) := word_nonempty T b
    have hcard : (Fintype.card (Word T.X b.1) : ℝ) = ((T.X ^ b.1 : ℕ) : ℝ) := by
      simp
    obtain ⟨N_P, hNP_gt⟩ := exists_nat_gt (8 * ((T.X ^ b.1 : ℕ) : ℝ) / gap)
    have hNP_posR : (0 : ℝ) < (N_P : ℝ) := by
      have hpos : 0 < 8 * ((T.X ^ b.1 : ℕ) : ℝ) / gap := by
        have hXb_pos : (0 : ℝ) < ((T.X ^ b.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos T.hX b.1)
        positivity
      linarith
    have hNP : 0 < N_P := by exact_mod_cast hNP_posR
    obtain ⟨mP, hmP_sum, hmP_err⟩ := exists_rat_probDist_l1_close P hP hNP
    let P0 : Word T.X b.1 → ℝ := fun u => (mP u : ℝ) / (N_P : ℝ)
    have hP0_prob : IsProbDist P0 := by
      refine ⟨fun u => div_nonneg (Nat.cast_nonneg _) hNP_posR.le, ?_⟩
      dsimp [P0]
      rw [← finset_sum_div, ← Nat.cast_sum, hmP_sum, div_self hNP_posR.ne']
    have hP0_err : ∑ u : Word T.X b.1, |P u - P0 u| < gap / 4 := by
      have hm1 : ∑ u : Word T.X b.1, |P u - P0 u| ≤ 2 * ((T.X ^ b.1 : ℕ) : ℝ) / (N_P : ℝ) := by
        rwa [← hcard]
      have hm2 : 2 * ((T.X ^ b.1 : ℕ) : ℝ) / (N_P : ℝ) < gap / 4 := by
        rw [div_lt_iff₀ hNP_posR]
        have h1 := (div_lt_iff₀ hgap_pos).mp hNP_gt
        linarith
      exact lt_of_le_of_lt hm1 hm2
    have hP0_sup : ∀ l : Word T.X b.1 → ℝ, IsUpperVector T b l →
        ∑ u : Word T.X b.1, P0 u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) ≤ v + gap / 4 := by
      intro l hl
      have hbdd : BddAbove { w : ℝ | ∃ l' : Word T.X b.1 → ℝ,
          IsUpperVector T b l' ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^
            (-(ratRepToRat s : ℝ) * l' u) } := by
        refine ⟨1, fun w ⟨l', hl', hw⟩ => ?_⟩
        rw [hw]
        calc
          ∑ u, P u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l' u)
              ≤ ∑ u, P u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsR_nn) (hl'.1 u))) (hP.1 u))
          _ = 1 := by simpa using hP.2
      have hv_ge : ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) ≤ v :=
        le_csSup hbdd ⟨l, hl, rfl⟩
      have hdiff : ∑ u : Word T.X b.1, P0 u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) -
          ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) ≤
          ∑ u : Word T.X b.1, |P u - P0 u| := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum (fun u _ => ?_)
        have heq : P0 u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) -
            P u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) =
            (P0 u - P u) * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) := by ring
        rw [heq]
        have hpow_nn : 0 ≤ (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) :=
          Real.rpow_nonneg (by norm_num) _
        have hpow_le1 : (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsR_nn) (hl.1 u))
        calc
          (P0 u - P u) * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u)
              ≤ |P0 u - P u| * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hpow_nn
          _ ≤ |P0 u - P u| * 1 := mul_le_mul_of_nonneg_left hpow_le1 (abs_nonneg _)
          _ = |P u - P0 u| := by rw [mul_one, abs_sub_comm]
      linarith
    let eps : ℝ := min (1 / 2) (gap / (8 * (v + gap / 4 + 2)))
    have heps_pos : 0 < eps := by
      have hv1 : 0 < v + gap / 4 + 2 := by linarith
      exact lt_min (by norm_num) (div_pos hgap_pos (by positivity))
    have heps_le_half : eps ≤ 1 / 2 := min_le_left _ _
    have heps_prod : (1 + eps) * (v + gap / 4 + eps) < (ratRepToRat θ : ℝ) := by
      have h1 : eps ≤ gap / (8 * (v + gap / 4 + 2)) := min_le_right _ _
      have hv_pos : 0 < v + gap / 4 + 2 := by linarith
      have hm : eps * (v + gap / 4 + 2) ≤ gap / 8 := by
        have := mul_le_mul_of_nonneg_right h1 hv_pos.le
        have heq : gap / (8 * (v + gap / 4 + 2)) * (v + gap / 4 + 2) = gap / 8 := by
          field_simp [hv_pos.ne']
        linarith
      have hcalc : (1 + eps) * (v + gap / 4 + eps) =
          v + gap / 4 + eps * (v + gap / 4 + 1 + eps) := by ring
      have hsmall : eps * (v + gap / 4 + 1 + eps) ≤ eps * (v + gap / 4 + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) heps_pos.le
      have hv_eq : v + gap / 4 + gap / 8 < (ratRepToRat θ : ℝ) := by dsimp [gap]; linarith
      linarith
    have hlog_pos : 0 < log2 (1 + eps) := by
      unfold log2
      exact div_pos (Real.log_pos (by linarith)) log_two_pos
    obtain ⟨N_l, hNl_gt⟩ := exists_nat_gt ((ratRepToRat s : ℝ) * (b.1 : ℝ) / log2 (1 + eps))
    have hNl_posR : (0 : ℝ) < (N_l : ℝ) := by
      have hnn : 0 ≤ (ratRepToRat s : ℝ) * (b.1 : ℝ) / log2 (1 + eps) :=
        div_nonneg (mul_nonneg hsR_nn (Nat.cast_nonneg _)) hlog_pos.le
      linarith
    have hNl : 0 < N_l := by exact_mod_cast hNl_posR
    have h2sb_lt : (2 : ℝ) ^ (((s.2.1 * b.1 : ℕ) : ℝ) / ((s.2.2 * N_l : ℕ) : ℝ)) < 1 + eps := by
      have hexp_eq : ((s.2.1 * b.1 : ℕ) : ℝ) / ((s.2.2 * N_l : ℕ) : ℝ) =
          (ratRepToRat s : ℝ) * (b.1 : ℝ) / (N_l : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, hsR_eq]
        have hsd : (s.2.2 : ℝ) ≠ 0 := by exact_mod_cast hs_den.ne'
        field_simp [hsd, hNl_posR.ne']
      rw [hexp_eq]
      have hlt_log : (ratRepToRat s : ℝ) * (b.1 : ℝ) / (N_l : ℝ) < log2 (1 + eps) := by
        rw [div_lt_iff₀ hNl_posR]
        have h1 := (div_lt_iff₀ hlog_pos).mp hNl_gt
        linarith
      have hrpow_lt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt_log
      have h2log : (2 : ℝ) ^ log2 (1 + eps) = 1 + eps := by
        unfold log2
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel₀ _ log_two_pos.ne', Real.exp_log (by linarith)]
      linarith
    obtain ⟨yErr, hyErr_can, hyErr_gt, hyErr_lt⟩ := exists_ratRep_between h2sb_lt
    have hyErr_pow : ratPow2PosLt yErr (s.2.1 * b.1) (s.2.2 * N_l) = true := by
      rw [ratPow2PosLt_iff yErr (s.2.1 * b.1) (Nat.mul_pos hs_den hNl)]
      have h2pos : 0 < (2 : ℝ) ^ (((s.2.1 * b.1 : ℕ) : ℝ) / ((s.2.2 * N_l : ℕ) : ℝ)) := by
        positivity
      exact ⟨lt_trans h2pos hyErr_gt, hyErr_gt⟩
    let L_cnt : ℕ := b.1 * N_l + 1
    let Xb : ℕ := T.X ^ b.1
    let G_sz : ℕ := L_cnt ^ Xb
    have hLcnt : 0 < L_cnt := Nat.succ_pos _
    let l_of : ℕ → Word T.X b.1 → ℝ := fun g u =>
      (digitAt L_cnt g (tupleToNat T.X b.1 u) : ℝ) / (N_l : ℝ)
    have hyU_ex : ∀ (g u : ℕ), ∃ y : RatRep, ratRepCanonical y = true ∧
        (2 : ℝ) ^ (-((s.2.1 * digitAt L_cnt g u : ℕ) : ℝ) / ((s.2.2 * N_l : ℕ) : ℝ)) <
          (ratRepToRat y : ℝ) ∧
        (ratRepToRat y : ℝ) <
          (2 : ℝ) ^ (-((s.2.1 * digitAt L_cnt g u : ℕ) : ℝ) / ((s.2.2 * N_l : ℕ) : ℝ)) + eps :=
      fun g u => exists_ratRep_between (lt_add_of_pos_right _ heps_pos)
    let yU_fn : ℕ → ℕ → RatRep := fun g u => Classical.choose (hyU_ex g u)
    have hyU_spec : ∀ g u,
        ratRepCanonical (yU_fn g u) = true ∧
        (2 : ℝ) ^ (-((s.2.1 * digitAt L_cnt g u : ℕ) : ℝ) / ((s.2.2 * N_l : ℕ) : ℝ)) <
          (ratRepToRat (yU_fn g u) : ℝ) ∧
        (ratRepToRat (yU_fn g u) : ℝ) <
          (2 : ℝ) ^ (-((s.2.1 * digitAt L_cnt g u : ℕ) : ℝ) / ((s.2.2 * N_l : ℕ) : ℝ)) + eps :=
      fun g u => Classical.choose_spec (hyU_ex g u)
    have hyU_neg_lt : ∀ g u, ratPow2NegLt (yU_fn g u) (s.2.1 * digitAt L_cnt g u)
        (s.2.2 * N_l) = true := by
      intro g u
      rw [ratPow2NegLt_iff _ _ (Nat.mul_pos hs_den hNl)]
      have hpos2 : 0 < (2 : ℝ) ^ (-((s.2.1 * digitAt L_cnt g u : ℕ) : ℝ) /
          ((s.2.2 * N_l : ℕ) : ℝ)) := by positivity
      exact ⟨lt_trans hpos2 (hyU_spec g u).2.1, (hyU_spec g u).2.1⟩
    have grid_ex : ∀ g : ℕ, ∃ N_mu_g : ℕ, ∃ mu_g q_g : List ℕ,
        0 < N_mu_g ∧ mu_g.length = Xb ∧ q_g.length = b.1 ∧
        (¬ IsUpperVector T b (l_of g) →
          checkGridNotUpper (T.X, T.Q, T.A, rs) b.1 N_l g N_mu_g mu_g q_g = true) := by
      intro g
      by_cases hup : IsUpperVector T b (l_of g)
      · exact ⟨1, List.replicate Xb 0, List.replicate b.1 0, Nat.one_pos,
          by simp, by simp, fun h => (h hup).elim⟩
      · obtain ⟨N_mu_g, mu_g, q_g, hNm_pos, hml, hql, _, hchk⟩ :=
          checkGridNotUpper_complete T hd b hNl hup
        exact ⟨N_mu_g, mu_g, q_g, hNm_pos, hml, hql, fun _ => hchk⟩
    let N_mu_g_fn : ℕ → ℕ := fun g => Classical.choose (grid_ex g)
    let mu_g_fn : ℕ → List ℕ := fun g => Classical.choose (Classical.choose_spec (grid_ex g))
    let q_g_fn : ℕ → List ℕ := fun g =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (grid_ex g)))
    have hgrid_spec : ∀ g, 0 < N_mu_g_fn g ∧ (mu_g_fn g).length = Xb ∧ (q_g_fn g).length = b.1 ∧
        (¬ IsUpperVector T b (l_of g) →
          checkGridNotUpper (T.X, T.Q, T.A, rs) b.1 N_l g
            (N_mu_g_fn g) (mu_g_fn g) (q_g_fn g) = true) :=
      fun g => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (grid_ex g)))
    let N_mu : ℕ := ∏ g : Fin G_sz, N_mu_g_fn g.1
    have hNmu_pos : 0 < N_mu := Finset.prod_pos (fun g _ => (hgrid_spec g.1).1)
    let k_fn : ℕ → ℕ := fun g => N_mu / N_mu_g_fn g
    have hk_spec : ∀ g < G_sz, 0 < k_fn g ∧ k_fn g * N_mu_g_fn g = N_mu :=
      prod_div_mul_self G_sz N_mu_g_fn (fun j => (hgrid_spec j).1)
    let pCounts : List ℕ := (List.range Xb).map (fun idx => mP (natToTuple T.hX b.1 idx))
    let yU : List RatRep := ((List.range G_sz).map (fun g =>
      (List.range Xb).map (fun u => yU_fn g u))).foldr (· ++ ·) []
    let muAll : List ℕ := ((List.range G_sz).map (fun g =>
      (mu_g_fn g).map (fun x => k_fn g * x))).foldr (· ++ ·) []
    let qAll : List ℕ := ((List.range G_sz).map (fun g => q_g_fn g)).foldr (· ++ ·) []
    have hyU_props := list_flatten_range_props G_sz Xb
      (fun g => (List.range Xb).map (fun u => yU_fn g u)) (fun g _ => by simp)
    have hmuAll_props := list_flatten_range_props G_sz Xb
      (fun g => (mu_g_fn g).map (fun x => k_fn g * x))
      (fun g _ => by simp [(hgrid_spec g).2.1])
    have hqAll_props := list_flatten_range_props G_sz b.1
      (fun g => q_g_fn g) (fun g _ => (hgrid_spec g).2.2.1)
    have hyU_can : ∀ r ∈ yU, ratRepCanonical r = true := by
      intro r hr
      obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hr
      rw [hyU_props.1] at hidx_lt
      have hXb_pos : 0 < Xb := pow_pos T.hX b.1
      set g := idx / Xb
      set u := idx % Xb
      have hg_lt : g < G_sz := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx_lt)
      have hu_lt : u < Xb := Nat.mod_lt idx hXb_pos
      have hidx_eq : g * Xb + u = idx := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod idx Xb
      have hgd := hyU_props.2.2 g hg_lt u hu_lt (false, 0, 1)
      rw [hidx_eq] at hgd
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hyU_props.1]; exact hidx_lt),
        hget] at hgd
      have hgd2 : ((List.range Xb).map (fun u => yU_fn g u)).getD u (false, 0, 1) = yU_fn g u := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu_lt]
        rfl
      rw [hgd2] at hgd
      simp only [Option.getD_some] at hgd
      rw [hgd]
      exact (hyU_spec g u).1
    let yUCodes : List ℕ := (yU.map ratRepToRat).map encodeRat
    let w : ℕ := Nat.pair (N_P - 1) (Nat.pair (N_l - 1) (Nat.pair (N_mu - 1)
      (Nat.pair (encodeRat (ratRepToRat yErr)) (Nat.pair (encodeNatList pCounts)
        (Nat.pair (encodeNatList yUCodes) (Nat.pair (encodeNatList muAll)
          (encodeNatList qAll)))))))
    refine ⟨w, ?_⟩
    unfold checkVbLt checkVbLtStep
    dsimp only
    simp only [w, yUCodes, Nat.unpair_pair, Nat.sub_add_cancel hNP, Nat.sub_add_cancel hNl,
      Nat.sub_add_cancel hNmu_pos, decodeRatRep_encodeRat,
      ratToRatRep_ratRepToRat_of_canonical yErr hyErr_can,
      decodeNatList_encodeNatList, decodeRatList_map_encodeRat_of_canonical yU hyU_can,
      Bool.and_eq_true, decide_eq_true_eq, allRange_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b.2, hs_nn⟩, hs_den⟩, ?_⟩, by simp [pCounts, Xb]⟩, ?_⟩,
      hyU_props.1⟩, hmuAll_props.1⟩, hqAll_props.1⟩, hyErr_pow⟩, ?_⟩
    · rw [ratRepLt_iff]
      have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
      rw [h0]
      exact hθ
    · rw [sumRange_eq_sum_fin]
      have hgetP : ∀ u : Fin Xb, pCounts.getD u.1 0 = mP (natToTuple T.hX b.1 u.1) := by
        intro u
        dsimp [pCounts]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range u.2]
        rfl
      rw [Finset.sum_congr rfl (fun u _ => hgetP u),
        ← Fintype.sum_equiv eX (fun u => mP u)
          (fun idx : Fin Xb => mP (natToTuple T.hX b.1 idx.1)) (fun u => by
          simp [eX, wordEquivFin, natToTuple_tupleToNat])]
      exact hmP_sum
    · intro g hg
      rw [Bool.or_eq_true]
      by_cases hup : IsUpperVector T b (l_of g)
      · left
        rw [Bool.and_eq_true, allRange_iff, ratRepLt_iff]
        refine ⟨fun u hu => ?_, ?_⟩
        · have hyu_eq : yU.getD (g * Xb + u) (false, 0, 1) = yU_fn g u := by
            rw [hyU_props.2.2 g hg u hu (false, 0, 1)]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
            rfl
          rw [hyu_eq]
          exact hyU_neg_lt g u
        · have hsum_ltR :
              (ratRepToRat (ratRepMul yErr (ratSumRange Xb (fun u =>
                ratRepMul (false, pCounts.getD u 0, N_P)
                  (yU.getD (g * Xb + u) (false, 0, 1))))) : ℝ) < (ratRepToRat θ : ℝ) := by
            rw [ratRepToRat_mul, ratRepToRat_ratSumRange]
            push_cast
            have hterm : ∀ idx : Fin Xb,
                (ratRepToRat (ratRepMul (false, pCounts.getD idx.1 0, N_P)
                  (yU.getD (g * Xb + idx.1) (false, 0, 1))) : ℝ) ≤
                  P0 (natToTuple T.hX b.1 idx.1) *
                    ((2 : ℝ) ^ (-((ratRepToRat s : ℝ) * l_of g (natToTuple T.hX b.1 idx.1))) +
                      eps) := by
              intro idx
              rw [ratRepToRat_mul]
              push_cast
              have h1 : (ratRepToRat (false, pCounts.getD idx.1 0, N_P) : ℝ) =
                  P0 (natToTuple T.hX b.1 idx.1) := by
                dsimp [pCounts, P0]
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range idx.2]
                simp [hNP.ne', ratRepToRat]
              have hyu_eq : yU.getD (g * Xb + idx.1) (false, 0, 1) = yU_fn g idx.1 := by
                rw [hyU_props.2.2 g hg idx.1 idx.2 (false, 0, 1)]
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range idx.2]
                rfl
              have h2 : (ratRepToRat (yU.getD (g * Xb + idx.1) (false, 0, 1)) : ℝ) <
                  (2 : ℝ) ^ (-((ratRepToRat s : ℝ) * l_of g (natToTuple T.hX b.1 idx.1))) +
                    eps := by
                rw [hyu_eq]
                have hexp : -((s.2.1 * digitAt L_cnt g idx.1 : ℕ) : ℝ) /
                    ((s.2.2 * N_l : ℕ) : ℝ) =
                    -((ratRepToRat s : ℝ) * l_of g (natToTuple T.hX b.1 idx.1)) := by
                  rw [Nat.cast_mul, Nat.cast_mul, hsR_eq]
                  dsimp [l_of]
                  have hdig : tupleToNat T.X b.1 (natToTuple T.hX b.1 idx.1) = idx.1 :=
                    tupleToNat_natToTuple T.hX b.1 idx.1 idx.2
                  rw [hdig]
                  have hsd : (s.2.2 : ℝ) ≠ 0 := by exact_mod_cast hs_den.ne'
                  field_simp [hsd, hNl_posR.ne']
                rw [← hexp]
                exact (hyU_spec g idx.1).2.2
              rw [h1]
              exact mul_le_mul_of_nonneg_left h2.le (hP0_prob.1 _)
            have hsum_le :
                (∑ idx : Fin Xb, (ratRepToRat (ratRepMul (false, pCounts.getD idx.1 0, N_P)
                  (yU.getD (g * Xb + idx.1) (false, 0, 1))) : ℝ)) ≤
                  ∑ u : Word T.X b.1, P0 u *
                    ((2 : ℝ) ^ (-((ratRepToRat s : ℝ) * l_of g u)) + eps) := by
              calc
                ∑ idx : Fin Xb, (ratRepToRat (ratRepMul (false, pCounts.getD idx.1 0, N_P)
                    (yU.getD (g * Xb + idx.1) (false, 0, 1))) : ℝ)
                    ≤ ∑ idx : Fin Xb, P0 (natToTuple T.hX b.1 idx.1) *
                        ((2 : ℝ) ^ (-((ratRepToRat s : ℝ) * l_of g (natToTuple T.hX b.1 idx.1))) +
                          eps) := Finset.sum_le_sum (fun idx _ => hterm idx)
                _ = ∑ u : Word T.X b.1, P0 u *
                      ((2 : ℝ) ^ (-((ratRepToRat s : ℝ) * l_of g u)) + eps) := by
                    rw [← Fintype.sum_equiv eX
                      (fun u : Word T.X b.1 =>
                        P0 u * ((2 : ℝ) ^ (-((ratRepToRat s : ℝ) * l_of g u)) + eps))
                      (fun idx : Fin Xb => P0 (natToTuple T.hX b.1 idx.1) *
                        ((2 : ℝ) ^ (-((ratRepToRat s : ℝ) * l_of g (natToTuple T.hX b.1 idx.1))) +
                          eps))
                      (fun u => by
                        have hu_eq : natToTuple T.hX b.1 (eX u).1 = u :=
                          natToTuple_tupleToNat T.hX b.1 u
                        simp [hu_eq])]
            have hsplit :
                ∑ u : Word T.X b.1, P0 u *
                    ((2 : ℝ) ^ (-((ratRepToRat s : ℝ) * l_of g u)) + eps) =
                  (∑ u : Word T.X b.1, P0 u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_of g u)) +
                    eps := by
              have h1 : ∀ u, P0 u * ((2 : ℝ) ^ (-((ratRepToRat s : ℝ) * l_of g u)) + eps) =
                  P0 u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_of g u) + P0 u * eps := by
                intro u
                rw [mul_add, neg_mul]
              rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_add_distrib,
                ← Finset.sum_mul, hP0_prob.2, one_mul]
            have hbound_sum := hP0_sup (l_of g) hup
            have hsum_nn : 0 ≤ ∑ idx : Fin Xb, (ratRepToRat (ratRepMul
                (false, pCounts.getD idx.1 0, N_P)
                (yU.getD (g * Xb + idx.1) (false, 0, 1))) : ℝ) := by
              refine Finset.sum_nonneg (fun idx _ => ?_)
              rw [ratRepToRat_mul]
              push_cast
              have h1 : (0 : ℝ) ≤ (ratRepToRat (false, pCounts.getD idx.1 0, N_P) : ℝ) := by
                rw [Rat.cast_nonneg]
                simp only [ratRepToRat, hNP.ne', Bool.false_eq_true, ↓reduceIte]
                exact div_nonneg
                  (Nat.cast_nonneg (pCounts.getD idx.1 0) : (0 : ℚ) ≤ _)
                  (Nat.cast_nonneg N_P : (0 : ℚ) ≤ _)
              have hyu_eq : yU.getD (g * Xb + idx.1) (false, 0, 1) = yU_fn g idx.1 := by
                rw [hyU_props.2.2 g hg idx.1 idx.2 (false, 0, 1)]
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range idx.2]
                rfl
              have h2 : (0 : ℝ) ≤ (ratRepToRat (yU.getD (g * Xb + idx.1) (false, 0, 1)) : ℝ) := by
                rw [hyu_eq]
                have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-((s.2.1 * digitAt L_cnt g idx.1 : ℕ) : ℝ) /
                    ((s.2.2 * N_l : ℕ) : ℝ)) := by positivity
                linarith [(hyU_spec g idx.1).2.1]
              exact mul_nonneg h1 h2
            have hyErr_pos : 0 < (ratRepToRat yErr : ℝ) :=
              lt_trans (by positivity) hyErr_gt
            calc
              (ratRepToRat yErr : ℝ) * ∑ idx : Fin Xb, (ratRepToRat (ratRepMul
                  (false, pCounts.getD idx.1 0, N_P)
                  (yU.getD (g * Xb + idx.1) (false, 0, 1))) : ℝ)
                  ≤ (1 + eps) * (v + gap / 4 + eps) := by
                    refine mul_le_mul hyErr_lt.le ?_ hsum_nn (by positivity)
                    linarith
              _ < (ratRepToRat θ : ℝ) := heps_prod
          exact Rat.cast_lt.mp hsum_ltR
      · right
        rw [hmuAll_props.2.1 g hg, hqAll_props.2.1 g hg]
        have hk := hk_spec g hg
        rw [← hk.2]
        exact checkGridNotUpper_scale (T.X, T.Q, T.A, rs) b.1 N_l g
          (N_mu_g_fn g) (k_fn g) hk.1 (hgrid_spec g).1 (mu_g_fn g) (q_g_fn g)
          ((hgrid_spec g).2.2.2 hup)
  · rintro ⟨w, hchk⟩
    unfold checkVbLt checkVbLtStep at hchk
    dsimp only at hchk
    set p1 := Nat.unpair w
    set N_P := p1.1 + 1
    set p2 := Nat.unpair p1.2
    set N_l := p2.1 + 1
    set p3 := Nat.unpair p2.2
    set N_mu := p3.1 + 1
    set p4 := Nat.unpair p3.2
    set yErrCode := p4.1
    set p5 := Nat.unpair p4.2
    set pCounts := decodeNatList p5.1
    set p6 := Nat.unpair p5.2
    set yUCodes := decodeNatList p6.1
    set p7 := Nat.unpair p6.2
    set muAll := decodeNatList p7.1
    set qAll := decodeNatList p7.2
    cases hdy : decodeRatRep yErrCode with
    | none => simp [hdy] at hchk
    | some yErr =>
      cases hdyU : decodeRatList yUCodes with
      | none => simp [hdy, hdyU] at hchk
      | some yU =>
        simp only [hdy, hdyU, Bool.and_eq_true, decide_eq_true_eq, allRange_iff,
          Bool.or_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hplen⟩, hpsum⟩, hyUlen⟩,
          hmuLen⟩, hqLen⟩, hyErr_pow⟩, hgrid⟩
        have hNP : 0 < N_P := Nat.succ_pos _
        have hNl : 0 < N_l := Nat.succ_pos _
        have hNmu : 0 < N_mu := Nat.succ_pos _
        have hNPR : (0 : ℝ) < (N_P : ℝ) := Nat.cast_pos.mpr hNP
        have hNlR : (0 : ℝ) < (N_l : ℝ) := Nat.cast_pos.mpr hNl
        let L_cnt : ℕ := b.1 * N_l + 1
        let Xb : ℕ := T.X ^ b.1
        let G_sz : ℕ := L_cnt ^ Xb
        let P0 : Word T.X b.1 → ℝ := fun u => (pCounts.getD (eX u).1 0 : ℝ) / (N_P : ℝ)
        have hP0_prob : IsProbDist P0 := by
          refine ⟨fun u => div_nonneg (Nat.cast_nonneg _) hNPR.le, ?_⟩
          dsimp [P0]
          rw [← finset_sum_div, Fintype.sum_equiv eX _ (fun idx : Fin Xb =>
            (pCounts.getD idx.1 0 : ℝ)) (fun _ => rfl)]
          have hnat : (∑ idx : Fin Xb, pCounts.getD idx.1 0) = N_P := by
            rw [← sumRange_eq_sum_fin Xb (fun u => pCounts.getD u 0)]
            exact hpsum
          have hR : (∑ idx : Fin Xb, (pCounts.getD idx.1 0 : ℝ)) = (N_P : ℝ) := by
            exact_mod_cast hnat
          rw [hR, div_self hNPR.ne']
        have hyErr_spec := (ratPow2PosLt_iff yErr (s.2.1 * b.1) (Nat.mul_pos hs_den hNl)).mp
          hyErr_pow
        let sumValOf : ℕ → ℝ := fun g =>
          (ratRepToRat (ratRepMul yErr (ratSumRange Xb (fun u =>
            ratRepMul (false, pCounts.getD u 0, N_P)
              (yU.getD (g * Xb + u) (false, 0, 1))))) : ℝ)
        let l_of : ℕ → Word T.X b.1 → ℝ := fun g u =>
          (digitAt L_cnt g (tupleToNat T.X b.1 u) : ℝ) / (N_l : ℝ)
        have hl_approx : ∀ l : Word T.X b.1 → ℝ, IsUpperVector T b l →
            ∃ g < G_sz, IsUpperVector T b (l_of g) ∧
              ∀ u : Word T.X b.1, l u ≤ l_of g u ∧ l_of g u ≤ l u + 1 / (N_l : ℝ) := by
          intro l hl
          let d_fn : Fin Xb → Fin L_cnt := fun idx =>
            let u := natToTuple T.hX b.1 idx.1
            if h : l u = (b.1 : ℝ) then ⟨b.1 * N_l, Nat.lt_succ_self _⟩
            else
              have hlt_b : l u < (b.1 : ℝ) := lt_of_le_of_ne (hl.2.1 u) h
              have hfl : Nat.floor ((N_l : ℝ) * l u) < b.1 * N_l := by
                rw [Nat.floor_lt (mul_nonneg hNlR.le (hl.1 u))]
                have : (N_l : ℝ) * l u < (N_l : ℝ) * (b.1 : ℝ) :=
                  mul_lt_mul_of_pos_left hlt_b hNlR
                have hcast : ((b.1 * N_l : ℕ) : ℝ) = (N_l : ℝ) * (b.1 : ℝ) := by
                  push_cast; ring
                linarith
              ⟨Nat.floor ((N_l : ℝ) * l u) + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hfl)⟩
          let g := tupleToNat L_cnt Xb d_fn
          have hg_lt : g < G_sz := tupleToNat_lt (Nat.succ_pos _) Xb d_fn
          have hdig : ∀ u : Word T.X b.1,
              digitAt L_cnt g (tupleToNat T.X b.1 u) = (d_fn (eX u)).1 := fun u =>
            digitAt_tupleToNat (Nat.succ_pos _) Xb d_fn (eX u)
          have hbounds : ∀ u : Word T.X b.1,
              l u ≤ l_of g u ∧ l_of g u ≤ l u + 1 / (N_l : ℝ) := by
            intro u
            dsimp [l_of]
            rw [hdig u]
            have hnat_u : natToTuple T.hX b.1 (eX u).1 = u := natToTuple_tupleToNat T.hX b.1 u
            dsimp [d_fn]
            rw [hnat_u]
            by_cases hu : l u = (b.1 : ℝ)
            · simp only [hu, ↓reduceDIte, Nat.cast_mul]
              have hdiv : (b.1 : ℝ) * (N_l : ℝ) / (N_l : ℝ) = (b.1 : ℝ) := by
                field_simp [hNlR.ne']
              rw [hdiv]
              exact ⟨le_rfl, le_add_of_nonneg_right (div_nonneg zero_le_one hNlR.le)⟩
            · simp only [hu, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
              have h1 : (N_l : ℝ) * l u < (Nat.floor ((N_l : ℝ) * l u) : ℝ) + 1 :=
                Nat.lt_floor_add_one _
              have h2 : (Nat.floor ((N_l : ℝ) * l u) : ℝ) ≤ (N_l : ℝ) * l u :=
                Nat.floor_le (mul_nonneg hNlR.le (hl.1 u))
              refine ⟨?_, ?_⟩
              · rw [le_div_iff₀ hNlR]
                linarith
              · rw [div_le_iff₀ hNlR]
                have hmul : (l u + 1 / (N_l : ℝ)) * (N_l : ℝ) = (N_l : ℝ) * l u + 1 := by
                  field_simp [hNlR.ne']
                linarith
          have hup_g : IsUpperVector T b (l_of g) := by
            refine ⟨fun u => le_trans (hl.1 u) (hbounds u).1, fun u => ?_, fun μ hμ => ?_⟩
            · dsimp [l_of]
              rw [div_le_iff₀ hNlR]
              have hle : digitAt L_cnt g (tupleToNat T.X b.1 u) ≤ b.1 * N_l :=
                Nat.le_of_lt_succ (digitAt_lt (Nat.succ_pos _) g _)
              exact_mod_cast hle
            · calc
                ∑ i : Fin b.1, UMT2.g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
                    ≤ ∑ u : Word T.X b.1, μ u * l u := hl.2.2 μ hμ
                _ ≤ ∑ u : Word T.X b.1, μ u * l_of g u :=
                    Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hbounds u).1 (hμ.1 u))
          exact ⟨g, hg_lt, hup_g, hbounds⟩
        have hcaseA : ∀ g < G_sz, IsUpperVector T b (l_of g) →
            sumValOf g < (ratRepToRat θ : ℝ) := by
          intro g hg hup
          rcases hgrid g hg with hA | hB
          · rw [ratRepLt_iff] at hA
            dsimp [sumValOf]
            exact (Rat.cast_lt (K := ℝ)).mpr hA.2
          · exact False.elim (checkGridNotUpper_sound T hd b hNl hNmu _ _ hB hup)
        have hconst_ex := hl_approx (fun _ => (b.1 : ℝ)) (const_upperVector T b)
        let S_up : Finset ℕ :=
          (Finset.range G_sz).filter (fun g => sumValOf g < (ratRepToRat θ : ℝ))
        have hS_ne : S_up.Nonempty := by
          obtain ⟨g0, hg0_lt, hup0, _⟩ := hconst_ex
          exact ⟨g0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg0_lt, hcaseA g0 hg0_lt hup0⟩⟩
        let M : ℝ := S_up.sup' hS_ne sumValOf
        have hM_lt : M < (ratRepToRat θ : ℝ) := by
          rw [Finset.sup'_lt_iff]
          intro g hg
          exact (Finset.mem_filter.mp hg).2
        have hsup_le : sSup { w' : ℝ | ∃ l : Word T.X b.1 → ℝ,
            IsUpperVector T b l ∧ w' = ∑ u : Word T.X b.1, P0 u * (2 : ℝ) ^
              (-(ratRepToRat s : ℝ) * l u) } ≤ M := by
          have hne_inner : { w' : ℝ | ∃ l : Word T.X b.1 → ℝ,
              IsUpperVector T b l ∧ w' = ∑ u : Word T.X b.1, P0 u * (2 : ℝ) ^
                (-(ratRepToRat s : ℝ) * l u) }.Nonempty :=
            ⟨_, fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
          refine csSup_le hne_inner ?_
          rintro w' ⟨l, hl, rfl⟩
          obtain ⟨g, hg_lt, hup_g, hbounds⟩ := hl_approx l hl
          have hcaseA_g :
              (∀ i < Xb, ratPow2NegLt (yU.getD (g * Xb + i) (false, 0, 1))
                (s.2.1 * digitAt L_cnt g i) (s.2.2 * N_l) = true) ∧
              ratRepToRat (ratRepMul yErr (ratSumRange Xb (fun u =>
                ratRepMul (false, pCounts.getD u 0, N_P)
                  (yU.getD (g * Xb + u) (false, 0, 1))))) < ratRepToRat θ := by
            rcases hgrid g hg_lt with hA | hB
            · rw [ratRepLt_iff] at hA
              exact hA
            · exact False.elim (checkGridNotUpper_sound T hd b hNl hNmu _ _ hB hup_g)
          have hterm_u : ∀ u : Word T.X b.1,
              (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) ≤
                (ratRepToRat yErr : ℝ) *
                  (ratRepToRat (yU.getD (g * Xb + (eX u).1) (false, 0, 1)) : ℝ) := by
            intro u
            have hyu := (ratPow2NegLt_iff _ _ (Nat.mul_pos hs_den hNl)).mp
              (hcaseA_g.1 (eX u).1 (eX u).2)
            have hexp_g : -((s.2.1 * digitAt L_cnt g (eX u).1 : ℕ) : ℝ) /
                ((s.2.2 * N_l : ℕ) : ℝ) = -(ratRepToRat s : ℝ) * l_of g u := by
              rw [Nat.cast_mul, Nat.cast_mul, hsR_eq]
              dsimp [l_of, eX, wordEquivFin]
              have hsd : (s.2.2 : ℝ) ≠ 0 := by exact_mod_cast hs_den.ne'
              field_simp [hsd, hNlR.ne']
            rw [hexp_g] at hyu
            have hexp_b : ((s.2.1 * b.1 : ℕ) : ℝ) / ((s.2.2 * N_l : ℕ) : ℝ) =
                (ratRepToRat s : ℝ) * (b.1 : ℝ) / (N_l : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_mul, hsR_eq]
              have hsd : (s.2.2 : ℝ) ≠ 0 := by exact_mod_cast hs_den.ne'
              field_simp [hsd, hNlR.ne']
            rw [hexp_b] at hyErr_spec
            have h1_le_b : (1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast b.2
            have hdiff_le : l_of g u - l u ≤ (b.1 : ℝ) / (N_l : ℝ) := by
              calc
                l_of g u - l u ≤ 1 / (N_l : ℝ) := by linarith [(hbounds u).2]
                _ ≤ (b.1 : ℝ) / (N_l : ℝ) := div_le_div_of_nonneg_right h1_le_b hNlR.le
            have hexp_le : -(ratRepToRat s : ℝ) * l u ≤
                (ratRepToRat s : ℝ) * (b.1 : ℝ) / (N_l : ℝ) +
                  (-(ratRepToRat s : ℝ) * l_of g u) := by
              have hmul := mul_le_mul_of_nonneg_left hdiff_le hsR_nn
              rw [mul_div_assoc'] at hmul
              linarith
            have hrpow_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hrpow_le
            exact le_trans hrpow_le (mul_le_mul hyErr_spec.2.le hyu.2.le
              (Real.rpow_nonneg (by norm_num) _) hyErr_spec.1.le)
          have hsum_le_val :
              ∑ u : Word T.X b.1, P0 u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u) ≤ sumValOf g := by
            dsimp [sumValOf]
            rw [ratRepToRat_mul, ratRepToRat_ratSumRange]
            push_cast
            calc
              ∑ u : Word T.X b.1, P0 u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u)
                  ≤ ∑ u : Word T.X b.1, P0 u * ((ratRepToRat yErr : ℝ) *
                      (ratRepToRat (yU.getD (g * Xb + (eX u).1) (false, 0, 1)) : ℝ)) :=
                    Finset.sum_le_sum (fun u _ =>
                    mul_le_mul_of_nonneg_left (hterm_u u) (hP0_prob.1 u))
              _ = (ratRepToRat yErr : ℝ) * ∑ u : Word T.X b.1, P0 u *
                    (ratRepToRat (yU.getD (g * Xb + (eX u).1) (false, 0, 1)) : ℝ) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun u _ => mul_left_comm (P0 u) _ _)
              _ = (ratRepToRat yErr : ℝ) * ∑ idx : Fin Xb,
                    (ratRepToRat (ratRepMul (false, pCounts.getD idx.1 0, N_P)
                      (yU.getD (g * Xb + idx.1) (false, 0, 1))) : ℝ) :=
                    congrArg ((ratRepToRat yErr : ℝ) * ·)
                      (Fintype.sum_equiv eX
                        (fun u : Word T.X b.1 => P0 u *
                          (ratRepToRat (yU.getD (g * Xb + (eX u).1) (false, 0, 1)) : ℝ))
                        (fun idx : Fin Xb =>
                          (ratRepToRat (ratRepMul (false, pCounts.getD idx.1 0, N_P)
                            (yU.getD (g * Xb + idx.1) (false, 0, 1))) : ℝ))
                        (fun u => by
                          rw [ratRepToRat_mul]
                          push_cast
                          have hp1 :
                              (ratRepToRat (false, pCounts.getD (eX u).1 0, N_P) : ℝ) = P0 u := by
                            simp [ratRepToRat, hNP.ne', P0]
                          rw [hp1]))
          have hg_mem : g ∈ S_up := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hg_lt, (Rat.cast_lt (K := ℝ)).mpr hcaseA_g.2⟩
          exact le_trans hsum_le_val (Finset.le_sup' sumValOf hg_mem)
        have hVb_le_M : V_b T b (ratRepToRat s) ≤ M := by
          unfold V_b
          have hbdd_outer : BddBelow
              { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
                v = sSup { w' : ℝ | ∃ l : Word T.X b.1 → ℝ,
                  IsUpperVector T b l ∧ w' = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^
                    (-(ratRepToRat s : ℝ) * l u) } } :=
            ⟨0, fun v ⟨P', hP', hv⟩ => by
              rw [hv]
              exact le_csSup_of_le (by
                refine ⟨1, fun w' ⟨l, hl, hw⟩ => ?_⟩
                rw [hw]
                calc
                  ∑ u, P' u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u)
                      ≤ ∑ u, P' u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsR_nn) (hl.1 u)))
                        (hP'.1 u))
                  _ = 1 := by simpa using hP'.2)
                ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
                (Finset.sum_nonneg (fun u _ => mul_nonneg (hP'.1 u)
                  (Real.rpow_nonneg (by norm_num) _)))⟩
          exact le_trans (csInf_le hbdd_outer ⟨P0, hP0_prob, rfl⟩) hsup_le
        exact lt_of_le_of_lt hVb_le_M hM_lt

lemma V_b_gt_iff_exists_checkVbGt (T : LossTable) {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d)
    (b : ℕ+) {s θ : RatRep} (hs_nn : ratRepLe (false, 0, 1) s = true)
    (hs_den : 0 < s.2.2) (hθ : 0 < ratRepToRat θ) :
    (ratRepToRat θ : ℝ) < V_b T b (ratRepToRat s) ↔
      ∃ w : ℕ, checkVbGt d b.1 s θ w = true := by
  obtain ⟨rs, hdec, hrs_len, hcost⟩ := decodeLossTableData_encodeLossTable T
  rw [hd] at hdec
  simp only [Option.some.injEq] at hdec
  subst hdec
  have hsR_nn : (0 : ℝ) ≤ (ratRepToRat s : ℝ) := by
    rw [ratRepLe_iff] at hs_nn
    have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
    rw [h0] at hs_nn
    exact Rat.cast_nonneg.mpr hs_nn
  have hsR_eq : (ratRepToRat s : ℝ) = (s.2.1 : ℝ) / (s.2.2 : ℝ) :=
    ratRepToRat_of_nonneg hs_nn hs_den
  have hθR_pos : (0 : ℝ) < (ratRepToRat θ : ℝ) := Rat.cast_pos.mpr hθ
  let eX := wordEquivFin T.X b.1 T.hX
  let eQ := wordEquivFin T.Q b.1 T.hQ
  let Xb : ℕ := T.X ^ b.1
  let Qb : ℕ := T.Q ^ b.1
  have hXb_pos : 0 < Xb := pow_pos T.hX b.1
  have hQb_pos : 0 < Qb := pow_pos T.hQ b.1
  constructor
  · intro hVb
    let gap : ℝ := V_b T b (ratRepToRat s) - (ratRepToRat θ : ℝ)
    have hgap_pos : 0 < gap := sub_pos.mpr hVb
    obtain ⟨δ, hδ_can, hδ_gt, hδ_lt⟩ := exists_ratRep_between
      (show gap / 4 < gap / 2 by linarith)
    have hδ_posR : 0 < (ratRepToRat δ : ℝ) := lt_trans (by linarith) hδ_gt
    have hδ_posQ : 0 < ratRepToRat δ := Rat.cast_pos.mp hδ_posR
    obtain ⟨N_P, hNP_gt⟩ := exists_nat_gt (4 * (Xb : ℝ) / (ratRepToRat δ : ℝ))
    have hNP_posR : (0 : ℝ) < (N_P : ℝ) := by
      have hpos : 0 < 4 * (Xb : ℝ) / (ratRepToRat δ : ℝ) := by positivity
      linarith
    have hNP : 0 < N_P := by exact_mod_cast hNP_posR
    have h4Xb_le_δ : ratRepLe (false, 4 * Xb, N_P) δ = true := by
      rw [ratRepLe_iff]
      have hleR : (ratRepToRat (false, 4 * Xb, N_P) : ℝ) ≤ (ratRepToRat δ : ℝ) := by
        have h4Xb_eq : (ratRepToRat (false, 4 * Xb, N_P) : ℝ) = 4 * (Xb : ℝ) / (N_P : ℝ) := by
          simp [ratRepToRat, hNP.ne']
        rw [h4Xb_eq, div_le_iff₀ hNP_posR]
        have h1 := (div_lt_iff₀ hδ_posR).mp hNP_gt
        linarith
      exact Rat.cast_le.mp hleR
    let r0 : ℝ := max (1 / 2) (1 - gap / 16)
    have hr0_ge : 1 / 2 ≤ r0 := le_max_left _ _
    have hr0_lt : r0 < 1 := max_lt (by norm_num) (by linarith)
    have hr0_pos : 0 < r0 := by linarith
    have hneg_log_pos : 0 < -log2 r0 := by
      unfold log2
      rw [neg_pos]
      exact div_neg_of_neg_of_pos (Real.log_neg hr0_pos hr0_lt) log_two_pos
    let ε_dec : ℝ := (-log2 r0) / (2 * ((ratRepToRat s : ℝ) + 1))
    have hε_dec_pos : 0 < ε_dec := div_pos hneg_log_pos (by linarith)
    have hpow_ε_ge : r0 ≤ (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * ε_dec) := by
      have hexp_ge : log2 r0 ≤ -(ratRepToRat s : ℝ) * ε_dec := by
        have hmul : (ratRepToRat s : ℝ) * ε_dec < -log2 r0 := by
          dsimp [ε_dec]
          have hden : 0 < 2 * ((ratRepToRat s : ℝ) + 1) := by linarith
          rw [mul_div_assoc', div_lt_iff₀ hden]
          have hlt1 : (ratRepToRat s : ℝ) * (-log2 r0) <
              2 * ((ratRepToRat s : ℝ) + 1) * (-log2 r0) := by
            nlinarith
          linarith
        linarith
      have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
      have h2log : (2 : ℝ) ^ log2 r0 = r0 := by
        unfold log2
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_div_cancel₀ _ log_two_pos.ne', Real.exp_log hr0_pos]
      linarith
    obtain ⟨N_dec, hNdec_gt⟩ := exists_nat_gt (2 * (b.1 : ℝ) * (T.A : ℝ) / ε_dec)
    have hNdec_posR : (0 : ℝ) < (N_dec : ℝ) := by
      have hpos : 0 < 2 * (b.1 : ℝ) * (T.A : ℝ) / ε_dec := by
        have hbR : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
        have hAR : (0 : ℝ) < (T.A : ℝ) := Nat.cast_pos.mpr T.hA
        positivity
      linarith
    have hNdec : 0 < N_dec := by exact_mod_cast hNdec_posR
    have hNdec_err : (b.1 : ℝ) * (2 * (T.A : ℝ) / (N_dec : ℝ)) < ε_dec := by
      have h1 := (div_lt_iff₀ hε_dec_pos).mp hNdec_gt
      have h2 : 2 * (b.1 : ℝ) * (T.A : ℝ) < ε_dec * (N_dec : ℝ) := by linarith
      rw [← mul_div_assoc, div_lt_iff₀ hNdec_posR]
      linarith
    let M_P : ℕ := (N_P + 1) ^ Xb
    let target : ℝ := V_b T b (ratRepToRat s) - gap / 4
    have htarget_lt : target < V_b T b (ratRepToRat s) := by dsimp [target]; linarith
    have hgrid_ex : ∀ g : ℕ, ∃ (decCounts : Fin Qb → Fin b.1 → Fin T.A → ℕ)
        (zu_fn : Fin Xb → RatRep),
        (∀ u, ratRepCanonical (zu_fn u) = true) ∧
        (sumRange Xb (fun u => digitAt (N_P + 1) g u) = N_P →
          (∀ q i, ∑ a : Fin T.A, decCounts q i a = N_dec) ∧
          (∀ (u : Fin Xb) (q : Fin Qb),
            let cost_uq := ratSumRange b.1 (fun i =>
              ratSumRange T.A (fun a =>
                if hi : i < b.1 then
                  if ha : a < T.A then
                    ratRepMul (false, decCounts q ⟨i, hi⟩ ⟨a, ha⟩, N_dec)
                      (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u.1 i)
                        (digitAt T.Q q.1 i) a)
                  else (false, 0, 1)
                else (false, 0, 1)))
            ratPow2NegGt (zu_fn u) (s.2.1 * cost_uq.2.1) (s.2.2 * cost_uq.2.2) = true) ∧
          (ratRepToRat θ : ℝ) + (ratRepToRat δ : ℝ) <
            ∑ u : Fin Xb, ((digitAt (N_P + 1) g u.1 : ℝ) / (N_P : ℝ)) *
              (ratRepToRat (zu_fn u) : ℝ)) := by
      intro g
      by_cases hg_sum : sumRange Xb (fun u => digitAt (N_P + 1) g u) = N_P
      · let Pg : Word T.X b.1 → ℝ := fun u =>
          (digitAt (N_P + 1) g (eX u).1 : ℝ) / (N_P : ℝ)
        have hPg_prob : IsProbDist Pg := by
          refine ⟨fun u => div_nonneg (Nat.cast_nonneg _) hNP_posR.le, ?_⟩
          dsimp [Pg]
          rw [← finset_sum_div, Fintype.sum_equiv eX _ (fun idx : Fin Xb =>
            (digitAt (N_P + 1) g idx.1 : ℝ)) (fun _ => rfl)]
          have hnat : (∑ idx : Fin Xb, digitAt (N_P + 1) g idx.1) = N_P := by
            rw [← sumRange_eq_sum_fin]
            exact hg_sum
          have hR : (∑ idx : Fin Xb, (digitAt (N_P + 1) g idx.1 : ℝ)) = (N_P : ℝ) := by
            exact_mod_cast hnat
          rw [hR, div_self hNP_posR.ne']
        have hbdd : BddAbove { w' : ℝ | ∃ l : Word T.X b.1 → ℝ,
            IsUpperVector T b l ∧ w' = ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^
              (-(ratRepToRat s : ℝ) * l u) } := by
          refine ⟨1, fun w' ⟨l, hl, hw⟩ => ?_⟩
          rw [hw]
          calc
            ∑ u, Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u)
                ≤ ∑ u, Pg u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                  (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsR_nn) (hl.1 u)))
                  (hPg_prob.1 u))
            _ = 1 := by simpa using hPg_prob.2
        have hne_inner : { w' : ℝ | ∃ l : Word T.X b.1 → ℝ,
            IsUpperVector T b l ∧ w' = ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^
              (-(ratRepToRat s : ℝ) * l u) }.Nonempty :=
          ⟨_, fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
        have hbdd_outer : BddBelow
            { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
              v = sSup { w' : ℝ | ∃ l : Word T.X b.1 → ℝ,
                IsUpperVector T b l ∧ w' = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^
                  (-(ratRepToRat s : ℝ) * l u) } } :=
          ⟨0, fun v ⟨P', hP', hv⟩ => by
            rw [hv]
            exact le_csSup_of_le (by
              refine ⟨1, fun w' ⟨l, hl, hw⟩ => ?_⟩
              rw [hw]
              calc
                ∑ u, P' u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u)
                    ≤ ∑ u, P' u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsR_nn) (hl.1 u)))
                      (hP'.1 u))
                _ = 1 := by simpa using hP'.2)
              ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
              (Finset.sum_nonneg (fun u _ => mul_nonneg (hP'.1 u)
                (Real.rpow_nonneg (by norm_num) _)))⟩
        have hVb_le_sup : V_b T b (ratRepToRat s) ≤
            sSup { w' : ℝ | ∃ l : Word T.X b.1 → ℝ,
              IsUpperVector T b l ∧ w' = ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^
                (-(ratRepToRat s : ℝ) * l u) } :=
          csInf_le hbdd_outer ⟨Pg, hPg_prob, rfl⟩
        have htarget_lt_sup := lt_of_lt_of_le htarget_lt hVb_le_sup
        obtain ⟨_, ⟨lStar, hlStar, rfl⟩, hlStar_gt⟩ := (lt_csSup_iff hbdd hne_inner).mp
          htarget_lt_sup
        obtain ⟨_, _, decStar, hdecStar⟩ := (upperVector_duality T b lStar).mp hlStar
        have hdec_rat : ∀ (q : Fin Qb) (i : Fin b.1), ∃ m : Fin T.A → ℕ,
            (∑ a : Fin T.A, m a = N_dec) ∧
            ∑ a : Fin T.A, |(decStar (eQ.symm q) i).probs a - (m a : ℝ) / (N_dec : ℝ)| ≤
              2 * (T.A : ℝ) / (N_dec : ℝ) := by
          intro q i
          have : Nonempty (Fin T.A) := ⟨⟨0, T.hA⟩⟩
          have h1 := exists_rat_probDist_l1_close (decStar (eQ.symm q) i).probs
            ⟨(decStar (eQ.symm q) i).nonneg, (decStar (eQ.symm q) i).sum_one⟩ hNdec
          simpa [Fintype.card_fin] using h1
        let decCounts : Fin Qb → Fin b.1 → Fin T.A → ℕ := fun q i =>
          Classical.choose (hdec_rat q i)
        have hdecC_spec : ∀ q i, (∑ a : Fin T.A, decCounts q i a = N_dec) ∧
            ∑ a : Fin T.A, |(decStar (eQ.symm q) i).probs a - (decCounts q i a : ℝ) / (N_dec : ℝ)| ≤
              2 * (T.A : ℝ) / (N_dec : ℝ) :=
          fun q i => Classical.choose_spec (hdec_rat q i)
        let cost_rat_fn : Fin Xb → Fin Qb → RatRep := fun u q =>
          ratSumRange b.1 (fun i =>
            ratSumRange T.A (fun a =>
              if hi : i < b.1 then
                if ha : a < T.A then
                  ratRepMul (false, decCounts q ⟨i, hi⟩ ⟨a, ha⟩, N_dec)
                    (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u.1 i) (digitAt T.Q q.1 i) a)
                else (false, 0, 1)
              else (false, 0, 1)))
        have hcost_eq_real : ∀ (u : Fin Xb) (q : Fin Qb),
            (ratRepToRat (cost_rat_fn u q) : ℝ) =
              ∑ i : Fin b.1, ∑ a : Fin T.A, ((decCounts q i a : ℝ) / (N_dec : ℝ)) *
                (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ) := by
          intro u q
          dsimp [cost_rat_fn]
          rw [ratRepToRat_ratSumRange]
          push_cast
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [ratRepToRat_ratSumRange]
          push_cast
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp only [i.2, a.2, ↓reduceDIte, ratRepToRat_mul]
          push_cast
          have h1 : (ratRepToRat (false, decCounts q i a, N_dec) : ℝ) =
              (decCounts q i a : ℝ) / (N_dec : ℝ) := by
            simp [ratRepToRat, hNdec.ne']
          have hu_dig : digitAt T.X u.1 i.1 = ((eX.symm u) i).1 := rfl
          have hq_dig : digitAt T.Q q.1 i.1 = ((eQ.symm q) i).1 := rfl
          have h2 : (ratRepToRat (tableDataCost (T.X, T.Q, T.A, rs)
              (digitAt T.X u.1 i.1) (digitAt T.Q q.1 i.1) a.1) : ℝ) =
              (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ) := by
            exact_mod_cast hcost ((eX.symm u) i) ((eQ.symm q) i) a
          rw [h1, h2]
        have hcost_le_lstar : ∀ (u : Fin Xb) (q : Fin Qb),
            (ratRepToRat (cost_rat_fn u q) : ℝ) ≤ lStar (eX.symm u) + ε_dec := by
          intro u q
          rw [hcost_eq_real]
          have hstar := hdecStar (eX.symm u) (eQ.symm q)
          have hdiff :
              (∑ i : Fin b.1, ∑ a : Fin T.A, ((decCounts q i a : ℝ) / (N_dec : ℝ)) *
                (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ)) -
              (∑ i : Fin b.1, ∑ a : Fin T.A, (decStar (eQ.symm q) i).probs a *
                (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ)) ≤
                (b.1 : ℝ) * (2 * (T.A : ℝ) / (N_dec : ℝ)) := by
            rw [← Finset.sum_sub_distrib]
            calc
              ∑ i : Fin b.1, (∑ a : Fin T.A, ((decCounts q i a : ℝ) / (N_dec : ℝ)) *
                    (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ) -
                  ∑ a : Fin T.A, (decStar (eQ.symm q) i).probs a *
                    (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ))
                  ≤ ∑ _i : Fin b.1, (2 * (T.A : ℝ) / (N_dec : ℝ)) := by
                    refine Finset.sum_le_sum (fun i _ => ?_)
                    rw [← Finset.sum_sub_distrib]
                    calc
                      ∑ a : Fin T.A, (((decCounts q i a : ℝ) / (N_dec : ℝ)) *
                            (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ) -
                          (decStar (eQ.symm q) i).probs a *
                            (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ))
                          = ∑ a : Fin T.A, ((decCounts q i a : ℝ) / (N_dec : ℝ) -
                              (decStar (eQ.symm q) i).probs a) *
                              (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ) :=
                            Finset.sum_congr rfl (fun a _ => by ring)
                      _ ≤ ∑ a : Fin T.A, |(decStar (eQ.symm q) i).probs a -
                            (decCounts q i a : ℝ) / (N_dec : ℝ)| := by
                          refine Finset.sum_le_sum (fun a _ => ?_)
                          calc
                            ((decCounts q i a : ℝ) / (N_dec : ℝ) -
                              (decStar (eQ.symm q) i).probs a) *
                              (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ)
                                ≤ |(decCounts q i a : ℝ) / (N_dec : ℝ) -
                                    (decStar (eQ.symm q) i).probs a| *
                                    (T.c ((eX.symm u) i) ((eQ.symm q) i) a : ℝ) :=
                                  mul_le_mul_of_nonneg_right (le_abs_self _)
                                    (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1)
                            _ ≤ |(decCounts q i a : ℝ) / (N_dec : ℝ) -
                                    (decStar (eQ.symm q) i).probs a| * 1 :=
                                  mul_le_mul_of_nonneg_left
                                    (by exact_mod_cast (T.h_bounds _ _ _).2) (abs_nonneg _)
                            _ = |(decStar (eQ.symm q) i).probs a -
                                    (decCounts q i a : ℝ) / (N_dec : ℝ)| := by
                                  rw [mul_one, abs_sub_comm]
                      _ ≤ 2 * (T.A : ℝ) / (N_dec : ℝ) := (hdecC_spec q i).2
              _ = (b.1 : ℝ) * (2 * (T.A : ℝ) / (N_dec : ℝ)) := by simp
          linarith
        let l_g : Fin Xb → ℝ := fun u =>
          Finset.univ.sup' (fin_univ_nonempty hQb_pos)
            (fun q => (ratRepToRat (cost_rat_fn u q) : ℝ))
        have hl_g_le : ∀ u : Fin Xb, l_g u ≤ lStar (eX.symm u) + ε_dec := fun u =>
          Finset.sup'_le (fin_univ_nonempty hQb_pos) _ (fun q _ => hcost_le_lstar u q)
        have hzu_ex : ∀ u : Fin Xb, ∃ zu : RatRep, ratRepCanonical zu = true ∧
            max 0 ((2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) - gap / 16) <
              (ratRepToRat zu : ℝ) ∧
            (ratRepToRat zu : ℝ) < (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) := by
          intro u
          have hpow_pos : 0 < (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) := by positivity
          exact exists_ratRep_between (max_lt hpow_pos (by linarith))
        let zu_fn : Fin Xb → RatRep := fun u => Classical.choose (hzu_ex u)
        have hzu_spec : ∀ u : Fin Xb, ratRepCanonical (zu_fn u) = true ∧
            max 0 ((2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) - gap / 16) <
              (ratRepToRat (zu_fn u) : ℝ) ∧
            (ratRepToRat (zu_fn u) : ℝ) < (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) :=
          fun u => Classical.choose_spec (hzu_ex u)
        refine ⟨decCounts, zu_fn, fun u => (hzu_spec u).1, fun _ => ⟨fun q i => (hdecC_spec q i).1,
          fun u q => ?_, ?_⟩⟩
        · have hcost_canon : (cost_rat_fn u q).1 = false ∧ 0 < (cost_rat_fn u q).2.2 := by
            refine ratSumRange_nonneg_canon b.1 _ (fun i hi => ?_)
            rw [ratRepToRat_ratSumRange]
            refine Finset.sum_nonneg (fun a _ => ?_)
            simp only [hi, a.2, ↓reduceDIte, ratRepToRat_mul]
            refine mul_nonneg ?_ ?_
            · simp only [ratRepToRat, hNdec.ne', ↓reduceIte, Bool.false_eq_true]
              exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · have hx_dig : digitAt T.X u.1 i = (eX.symm u ⟨i, hi⟩).1 := by
                dsimp [eX, wordEquivFin]
                have h := digitAt_tupleToNat T.hX b.1 (natToTuple T.hX b.1 u.1) ⟨i, hi⟩
                rwa [tupleToNat_natToTuple T.hX b.1 u.1 u.2] at h
              have hq_dig : digitAt T.Q q.1 i = (eQ.symm q ⟨i, hi⟩).1 := by
                dsimp [eQ, wordEquivFin]
                have h := digitAt_tupleToNat T.hQ b.1 (natToTuple T.hQ b.1 q.1) ⟨i, hi⟩
                rwa [tupleToNat_natToTuple T.hQ b.1 q.1 q.2] at h
              rw [hx_dig, hq_dig, hcost (eX.symm u ⟨i, hi⟩) (eQ.symm q ⟨i, hi⟩) a]
              exact_mod_cast (T.h_bounds _ _ _).1
          rw [ratPow2NegGt_iff _ _ (Nat.mul_pos hs_den hcost_canon.2)]
          have hzu_pos : 0 < (ratRepToRat (zu_fn u) : ℝ) :=
            lt_of_le_of_lt (le_max_left _ _) (hzu_spec u).2.1
          refine ⟨hzu_pos, ?_⟩
          have hexp_eq : -((s.2.1 * (cost_rat_fn u q).2.1 : ℕ) : ℝ) /
              ((s.2.2 * (cost_rat_fn u q).2.2 : ℕ) : ℝ) =
              -(ratRepToRat s : ℝ) * (ratRepToRat (cost_rat_fn u q) : ℝ) := by
            have hcr : (ratRepToRat (cost_rat_fn u q) : ℝ) =
                ((cost_rat_fn u q).2.1 : ℝ) / ((cost_rat_fn u q).2.2 : ℝ) := by
              have hc0 : ratRepLe (false, 0, 1) (cost_rat_fn u q) = true := by
                rw [ratRepLe_iff]
                have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
                rw [h0]
                have hnn : 0 ≤ (ratRepToRat (cost_rat_fn u q) : ℝ) := by
                  rw [hcost_eq_real]
                  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ =>
                    mul_nonneg (div_nonneg (Nat.cast_nonneg _) hNdec_posR.le)
                      (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1)))
                exact Rat.cast_nonneg.mp hnn
              exact ratRepToRat_of_nonneg hc0 hcost_canon.2
            rw [Nat.cast_mul, Nat.cast_mul, hsR_eq, hcr]
            have hsd : (s.2.2 : ℝ) ≠ 0 := by exact_mod_cast hs_den.ne'
            have hcd : ((cost_rat_fn u q).2.2 : ℝ) ≠ 0 := by exact_mod_cast hcost_canon.2.ne'
            field_simp [hsd, hcd]
          have hcost_le_lg : (ratRepToRat (cost_rat_fn u q) : ℝ) ≤ l_g u :=
            Finset.le_sup' (fun q' => (ratRepToRat (cost_rat_fn u q') : ℝ)) (Finset.mem_univ q)
          have hpow_le : (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) ≤
              (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * (ratRepToRat (cost_rat_fn u q) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonpos_left hcost_le_lg (neg_nonpos.mpr hsR_nn))
          have hlt := lt_of_lt_of_le (hzu_spec u).2.2 hpow_le
          rwa [hexp_eq]
        · have hsum_low : ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g (eX u)) ≥
              (1 - gap / 16) * ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^
                (-(ratRepToRat s : ℝ) * lStar u) := by
            have hsum_eq : (1 - gap / 16) * ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^
                (-(ratRepToRat s : ℝ) * lStar u) =
                ∑ u : Word T.X b.1, Pg u * ((1 - gap / 16) * (2 : ℝ) ^
                  (-(ratRepToRat s : ℝ) * lStar u)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun u _ => by ring)
            rw [ge_iff_le, hsum_eq]
            refine Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_ (hPg_prob.1 u))
            have h1 : -(ratRepToRat s : ℝ) * (lStar u + ε_dec) ≤
                -(ratRepToRat s : ℝ) * l_g (eX u) := by
              have hu_eq : eX.symm (eX u) = u := eX.left_inv u
              have hl := hl_g_le (eX u)
              rw [hu_eq] at hl
              exact mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hsR_nn)
            have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
            have hsplit : -(ratRepToRat s : ℝ) * (lStar u + ε_dec) =
                -(ratRepToRat s : ℝ) * lStar u + -(ratRepToRat s : ℝ) * ε_dec := by ring
            rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h2
            have hr0_ge' : 1 - gap / 16 ≤ r0 := le_max_right _ _
            have hfac := le_trans hr0_ge' hpow_ε_ge
            rw [mul_comm (1 - gap / 16)]
            calc
              (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * lStar u) * (1 - gap / 16)
                  ≤ (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * lStar u) *
                      (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * ε_dec) :=
                    mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg (by norm_num) _)
              _ ≤ (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g (eX u)) := by
                    simpa [mul_comm] using h2
          have hsum_le1 :
              ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * lStar u) ≤ 1 := by
            calc
              ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * lStar u)
                  ≤ ∑ u : Word T.X b.1, Pg u * 1 := Finset.sum_le_sum (fun u _ =>
                    mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsR_nn) (hlStar.1 u)))
                      (hPg_prob.1 u))
              _ = 1 := by simpa using hPg_prob.2
          have hsum_zu : ∑ u : Fin Xb, Pg (eX.symm u) * (ratRepToRat (zu_fn u) : ℝ) ≥
              (∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g (eX u))) -
                gap / 16 := by
            have heq_Pg_sum :
                (∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g (eX u))) =
                ∑ u : Fin Xb, Pg (eX.symm u) * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) :=
              Fintype.sum_equiv eX _ _ (fun u => by simp)
            rw [heq_Pg_sum]
            have hsub_eq :
                (∑ u : Fin Xb, Pg (eX.symm u) * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u)) -
                  ∑ u : Fin Xb, Pg (eX.symm u) * (ratRepToRat (zu_fn u) : ℝ) ≤ gap / 16 := by
              rw [← Finset.sum_sub_distrib]
              calc
                ∑ u : Fin Xb, (Pg (eX.symm u) * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) -
                    Pg (eX.symm u) * (ratRepToRat (zu_fn u) : ℝ))
                    = ∑ u : Fin Xb, Pg (eX.symm u) *
                        ((2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) - (ratRepToRat (zu_fn u) : ℝ)) :=
                      Finset.sum_congr rfl (fun u _ => by ring)
                _ ≤ ∑ u : Fin Xb, Pg (eX.symm u) * (gap / 16) := by
                      refine Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_
                        (hPg_prob.1 _))
                      have hzu_gt := lt_of_le_of_lt (le_max_right _ _) (hzu_spec u).2.1
                      linarith
                _ = gap / 16 := by
                      rw [← Finset.sum_mul, Fintype.sum_equiv eX.symm _ Pg (fun _ => rfl),
                        hPg_prob.2, one_mul]
            linarith
          have hPg_dig : ∀ u : Fin Xb, Pg (eX.symm u) =
              (digitAt (N_P + 1) g u.1 : ℝ) / (N_P : ℝ) := by
            intro u
            dsimp [Pg]
            have hu_eq : (eX (eX.symm u)).1 = u.1 := congrArg Fin.val (eX.right_inv u)
            rw [hu_eq]
          simp_rw [← hPg_dig]
          have hsum_star_nn : 0 ≤ ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^
              (-(ratRepToRat s : ℝ) * lStar u) :=
            Finset.sum_nonneg (fun u _ => mul_nonneg (hPg_prob.1 u)
              (Real.rpow_nonneg (by norm_num) _))
          have h1_lt : target - gap / 8 <
              ∑ u : Fin Xb, Pg (eX.symm u) * (ratRepToRat (zu_fn u) : ℝ) := by
            have hstep1 : target < ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^
                (-(ratRepToRat s : ℝ) * lStar u) := hlStar_gt
            have hstep2 : (∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^
                (-(ratRepToRat s : ℝ) * lStar u)) - gap / 16 ≤
                (1 - gap / 16) * ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^
                  (-(ratRepToRat s : ℝ) * lStar u) := by
              nlinarith
            linarith
          have h2_lt : (ratRepToRat θ : ℝ) + (ratRepToRat δ : ℝ) < target - gap / 8 := by
            dsimp [target, gap]
            linarith
          linarith
      · exact ⟨fun _ _ _ => 0, fun _ => (false, 1, 1),
          fun _ => (by decide : ratRepCanonical (false, 1, 1) = true),
          fun h => (hg_sum h).elim⟩
    let dec_fn : ℕ → Fin Qb → Fin b.1 → Fin T.A → ℕ := fun g => Classical.choose (hgrid_ex g)
    let zu_fn_all : ℕ → Fin Xb → RatRep := fun g =>
      Classical.choose (Classical.choose_spec (hgrid_ex g))
    have hgrid_spec : ∀ g, (∀ u, ratRepCanonical (zu_fn_all g u) = true) ∧
        (sumRange Xb (fun u => digitAt (N_P + 1) g u) = N_P →
          (∀ q i, ∑ a : Fin T.A, dec_fn g q i a = N_dec) ∧
          (∀ (u : Fin Xb) (q : Fin Qb),
            let cost_uq := ratSumRange b.1 (fun i =>
              ratSumRange T.A (fun a =>
                if hi : i < b.1 then
                  if ha : a < T.A then
                    ratRepMul (false, dec_fn g q ⟨i, hi⟩ ⟨a, ha⟩, N_dec)
                      (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u.1 i)
                        (digitAt T.Q q.1 i) a)
                  else (false, 0, 1)
                else (false, 0, 1)))
            ratPow2NegGt (zu_fn_all g u) (s.2.1 * cost_uq.2.1) (s.2.2 * cost_uq.2.2) = true) ∧
          (ratRepToRat θ : ℝ) + (ratRepToRat δ : ℝ) <
            ∑ u : Fin Xb, ((digitAt (N_P + 1) g u.1 : ℝ) / (N_P : ℝ)) *
              (ratRepToRat (zu_fn_all g u) : ℝ)) :=
      fun g => Classical.choose_spec (Classical.choose_spec (hgrid_ex g))
    let decSlice : ℕ → List ℕ := fun g =>
      ((List.range Qb).map (fun q =>
        ((List.range b.1).map (fun i =>
          (List.range T.A).map (fun a =>
            if hq : q < Qb then
              if hi : i < b.1 then
                if ha : a < T.A then dec_fn g ⟨q, hq⟩ ⟨i, hi⟩ ⟨a, ha⟩
                else 0
              else 0
            else 0))).foldr (· ++ ·) [])).foldr (· ++ ·) []
    have hdecSlice_props : ∀ g, (decSlice g).length = Qb * (b.1 * T.A) ∧
        ∀ (q : Fin Qb) (i : Fin b.1) (a : Fin T.A),
          (decSlice g).getD ((q.1 * b.1 + i.1) * T.A + a.1) 0 = dec_fn g q i a := by
      intro g
      let Fq : ℕ → List ℕ := fun q =>
        ((List.range b.1).map (fun i =>
          (List.range T.A).map (fun a =>
            if hq : q < Qb then
              if hi : i < b.1 then
                if ha : a < T.A then dec_fn g ⟨q, hq⟩ ⟨i, hi⟩ ⟨a, ha⟩
                else 0
              else 0
            else 0))).foldr (· ++ ·) []
      have hFq : ∀ q < Qb, (Fq q).length = b.1 * T.A := by
        intro q _
        exact (list_flatten_range_props b.1 T.A _ (fun _ _ => by simp)).1
      have houter := list_flatten_range_props Qb (b.1 * T.A) Fq hFq
      refine ⟨houter.1, fun q i a => ?_⟩
      have hidx1 : (q.1 * b.1 + i.1) * T.A + a.1 = q.1 * (b.1 * T.A) + (i.1 * T.A + a.1) := by ring
      have hlt_inner : i.1 * T.A + a.1 < b.1 * T.A := by
        have h1 : i.1 * T.A + a.1 < i.1 * T.A + T.A := Nat.add_lt_add_left a.2 (i.1 * T.A)
        have h2 : (i.1 + 1) * T.A ≤ b.1 * T.A := Nat.mul_le_mul_right T.A i.2
        linarith
      dsimp [decSlice]
      rw [hidx1, houter.2.2 q.1 q.2 (i.1 * T.A + a.1) hlt_inner 0]
      have hinner := list_flatten_range_props b.1 T.A
        (fun i' => (List.range T.A).map (fun a' =>
          if hq : q.1 < Qb then
            if hi : i' < b.1 then
              if ha : a' < T.A then dec_fn g ⟨q.1, hq⟩ ⟨i', hi⟩ ⟨a', ha⟩
              else 0
            else 0
          else 0)) (fun _ _ => by simp)
      rw [hinner.2.2 i.1 i.2 a.1 a.2 0]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a.2]
      simp [q.2, i.2, a.2]
    let decAll : List ℕ := ((List.range M_P).map decSlice).foldr (· ++ ·) []
    have hdecAll_props := list_flatten_range_props M_P (Qb * (b.1 * T.A)) decSlice
      (fun g _ => (hdecSlice_props g).1)
    let zL : List RatRep := ((List.range M_P).map (fun g =>
      (List.range Xb).map (fun u =>
        if hu : u < Xb then zu_fn_all g ⟨u, hu⟩ else (false, 1, 1)))).foldr (· ++ ·) []
    have hzL_props := list_flatten_range_props M_P Xb
      (fun g => (List.range Xb).map (fun u =>
        if hu : u < Xb then zu_fn_all g ⟨u, hu⟩ else (false, 1, 1))) (fun _ _ => by simp)
    have hzL_can : ∀ r ∈ zL, ratRepCanonical r = true := by
      intro r hr
      obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hr
      rw [hzL_props.1] at hidx_lt
      set g := idx / Xb
      set u := idx % Xb
      have hg_lt : g < M_P := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx_lt)
      have hu_lt : u < Xb := Nat.mod_lt idx hXb_pos
      have hidx_eq : g * Xb + u = idx := by rw [mul_comm]; exact Nat.div_add_mod idx Xb
      have hgd := hzL_props.2.2 g hg_lt u hu_lt (false, 0, 1)
      rw [hidx_eq] at hgd
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hzL_props.1]; exact hidx_lt),
        hget] at hgd
      have hgd2 : ((List.range Xb).map (fun u =>
          if hu : u < Xb then zu_fn_all g ⟨u, hu⟩ else (false, 1, 1))).getD u (false, 0, 1) =
          zu_fn_all g ⟨u, hu_lt⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu_lt]
        simp [hu_lt]
      rw [hgd2] at hgd
      simp only [Option.getD_some] at hgd
      rw [hgd]
      exact (hgrid_spec g).1 ⟨u, hu_lt⟩
    let zCodes : List ℕ := (zL.map ratRepToRat).map encodeRat
    let w : ℕ := Nat.pair (N_P - 1) (Nat.pair (N_dec - 1)
      (Nat.pair (encodeRat (ratRepToRat δ)) (Nat.pair (encodeNatList decAll)
        (encodeNatList zCodes))))
    refine ⟨w, ?_⟩
    unfold checkVbGt checkVbGtStep
    dsimp only
    simp only [w, zCodes, Nat.unpair_pair, Nat.sub_add_cancel hNP, Nat.sub_add_cancel hNdec,
      decodeRatRep_encodeRat, ratToRatRep_ratRepToRat_of_canonical δ hδ_can,
      decodeNatList_encodeNatList, decodeRatList_map_encodeRat_of_canonical zL hzL_can,
      Bool.and_eq_true, decide_eq_true_eq, allRange_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨b.2, hs_nn⟩, hs_den⟩, ?_⟩, ?_⟩, h4Xb_le_δ⟩, ?_⟩, hzL_props.1⟩, ?_⟩
    · rw [ratRepLt_iff]
      have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
      rw [h0]
      exact hθ
    · rw [ratRepLt_iff]
      have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
      rw [h0]
      exact hδ_posQ
    · rw [hdecAll_props.1]
      ring
    · intro g hg
      by_cases hg_sum : sumRange Xb (fun u => digitAt (N_P + 1) g u) = N_P
      · have hg_sum' : sumRange (T.X ^ b.1) (fun u => digitAt (N_P + 1) g u) = N_P := hg_sum
        simp only [eq_true hg_sum', ↓reduceIte]
        simp only [Bool.and_eq_true, ratRepLt_iff]
        have hgetDec : ∀ (q : Fin Qb) (i : Fin b.1) (a : Fin T.A),
            decAll.getD (((g * Qb + q.1) * b.1 + i.1) * T.A + a.1) 0 = dec_fn g q i a := by
          intro q i a
          have hidx1 : ((g * Qb + q.1) * b.1 + i.1) * T.A + a.1 =
              g * (Qb * (b.1 * T.A)) + ((q.1 * b.1 + i.1) * T.A + a.1) := by ring
          have hlt_inner : (q.1 * b.1 + i.1) * T.A + a.1 < Qb * (b.1 * T.A) := by
            have h1 : i.1 * T.A + a.1 < b.1 * T.A := by
              have ha1 : i.1 * T.A + a.1 < i.1 * T.A + T.A := Nat.add_lt_add_left a.2 _
              have ha2 : (i.1 + 1) * T.A ≤ b.1 * T.A := Nat.mul_le_mul_right T.A i.2
              linarith
            have h2 : q.1 * (b.1 * T.A) + (i.1 * T.A + a.1) < (q.1 + 1) * (b.1 * T.A) := by linarith
            have h3 : (q.1 + 1) * (b.1 * T.A) ≤ Qb * (b.1 * T.A) :=
              Nat.mul_le_mul_right _ q.2
            linarith
          rw [hidx1, hdecAll_props.2.2 g hg _ hlt_inner 0]
          exact (hdecSlice_props g).2 q i a
        have hgetZ : ∀ u : Fin Xb, zL.getD (g * Xb + u.1) (false, 0, 1) = zu_fn_all g u := by
          intro u
          rw [hzL_props.2.2 g hg u.1 u.2 (false, 0, 1)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range u.2]
          simp [u.2]
        obtain ⟨hdec_ok_fn, hz_ok_fn, hsum_fn⟩ := (hgrid_spec g).2 hg_sum
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · unfold checkVbGtDecOk
          simp only [allRange_iff, decide_eq_true_eq]
          intro q hq i hi
          rw [sumRange_eq_sum_fin]
          have heq : ∑ a : Fin T.A, decAll.getD (((g * Qb + q) * b.1 + i) * T.A + a.1) 0 =
              ∑ a : Fin T.A, dec_fn g ⟨q, hq⟩ ⟨i, hi⟩ a :=
            Finset.sum_congr rfl (fun a _ => hgetDec ⟨q, hq⟩ ⟨i, hi⟩ a)
          rw [heq]
          exact hdec_ok_fn ⟨q, hq⟩ ⟨i, hi⟩
        · unfold checkVbGtZOk checkVbGtCostUQ
          simp only [allRange_iff, Bool.and_eq_true, decide_eq_true_eq]
          intro u hu q hq
          have hcost_eq_fn :
              ratSumRange b.1 (fun i =>
                ratSumRange T.A (fun a =>
                  ratRepMul (false, decAll.getD (((g * Qb + q) * b.1 + i) * T.A + a) 0, N_dec)
                    (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i) (digitAt T.Q q i) a))) =
              ratSumRange b.1 (fun i =>
                ratSumRange T.A (fun a =>
                  if hi : i < b.1 then
                    if ha : a < T.A then
                      ratRepMul (false, dec_fn g ⟨q, hq⟩ ⟨i, hi⟩ ⟨a, ha⟩, N_dec)
                        (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i) (digitAt T.Q q i) a)
                    else (false, 0, 1)
                  else (false, 0, 1))) := by
            unfold ratSumRange
            congr 1
            refine List.map_congr_left (fun i hiL => ?_)
            have hi : i < b.1 := List.mem_range.mp hiL
            congr 1
            refine List.map_congr_left (fun a haL => ?_)
            have ha : a < T.A := List.mem_range.mp haL
            simp only [hi, ha, ↓reduceDIte]
            rw [hgetDec ⟨q, hq⟩ ⟨i, hi⟩ ⟨a, ha⟩]
          rw [hgetZ ⟨u, hu⟩, hcost_eq_fn]
          have hp2 := hz_ok_fn ⟨u, hu⟩ ⟨q, hq⟩
          have hcost_canon := ratSumRange_nonneg_canon b.1 (fun i =>
            ratSumRange T.A (fun a =>
              if hi : i < b.1 then
                if ha : a < T.A then
                  ratRepMul (false, dec_fn g ⟨q, hq⟩ ⟨i, hi⟩ ⟨a, ha⟩, N_dec)
                    (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i) (digitAt T.Q q i) a)
                else (false, 0, 1)
              else (false, 0, 1))) (fun i hi => by
            rw [ratRepToRat_ratSumRange]
            refine Finset.sum_nonneg (fun a _ => ?_)
            simp only [hi, a.2, ↓reduceDIte, ratRepToRat_mul]
            refine mul_nonneg ?_ ?_
            · simp only [ratRepToRat, hNdec.ne', ↓reduceIte, Bool.false_eq_true]
              exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · exact (hcost ⟨digitAt T.X u i, digitAt_lt T.hX u i⟩
                ⟨digitAt T.Q q i, digitAt_lt T.hQ q i⟩ a).symm ▸ (T.h_bounds _ _ a).1)
          let cost_uq : RatRep := ratSumRange b.1 (fun i =>
            ratSumRange T.A (fun a =>
              if hi : i < b.1 then
                if ha : a < T.A then
                  ratRepMul (false, dec_fn g ⟨q, hq⟩ ⟨i, hi⟩ ⟨a, ha⟩, N_dec)
                    (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u i) (digitAt T.Q q i) a)
                else (false, 0, 1)
              else (false, 0, 1)))
          have hle0 : ratRepLe (false, 0, 1) cost_uq = true := by
            rw [ratRepLe_iff]
            have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
            rw [h0]
            have hnn : 0 ≤ ratRepToRat cost_uq := by
              dsimp [cost_uq]
              rw [ratRepToRat_ratSumRange]
              refine Finset.sum_nonneg (fun i _ => ?_)
              rw [ratRepToRat_ratSumRange]
              refine Finset.sum_nonneg (fun a _ => ?_)
              simp only [i.2, a.2, ↓reduceDIte, ratRepToRat_mul]
              refine mul_nonneg ?_ ?_
              · simp only [ratRepToRat, hNdec.ne', ↓reduceIte, Bool.false_eq_true]
                exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              · exact (hcost ⟨digitAt T.X u i.1, digitAt_lt T.hX u i.1⟩
                  ⟨digitAt T.Q q i.1, digitAt_lt T.hQ q i.1⟩ a).symm ▸ (T.h_bounds _ _ a).1
            exact hnn
          exact ⟨⟨hp2, hle0⟩, hcost_canon.2⟩
        · have hsum_eqR :
              (ratRepToRat (ratSumRange Xb (fun u =>
                ratRepMul (false, digitAt (N_P + 1) g u, N_P)
                  (zL.getD (g * Xb + u) (false, 0, 1)))) : ℝ) =
              ∑ u : Fin Xb, ((digitAt (N_P + 1) g u.1 : ℝ) / (N_P : ℝ)) *
                (ratRepToRat (zu_fn_all g u) : ℝ) := by
            rw [ratRepToRat_ratSumRange]
            push_cast
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [ratRepToRat_mul, hgetZ u]
            push_cast
            have h1 : (ratRepToRat (false, digitAt (N_P + 1) g u.1, N_P) : ℝ) =
                (digitAt (N_P + 1) g u.1 : ℝ) / (N_P : ℝ) := by
              simp [ratRepToRat, hNP.ne']
            rw [h1]
          have hltR : (ratRepToRat (ratRepAdd θ δ) : ℝ) <
              (ratRepToRat (ratSumRange Xb (fun u =>
                ratRepMul (false, digitAt (N_P + 1) g u, N_P)
                  (zL.getD (g * Xb + u) (false, 0, 1)))) : ℝ) := by
            rw [ratRepToRat_add, Rat.cast_add, hsum_eqR]
            exact hsum_fn
          exact Rat.cast_lt.mp hltR
      · have hg_ne : sumRange (T.X ^ b.1) (fun u => digitAt (N_P + 1) g u) ≠ N_P := hg_sum
        simp only [eq_false hg_ne, ↓reduceIte]
  · rintro ⟨w, hchk⟩
    unfold checkVbGt at hchk
    dsimp only at hchk
    set p1 := Nat.unpair w
    set N_P := p1.1 + 1
    set p2 := Nat.unpair p1.2
    set N_dec := p2.1 + 1
    set p3 := Nat.unpair p2.2
    set δCode := p3.1
    set p4 := Nat.unpair p3.2
    set decAll := decodeNatList p4.1
    set zAll := decodeNatList p4.2
    set M_P := (N_P + 1) ^ Xb
    cases hdδ : decodeRatRep δCode with
    | none => simp [hdδ] at hchk
    | some δ =>
      cases hdz : decodeRatList zAll with
      | none => simp [hdδ, hdz] at hchk
      | some zL =>
        simp only [hdδ, hdz, Bool.and_eq_true, decide_eq_true_eq, allRange_iff] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hδ_pos⟩, h4Xb⟩, hdec_len⟩, hz_len⟩, hgrid⟩
        have hNP : 0 < N_P := Nat.succ_pos _
        have hNdec : 0 < N_dec := Nat.succ_pos _
        have hNPR : (0 : ℝ) < (N_P : ℝ) := Nat.cast_pos.mpr hNP
        have hNdecR : (0 : ℝ) < (N_dec : ℝ) := Nat.cast_pos.mpr hNdec
        rw [ratRepLt_iff] at hδ_pos
        have h0_rat : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
        rw [h0_rat] at hδ_pos
        have hδ_posR : 0 < (ratRepToRat δ : ℝ) := Rat.cast_pos.mpr hδ_pos
        rw [ratRepLe_iff] at h4Xb
        have h4XbR : 4 * (Xb : ℝ) / (N_P : ℝ) ≤ (ratRepToRat δ : ℝ) := by
          have h1 : (ratRepToRat (false, 4 * Xb, N_P) : ℝ) ≤ (ratRepToRat δ : ℝ) :=
            Rat.cast_le.mpr h4Xb
          simpa [ratRepToRat, hNP.ne'] using h1
        have hlower_all : ∀ P : Word T.X b.1 → ℝ, IsProbDist P →
            (ratRepToRat θ : ℝ) + (ratRepToRat δ : ℝ) / 2 <
              sSup { w' : ℝ | ∃ l : Word T.X b.1 → ℝ,
                IsUpperVector T b l ∧ w' = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^
                  (-(ratRepToRat s : ℝ) * l u) } := by
          intro P hP
          have : Nonempty (Word T.X b.1) := word_nonempty T b
          obtain ⟨m, hm_sum, hm_err⟩ := exists_rat_probDist_l1_close P hP hNP
          have hm_lt : ∀ idx : Fin Xb, m (eX.symm idx) < N_P + 1 := by
            intro idx
            have hsingle : m (eX.symm idx) ≤ ∑ j : Fin Xb, m (eX.symm j) :=
              Finset.single_le_sum (fun j _ => Nat.zero_le (m (eX.symm j))) (Finset.mem_univ idx)
            have hsum_eq : ∑ j : Fin Xb, m (eX.symm j) = N_P := by
              rw [Fintype.sum_equiv eX.symm _ m (fun _ => rfl)]
              exact hm_sum
            omega
          let d_m : Fin Xb → Fin (N_P + 1) := fun idx => ⟨m (eX.symm idx), hm_lt idx⟩
          let g := tupleToNat (N_P + 1) Xb d_m
          have hg_lt : g < M_P := tupleToNat_lt (Nat.succ_pos _) Xb d_m
          have hdig : ∀ u : Fin Xb, digitAt (N_P + 1) g u.1 = m (eX.symm u) := fun u =>
            digitAt_tupleToNat (Nat.succ_pos _) Xb d_m u
          have hg_sum : sumRange Xb (fun u => digitAt (N_P + 1) g u) = N_P := by
            rw [sumRange_eq_sum_fin]
            rw [Finset.sum_congr rfl (fun u _ => hdig u),
              Fintype.sum_equiv eX.symm _ m (fun _ => rfl)]
            exact hm_sum
          have hg_chk := hgrid g hg_lt
          unfold checkVbGtStep at hg_chk
          dsimp only at hg_chk
          have hg_sum' : sumRange (T.X ^ b.1) (fun u => digitAt (N_P + 1) g u) = N_P := hg_sum
          simp only [eq_true hg_sum', ↓reduceIte] at hg_chk
          simp only [Bool.and_eq_true, ratRepLt_iff] at hg_chk
          rcases hg_chk with ⟨⟨hdec_ok, hz_ok⟩, hsum_lt⟩
          unfold checkVbGtDecOk at hdec_ok
          simp only [allRange_iff, decide_eq_true_eq] at hdec_ok
          unfold checkVbGtZOk checkVbGtCostUQ at hz_ok
          simp only [allRange_iff, Bool.and_eq_true, decide_eq_true_eq] at hz_ok
          let dec_g : JDecoder T b.1 := fun q i =>
            ⟨fun a => (decAll.getD (((g * Qb + (eQ q).1) * b.1 + i.1) * T.A + a.1) 0 : ℝ) /
              (N_dec : ℝ),
              fun a => div_nonneg (Nat.cast_nonneg _) hNdecR.le,
              by
                rw [← finset_sum_div, ← Nat.cast_sum]
                have hsumA := hdec_ok (eQ q).1 (eQ q).2 i.1 i.2
                rw [sumRange_eq_sum_fin] at hsumA
                have hcast : ((∑ a : Fin T.A,
                    decAll.getD (((g * Qb + (eQ q).1) * b.1 + i.1) * T.A + a.1) 0 : ℕ) : ℝ) =
                    (N_dec : ℝ) := by exact_mod_cast hsumA
                rw [hcast, div_self hNdecR.ne']⟩
          let cost_rat : Fin Xb → Fin Qb → RatRep := fun u q =>
            ratSumRange b.1 (fun i =>
              ratSumRange T.A (fun a =>
                ratRepMul (false, decAll.getD (((g * Qb + q.1) * b.1 + i) * T.A + a) 0, N_dec)
                  (tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X u.1 i) (digitAt T.Q q.1 i) a)))
          have hcost_eq_dec : ∀ (u : Word T.X b.1) (q : Fin b.1 → Fin T.Q),
              (ratRepToRat (cost_rat (eX u) (eQ q)) : ℝ) =
                ∑ i : Fin b.1, ∑ a : Fin T.A, (dec_g q i).probs a * (T.c (u i) (q i) a : ℝ) := by
            intro u q
            dsimp [cost_rat, dec_g]
            rw [ratRepToRat_ratSumRange]
            push_cast
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [ratRepToRat_ratSumRange]
            push_cast
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [ratRepToRat_mul]
            push_cast
            have h1 : (ratRepToRat (false,
                decAll.getD (((g * Qb + (eQ q).1) * b.1 + i.1) * T.A + a.1) 0, N_dec) : ℝ) =
                (decAll.getD (((g * Qb + (eQ q).1) * b.1 + i.1) * T.A + a.1) 0 : ℝ) /
                  (N_dec : ℝ) := by
              simp [ratRepToRat, hNdec.ne']
            have hux : digitAt T.X (eX u).1 i.1 = (u i).1 := digitAt_tupleToNat T.hX b.1 u i
            have hqx : digitAt T.Q (eQ q).1 i.1 = (q i).1 := digitAt_tupleToNat T.hQ b.1 q i
            have h2 : (ratRepToRat (tableDataCost (T.X, T.Q, T.A, rs)
                (digitAt T.X (eX u).1 i.1) (digitAt T.Q (eQ q).1 i.1) a.1) : ℝ) =
                (T.c (u i) (q i) a : ℝ) := by
              have hfx : (⟨digitAt T.X (eX u).1 i.1, digitAt_lt T.hX (eX u).1 i.1⟩ : Fin T.X) =
                  u i := Fin.ext hux
              have hfq : (⟨digitAt T.Q (eQ q).1 i.1, digitAt_lt T.hQ (eQ q).1 i.1⟩ : Fin T.Q) =
                  q i := Fin.ext hqx
              have hc := hcost ⟨digitAt T.X (eX u).1 i.1, digitAt_lt T.hX (eX u).1 i.1⟩
                ⟨digitAt T.Q (eQ q).1 i.1, digitAt_lt T.hQ (eQ q).1 i.1⟩ a
              have htc : T.c ⟨digitAt T.X (eX u).1 i.1, digitAt_lt T.hX (eX u).1 i.1⟩
                  ⟨digitAt T.Q (eQ q).1 i.1, digitAt_lt T.hQ (eQ q).1 i.1⟩ a =
                  T.c (u i) (q i) a := by rw [hfx, hfq]
              exact_mod_cast hc.trans htc
            rw [h1, h2]
          let l_g : Word T.X b.1 → ℝ := fun u =>
            Finset.univ.sup' (fin_univ_nonempty hQb_pos) (fun q : Fin Qb =>
              (ratRepToRat (cost_rat (eX u) q) : ℝ))
          have hl_g_upper : IsUpperVector T b l_g := by
            rw [upperVector_duality]
            refine ⟨fun u => Finset.le_sup'_of_le _ (Finset.mem_univ (eQ (fun _ => ⟨0, T.hQ⟩)))
                (by
                  rw [hcost_eq_dec]
                  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ =>
                    mul_nonneg ((dec_g _ i).nonneg a)
                      (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1)))),
              fun u => Finset.sup'_le _ _ (fun q _ => by
                have hq_eq : q = eQ (eQ.symm q) := (eQ.right_inv q).symm
                rw [hq_eq, hcost_eq_dec]
                calc
                  ∑ i : Fin b.1, ∑ a : Fin T.A, (dec_g (eQ.symm q) i).probs a *
                      (T.c (u i) (eQ.symm q i) a : ℝ)
                      ≤ ∑ i : Fin b.1, ∑ a : Fin T.A, (dec_g (eQ.symm q) i).probs a * 1 :=
                        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ =>
                          mul_le_mul_of_nonneg_left (by exact_mod_cast (T.h_bounds _ _ _).2)
                            ((dec_g (eQ.symm q) i).nonneg a)))
                  _ = ∑ _i : Fin b.1, (1 : ℝ) := Finset.sum_congr rfl (fun i _ => by
                        simp only [mul_one, (dec_g (eQ.symm q) i).sum_one])
                  _ = (b.1 : ℝ) := by simp),
              dec_g, fun u q => by
                rw [← hcost_eq_dec]
                exact Finset.le_sup' (fun q' => (ratRepToRat (cost_rat (eX u) q') : ℝ))
                  (Finset.mem_univ (eQ q))⟩
          have hzu_lt_2 : ∀ u : Word T.X b.1,
              (ratRepToRat (zL.getD (g * Xb + (eX u).1) (false, 0, 1)) : ℝ) <
                (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) := by
            intro u
            obtain ⟨qMax, _, hqMax⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty hQb_pos)
              (fun q : Fin Qb => (ratRepToRat (cost_rat (eX u) q) : ℝ))
            have hz_q := hz_ok (eX u).1 (eX u).2 qMax.1 qMax.2
            have hpow_ok := (ratPow2NegGt_iff _ _ (Nat.mul_pos hs_den hz_q.2)).mp hz_q.1.1
            have hcr : (ratRepToRat (cost_rat (eX u) qMax) : ℝ) =
                ((cost_rat (eX u) qMax).2.1 : ℝ) / ((cost_rat (eX u) qMax).2.2 : ℝ) :=
              ratRepToRat_of_nonneg hz_q.1.2 hz_q.2
            have hexp_eq : -((s.2.1 * (cost_rat (eX u) qMax).2.1 : ℕ) : ℝ) /
                ((s.2.2 * (cost_rat (eX u) qMax).2.2 : ℕ) : ℝ) =
                -(ratRepToRat s : ℝ) * l_g u := by
              dsimp [l_g]
              rw [Nat.cast_mul, Nat.cast_mul, hsR_eq, hqMax, hcr]
              have hsd : (s.2.2 : ℝ) ≠ 0 := by exact_mod_cast hs_den.ne'
              have hcd : ((cost_rat (eX u) qMax).2.2 : ℝ) ≠ 0 := by exact_mod_cast hz_q.2.ne'
              field_simp [hsd, hcd]
            dsimp [Xb]
            rw [hexp_eq] at hpow_ok
            exact hpow_ok.2
          let Pg : Word T.X b.1 → ℝ := fun u => (m u : ℝ) / (N_P : ℝ)
          have hPg_prob : IsProbDist Pg := by
            refine ⟨fun u => div_nonneg (Nat.cast_nonneg _) hNPR.le, ?_⟩
            dsimp [Pg]
            rw [← finset_sum_div, ← Nat.cast_sum, hm_sum, div_self hNPR.ne']
          have hsum_Pg : (ratRepToRat θ : ℝ) + (ratRepToRat δ : ℝ) <
              ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) := by
            have hsum_ltR : (ratRepToRat (ratRepAdd θ δ) : ℝ) <
                (ratRepToRat (ratSumRange Xb (fun u =>
                  ratRepMul (false, digitAt (N_P + 1) g u, N_P)
                    (zL.getD (g * Xb + u) (false, 0, 1)))) : ℝ) :=
              Rat.cast_lt.mpr hsum_lt
            rw [ratRepToRat_add, Rat.cast_add, ratRepToRat_ratSumRange] at hsum_ltR
            push_cast at hsum_ltR
            have hterm_eq : ∀ u : Word T.X b.1,
                (ratRepToRat (ratRepMul (false, digitAt (N_P + 1) g (eX u).1, N_P)
                  (zL.getD (g * Xb + (eX u).1) (false, 0, 1))) : ℝ) ≤
                  Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) := by
              intro u
              rw [ratRepToRat_mul]
              push_cast
              have h1 : (ratRepToRat (false, digitAt (N_P + 1) g (eX u).1, N_P) : ℝ) = Pg u := by
                have hd1 := hdig (eX u)
                have hue : eX.symm (eX u) = u := eX.left_inv u
                rw [hue] at hd1
                simp [ratRepToRat, hNP.ne', Pg, hd1]
              rw [h1]
              exact mul_le_mul_of_nonneg_left (hzu_lt_2 u).le (hPg_prob.1 u)
            have hsum_le :
                (∑ idx : Fin Xb, (ratRepToRat (ratRepMul (false, digitAt (N_P + 1) g idx.1, N_P)
                  (zL.getD (g * Xb + idx.1) (false, 0, 1))) : ℝ)) ≤
                  ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) := by
              rw [← Fintype.sum_equiv eX _ (fun idx : Fin Xb =>
                (ratRepToRat (ratRepMul (false, digitAt (N_P + 1) g idx.1, N_P)
                  (zL.getD (g * Xb + idx.1) (false, 0, 1))) : ℝ)) (fun _ => rfl)]
              exact Finset.sum_le_sum (fun u _ => hterm_eq u)
            linarith
          have hdiff : ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) -
              ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) ≤
              (ratRepToRat δ : ℝ) / 2 := by
            have h1 : ∑ u : Word T.X b.1, Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) -
                ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) ≤
                ∑ u : Word T.X b.1, |P u - Pg u| := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_le_sum (fun u _ => ?_)
              have heq : Pg u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) -
                  P u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) =
                  (Pg u - P u) * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) := by ring
              rw [heq]
              have hpow_nn : 0 ≤ (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) :=
                Real.rpow_nonneg (by norm_num) _
              have hpow_le1 : (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsR_nn) (hl_g_upper.1 u))
              calc
                (Pg u - P u) * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u)
                    ≤ |Pg u - P u| * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) :=
                      mul_le_mul_of_nonneg_right (le_abs_self _) hpow_nn
                _ ≤ |Pg u - P u| * 1 := mul_le_mul_of_nonneg_left hpow_le1 (abs_nonneg _)
                _ = |P u - Pg u| := by rw [mul_one, abs_sub_comm]
            have hcard : (Fintype.card (Word T.X b.1) : ℝ) = (Xb : ℝ) := by
              simp [Xb]
            have h2 : ∑ u : Word T.X b.1, |P u - Pg u| ≤ 2 * (Xb : ℝ) / (N_P : ℝ) := by
              rwa [← hcard]
            have h3 : 2 * (Xb : ℝ) / (N_P : ℝ) ≤ (ratRepToRat δ : ℝ) / 2 := by
              have h4eq : 4 * (Xb : ℝ) / (N_P : ℝ) = 2 * (2 * (Xb : ℝ) / (N_P : ℝ)) := by ring
              linarith
            linarith
          have hP_lt : (ratRepToRat θ : ℝ) + (ratRepToRat δ : ℝ) / 2 <
              ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l_g u) := by
            linarith
          have hbdd_inner : BddAbove { w' : ℝ | ∃ l : Word T.X b.1 → ℝ,
              IsUpperVector T b l ∧ w' = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^
                (-(ratRepToRat s : ℝ) * l u) } := by
            refine ⟨1, fun w' ⟨l, hl, hw⟩ => ?_⟩
            rw [hw]
            calc
              ∑ u, P u * (2 : ℝ) ^ (-(ratRepToRat s : ℝ) * l u)
                  ≤ ∑ u, P u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsR_nn) (hl.1 u)))
                    (hP.1 u))
              _ = 1 := by simpa using hP.2
          exact lt_of_lt_of_le hP_lt (le_csSup hbdd_inner ⟨l_g, hl_g_upper, rfl⟩)
        have hle_Vb : (ratRepToRat θ : ℝ) + (ratRepToRat δ : ℝ) / 2 ≤ V_b T b (ratRepToRat s) := by
          unfold V_b
          have hne_outer :
              { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
                v = sSup { w' : ℝ | ∃ l : Word T.X b.1 → ℝ,
                  IsUpperVector T b l ∧ w' = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^
                    (-(ratRepToRat s : ℝ) * l u) } }.Nonempty := by
            let u0 : Word T.X b.1 := (word_nonempty T b).some
            exact ⟨_, fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩
          refine le_csInf hne_outer ?_
          rintro v ⟨P, hP, rfl⟩
          exact (hlower_all P hP).le
        linarith

lemma log2_nat_le (n : ℕ) (hn : 0 < n) : log2 (n : ℝ) ≤ (n : ℝ) := by
  have hpow : n ≤ 2 ^ n := by
    induction n with
    | zero => omega
    | succ m _ =>
      have h1 : m + 1 ≤ 2 ^ (m + 1) := by
        clear hn
        induction m with
        | zero => norm_num
        | succ k ihk =>
          have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ']
          omega
      exact h1
  have hpowR : (n : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
    have hnat : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hpow
    simpa [Real.rpow_natCast] using hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog := log2_le_log2 hn_pos hpowR
  have h2n : log2 ((2 : ℝ) ^ (n : ℝ)) = (n : ℝ) := by
    unfold log2
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp [log_two_pos.ne']
  linarith

lemma C_b_lipschitz (T : LossTable) (b : ℕ+) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) :
    |C_b T b s₁ - C_b T b s₂| ≤ (b.1 : ℝ) * |s₁ - s₂| := by
  have hmono : ∀ a c : ℝ, 0 ≤ a → a ≤ c →
      V_b T b c ≤ V_b T b a ∧ (2 : ℝ) ^ (-(b.1 : ℝ) * (c - a)) * V_b T b a ≤ V_b T b c := by
    intro a c ha hac
    have hc : 0 ≤ c := le_trans ha hac
    have hV_le : V_b T b c ≤ V_b T b a := by
      unfold V_b
      have hne_outer :
          { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
            v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
              IsUpperVector T b l ∧
              w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-a * l u) } }.Nonempty := by
        let u0 : Word T.X b.1 := (word_nonempty T b).some
        exact ⟨_, fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩
      refine le_csInf hne_outer ?_
      rintro v ⟨P, hP, rfl⟩
      have hbdd_c : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-c * l u) } := by
        refine ⟨1, fun w ⟨l, hl, hw⟩ => ?_⟩
        rw [hw]
        calc
          ∑ u, P u * (2 : ℝ) ^ (-c * l u)
              ≤ ∑ u, P u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (hl.1 u))) (hP.1 u))
          _ = 1 := by simpa using hP.2
      have hbdd_outer_c : BddBelow
          { v' : ℝ | ∃ P' : Word T.X b.1 → ℝ, IsProbDist P' ∧
            v' = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
              IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P' u * (2 : ℝ) ^
                (-c * l u) } } :=
        ⟨0, fun v' ⟨P', hP', hv'⟩ => by
          rw [hv']
          exact le_csSup_of_le (by
            refine ⟨1, fun w ⟨l, hl, hw⟩ => ?_⟩
            rw [hw]
            calc
              ∑ u, P' u * (2 : ℝ) ^ (-c * l u)
                  ≤ ∑ u, P' u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (hl.1 u))) (hP'.1 u))
              _ = 1 := by simpa using hP'.2)
            ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
            (Finset.sum_nonneg (fun u _ => mul_nonneg (hP'.1 u)
              (Real.rpow_nonneg (by norm_num) _)))⟩
      have hinf_le := csInf_le hbdd_outer_c ⟨P, hP, rfl⟩
      have hne_c : { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-c * l u) }.Nonempty :=
        ⟨_, fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
      have hsup_le : sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-c * l u) } ≤
          sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
            IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-a * l u) } := by
        refine csSup_le hne_c ?_
        rintro w ⟨l, hl, rfl⟩
        have hbdd_a : BddAbove { w : ℝ | ∃ l' : Word T.X b.1 → ℝ,
            IsUpperVector T b l' ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-a * l' u) } := by
          refine ⟨1, fun w ⟨l', hl', hw⟩ => ?_⟩
          rw [hw]
          calc
            ∑ u, P u * (2 : ℝ) ^ (-a * l' u)
                ≤ ∑ u, P u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                  (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hl'.1 u))) (hP.1 u))
            _ = 1 := by simpa using hP.2
        have hsum_le : ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-c * l u) ≤
            ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-a * l u) :=
          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_right (neg_le_neg hac) (hl.1 u))) (hP.1 u))
        exact le_trans hsum_le (le_csSup hbdd_a ⟨l, hl, rfl⟩)
      exact le_trans hinf_le hsup_le
    refine ⟨hV_le, ?_⟩
    unfold V_b
    have hne_outer_c :
        { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
          v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
            IsUpperVector T b l ∧
            w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-c * l u) } }.Nonempty := by
      let u0 : Word T.X b.1 := (word_nonempty T b).some
      exact ⟨_, fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩
    refine le_csInf hne_outer_c ?_
    rintro v ⟨P, hP, rfl⟩
    have hbdd_outer_a : BddBelow
        { v' : ℝ | ∃ P' : Word T.X b.1 → ℝ, IsProbDist P' ∧
          v' = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
            IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P' u * (2 : ℝ) ^ (-a * l u) } } :=
      ⟨0, fun v' ⟨P', hP', hv'⟩ => by
        rw [hv']
        exact le_csSup_of_le (by
          refine ⟨1, fun w ⟨l, hl, hw⟩ => ?_⟩
          rw [hw]
          calc
            ∑ u, P' u * (2 : ℝ) ^ (-a * l u)
                ≤ ∑ u, P' u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                  (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hl.1 u))) (hP'.1 u))
            _ = 1 := by simpa using hP'.2)
          ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
          (Finset.sum_nonneg (fun u _ => mul_nonneg (hP'.1 u)
            (Real.rpow_nonneg (by norm_num) _)))⟩
    have hV_le_sup := csInf_le hbdd_outer_a ⟨P, hP, rfl⟩
    have hpow_pos : 0 < (2 : ℝ) ^ (-(b.1 : ℝ) * (c - a)) := by positivity
    have hne_a : { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
        IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-a * l u) }.Nonempty :=
      ⟨_, fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
    have hsup_div :
        sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-a * l u) } ≤
        sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-c * l u) } /
          (2 : ℝ) ^ (-(b.1 : ℝ) * (c - a)) := by
      refine csSup_le hne_a ?_
      rintro w ⟨l, hl, rfl⟩
      rw [le_div_iff₀' hpow_pos]
      have hbdd_c : BddAbove { w : ℝ | ∃ l' : Word T.X b.1 → ℝ,
          IsUpperVector T b l' ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-c * l' u) } := by
        refine ⟨1, fun w ⟨l', hl', hw⟩ => ?_⟩
        rw [hw]
        calc
          ∑ u, P u * (2 : ℝ) ^ (-c * l' u)
              ≤ ∑ u, P u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (hl'.1 u))) (hP.1 u))
          _ = 1 := by simpa using hP.2
      have hsum_le : (2 : ℝ) ^ (-(b.1 : ℝ) * (c - a)) *
          ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-a * l u) ≤
          ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-c * l u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun u _ => ?_)
        have heq : (2 : ℝ) ^ (-(b.1 : ℝ) * (c - a)) * (P u * (2 : ℝ) ^ (-a * l u)) =
            P u * ((2 : ℝ) ^ (-(b.1 : ℝ) * (c - a) + -a * l u)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring
        rw [heq]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          (hP.1 u)
        have hdiff_nn : 0 ≤ c - a := sub_nonneg.mpr hac
        have hmul := mul_le_mul_of_nonneg_right (hl.2.1 u) hdiff_nn
        linarith
      exact le_trans hsum_le (le_csSup hbdd_c ⟨l, hl, rfl⟩)
    have hsup_le : (2 : ℝ) ^ (-(b.1 : ℝ) * (c - a)) *
        sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-a * l u) } ≤
        sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-c * l u) } :=
      (le_div_iff₀' hpow_pos).mp hsup_div
    exact le_trans (mul_le_mul_of_nonneg_left hV_le_sup hpow_pos.le) hsup_le
  have hordered : ∀ a c : ℝ, 0 ≤ a → a ≤ c → C_b T b c - C_b T b a ≤ (b.1 : ℝ) * (c - a) ∧
      0 ≤ C_b T b c - C_b T b a := by
    intro a c ha hac
    have hc : 0 ≤ c := le_trans ha hac
    have hm := hmono a c ha hac
    have hVa_pos : 0 < V_b T b a := V_b_pos T b ha
    have hVc_pos : 0 < V_b T b c := V_b_pos T b hc
    have hlog1 := log2_le_log2 hVc_pos hm.1
    have hlog2 := log2_le_log2 (mul_pos (by positivity) hVa_pos) hm.2
    unfold C_b at *
    have hmul_log : log2 ((2 : ℝ) ^ (-(b.1 : ℝ) * (c - a)) * V_b T b a) =
        -(b.1 : ℝ) * (c - a) + log2 (V_b T b a) := by
      unfold log2
      rw [Real.log_mul (by positivity) hVa_pos.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      field_simp [log_two_pos.ne']
    rw [hmul_log] at hlog2
    constructor <;> linarith
  rcases le_total s₁ s₂ with h12 | h21
  · have ho := hordered s₁ s₂ h1 h12
    have habs1 : |C_b T b s₁ - C_b T b s₂| = C_b T b s₂ - C_b T b s₁ := by
      rw [abs_sub_comm, abs_of_nonneg ho.2]
    have habs2 : |s₁ - s₂| = s₂ - s₁ := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
    rw [habs1, habs2]
    exact ho.1
  · have ho := hordered s₂ s₁ h2 h21
    have habs1 : |C_b T b s₁ - C_b T b s₂| = C_b T b s₁ - C_b T b s₂ := abs_of_nonneg ho.2
    have habs2 : |s₁ - s₂| = s₁ - s₂ := abs_of_nonneg (sub_nonneg.mpr h21)
    rw [habs1, habs2]
    exact ho.1

/-- Body check of `checkRbDivGt` given decoded `(s, θ)`. -/
def checkRbDivGtBody (d : LossTableData) (b : ℕ) (Drep rRep s θ : RatRep) (wVb : ℕ) : Bool :=
  let exp := ratRepMul (false, b, 1) (ratRepAdd (ratRepMul s Drep) rRep)
  decide (0 < b) &&
  ratRepLe (false, 0, 1) s && decide (0 < s.2.2) &&
  ratRepLt (false, 0, 1) θ &&
  decide (exp.1 = false) && decide (0 < exp.2.2) &&
  ratPow2NegGt θ exp.2.1 exp.2.2 &&
  checkVbLt d b s θ wVb

private lemma primrec_checkRbDivGtBody :
    Primrec (fun p : ((LossTableData × ℕ × RatRep × RatRep) × RatRep × RatRep) × ℕ =>
      checkRbDivGtBody p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2.1 p.1.2.2 p.2) := by
  unfold checkRbDivGtBody
  let P := ((LossTableData × ℕ × RatRep × RatRep) × RatRep × RatRep) × ℕ
  have hd : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun p : P => p.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hD : Primrec (fun p : P => p.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hr : Primrec (fun p : P => p.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hs : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hθ : Primrec (fun p : P => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hwVb : Primrec (fun p : P => p.2) := Primrec.snd
  have hexp := primrec_ratRepMul.comp
    (Primrec.pair (Primrec.const false) (Primrec.pair hb (Primrec.const 1)))
    (primrec_ratRepAdd.comp (primrec_ratRepMul.comp hs hD) hr)
  have hc1 := (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) hb
  have hc2 := primrec_ratRepLe.comp (Primrec.const (false, 0, 1)) hs
  have hc3 := (PrimrecRel.decide Primrec.nat_lt).comp
    (Primrec.const 0) (Primrec.snd.comp (Primrec.snd.comp hs))
  have hc4 := primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) hθ
  have hc5 := (PrimrecRel.decide Primrec.eq).comp (Primrec.fst.comp hexp) (Primrec.const false)
  have hc6 := (PrimrecRel.decide Primrec.nat_lt).comp
    (Primrec.const 0) (Primrec.snd.comp (Primrec.snd.comp hexp))
  have hc7 := primrec_ratPow2NegGt.comp (Primrec.pair hθ
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hexp))
      (Primrec.snd.comp (Primrec.snd.comp hexp))))
  have hc8 := primrec_checkVbLt.comp
    (Primrec.pair (Primrec.pair hd (Primrec.pair hb (Primrec.pair hs hθ))) hwVb)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4)
    hc5) hc6) hc7) hc8

/-- Primitive-recursive certificate checker for `R_b(T, b, D) / b > r`. -/
def checkRbDivGt (d : LossTableData) (b : ℕ) (Drep rRep : RatRep) (w : ℕ) : Bool :=
  if ratRepLt rRep (false, 0, 1) then true
  else
    let p1 := Nat.unpair w
    let p2 := Nat.unpair p1.2
    Option.casesOn (decodeRatRep p1.1) false (fun s =>
      Option.casesOn (decodeRatRep p2.1) false (fun θ =>
        checkRbDivGtBody d b Drep rRep s θ p2.2))

private lemma primrec_checkRbDivGt_some2 :
    Primrec₂ (fun (p : ((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep) (θ : RatRep) =>
      checkRbDivGtBody p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.2 θ
        (Nat.unpair (Nat.unpair p.1.2).2).2) := by
  unfold Primrec₂
  let Q := (((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep) × RatRep
  have hd : Primrec (fun q : Q => q.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec (fun q : Q => q.1.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hD : Primrec (fun q : Q => q.1.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hr : Primrec (fun q : Q => q.1.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have hs : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hθ : Primrec (fun q : Q => q.2) := Primrec.snd
  have hwVb : Primrec (fun q : Q => (Nat.unpair (Nat.unpair q.1.1.2).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
  have hres := primrec_checkRbDivGtBody.comp (Primrec.pair
    (Primrec.pair (Primrec.pair hd (Primrec.pair hb (Primrec.pair hD hr)))
      (Primrec.pair hs hθ))
    hwVb)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRbDivGt_some1 :
    Primrec₂ (σ := Bool) (fun (t : (LossTableData × ℕ × RatRep × RatRep) × ℕ) (s : RatRep) =>
      Option.casesOn (decodeRatRep (Nat.unpair (Nat.unpair t.2).2).1) false (fun θ =>
        checkRbDivGtBody t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 s θ
          (Nat.unpair (Nat.unpair t.2).2).2)) := by
  unfold Primrec₂
  let Q := ((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep
  have hθOpt : Primrec (fun q : Q => decodeRatRep (Nat.unpair (Nat.unpair q.1.2).2).1) :=
    primrec_decodeRatRep.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))))
  have hres := Primrec.option_casesOn hθOpt (Primrec.const false) primrec_checkRbDivGt_some2
  exact hres.of_eq (fun _ => rfl)

lemma primrec_checkRbDivGt :
    Primrec (fun t : (LossTableData × ℕ × RatRep × RatRep) × ℕ =>
      checkRbDivGt t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2) := by
  unfold checkRbDivGt
  dsimp only
  let T := (LossTableData × ℕ × RatRep × RatRep) × ℕ
  have hr : Primrec (fun t : T => t.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hsCode : Primrec (fun t : T => (Nat.unpair t.2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hzRat : Primrec (fun _ : T => (false, 0, 1)) := Primrec.const (false, 0, 1)
  have htrue : Primrec (fun _ : T => true) := Primrec.const true
  have hcond := Primrec.eq.comp (primrec_ratRepLt.comp hr hzRat) htrue
  have hstep1 := Primrec.option_casesOn (primrec_decodeRatRep.comp hsCode)
    (Primrec.const false) primrec_checkRbDivGt_some1
  have hres := Primrec.ite hcond htrue hstep1
  exact hres.of_eq (fun _ => by dsimp only)

lemma R_b_div_gt_iff_exists_checkRbDivGt (T : LossTable) {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d)
    (b : ℕ+) {D r : ℚ} (hD : 0 ≤ D) :
    (r : ℝ) < R_b T b D / (b.1 : ℝ) ↔
      ∃ w : ℕ, checkRbDivGt d b.1 (ratToRatRep D) (ratToRatRep r) w = true := by
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  by_cases hr_neg : r < 0
  · have hr_lt_true : ratRepLt (ratToRatRep r) (false, 0, 1) = true := by
      rw [ratRepLt_iff, ratRepToRat_ratToRatRep]
      simpa [ratRepToRat] using hr_neg
    constructor
    · intro _
      refine ⟨0, ?_⟩
      simp [checkRbDivGt, hr_lt_true]
    · intro _
      have hRb_nn : 0 ≤ R_b T b D / (b.1 : ℝ) := div_nonneg (R_b_nonneg T b D hD) hb_pos.le
      have hrR_neg : (r : ℝ) < 0 := by exact_mod_cast hr_neg
      linarith
  · have hr_nn : 0 ≤ r := le_of_not_gt hr_neg
    have hr_lt_false : ratRepLt (ratToRatRep r) (false, 0, 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, ratRepLt_iff, ratRepToRat_ratToRatRep]
      simpa [ratRepToRat] using not_lt_of_ge hr_nn
    constructor
    · intro hlt
      rw [lt_div_iff₀ hb_pos] at hlt
      unfold R_b at hlt
      obtain ⟨v, ⟨s0, hs0, rfl⟩, hv_gt⟩ := (lt_csSup_iff (R_b_set_bddAbove T b hD)
        (R_b_set_nonempty T b D)).mp hlt
      let η : ℝ := C_b T b s0 - s0 * (b.1 : ℝ) * (D : ℝ) - (r : ℝ) * (b.1 : ℝ)
      have hη_pos : 0 < η := sub_pos.mpr hv_gt
      let slope : ℝ := (b.1 : ℝ) * (1 + (D : ℝ)) + 1
      have hslope_pos : 0 < slope := by
        have hDR : (0 : ℝ) ≤ (D : ℝ) := Rat.cast_nonneg.mpr hD
        positivity
      obtain ⟨s, hs_can, hs_gt, hs_lt⟩ := exists_ratRep_between
        (lt_add_of_pos_right s0 (show (0 : ℝ) < η / (2 * slope) by positivity))
      have hs_posR : 0 < (ratRepToRat s : ℝ) := lt_of_le_of_lt hs0 hs_gt
      have hs_nn : ratRepLe (false, 0, 1) s = true := by
        rw [ratRepLe_iff]
        simpa [ratRepToRat] using (Rat.cast_pos.mp hs_posR).le
      have hs_den : 0 < s.2.2 := by
        have := ratRepCanonical_nonneg_fields hs_can (Rat.cast_pos.mp hs_posR).le
        exact this.2
      have hdiff_s :
          |C_b T b (ratRepToRat s) - C_b T b s0| ≤
            (b.1 : ℝ) * ((ratRepToRat s : ℝ) - s0) := by
        have := C_b_lipschitz T b hs_posR.le hs0
        rwa [abs_of_nonneg (sub_nonneg.mpr hs_gt.le)] at this
      have hC_diff : |(C_b T b (ratRepToRat s) - (ratRepToRat s : ℝ) * (b.1 : ℝ) * (D : ℝ)) -
          (C_b T b s0 - s0 * (b.1 : ℝ) * (D : ℝ))| < η / 2 := by
        have h1 : (C_b T b (ratRepToRat s) - (ratRepToRat s : ℝ) * (b.1 : ℝ) * (D : ℝ)) -
            (C_b T b s0 - s0 * (b.1 : ℝ) * (D : ℝ)) =
            (C_b T b (ratRepToRat s) - C_b T b s0) -
              ((ratRepToRat s : ℝ) - s0) * ((b.1 : ℝ) * (D : ℝ)) := by ring
        rw [h1]
        calc
          |(C_b T b (ratRepToRat s) - C_b T b s0) -
              ((ratRepToRat s : ℝ) - s0) * ((b.1 : ℝ) * (D : ℝ))|
              ≤ |C_b T b (ratRepToRat s) - C_b T b s0| +
                  |((ratRepToRat s : ℝ) - s0) * ((b.1 : ℝ) * (D : ℝ))| := abs_sub _ _
          _ ≤ (b.1 : ℝ) * ((ratRepToRat s : ℝ) - s0) +
                ((ratRepToRat s : ℝ) - s0) * ((b.1 : ℝ) * (D : ℝ)) := by
                refine add_le_add hdiff_s ?_
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs_gt.le),
                  abs_of_nonneg (mul_nonneg hb_pos.le (Rat.cast_nonneg.mpr hD))]
          _ = ((ratRepToRat s : ℝ) - s0) * ((b.1 : ℝ) * (1 + (D : ℝ))) := by ring
          _ ≤ ((ratRepToRat s : ℝ) - s0) * slope := by
                refine mul_le_mul_of_nonneg_left (by dsimp [slope]; linarith)
                  (sub_nonneg.mpr hs_gt.le)
          _ < (η / (2 * slope)) * slope :=
                mul_lt_mul_of_pos_right (by linarith) hslope_pos
          _ = η / 2 := by field_simp [hslope_pos.ne']
      have hgt_s : (r : ℝ) * (b.1 : ℝ) <
          C_b T b (ratRepToRat s) - (ratRepToRat s : ℝ) * (b.1 : ℝ) * (D : ℝ) := by
        have := (abs_sub_lt_iff.mp hC_diff).2
        dsimp [η] at this
        linarith
      let exp := ratRepMul (false, b.1, 1) (ratRepAdd (ratRepMul s (ratToRatRep D)) (ratToRatRep r))
      have hexp_val : (ratRepToRat exp : ℝ) =
          (b.1 : ℝ) * ((ratRepToRat s : ℝ) * (D : ℝ) + (r : ℝ)) := by
        dsimp [exp]
        have hb1 : ratRepToRat (false, b.1, 1) = (b.1 : ℚ) := by simp [ratRepToRat]
        rw [ratRepToRat_mul, ratRepToRat_add, ratRepToRat_mul,
          ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep, hb1]
        push_cast
        ring
      have hexp_nnQ : 0 ≤ ratRepToRat exp := by
        dsimp [exp]
        rw [ratRepToRat_mul, ratRepToRat_add, ratRepToRat_mul,
          ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
        have hbQ : (0 : ℚ) ≤ ratRepToRat (false, b.1, 1) := by simp [ratRepToRat]
        exact mul_nonneg hbQ (add_nonneg (mul_nonneg (Rat.cast_pos.mp hs_posR).le hD) hr_nn)
      have hexp_can : ratRepCanonical exp = true := by
        dsimp [exp, ratRepMul]
        exact ratRepCanonical_normRatRep _ _ _
      have hexp_fields := ratRepCanonical_nonneg_fields hexp_can hexp_nnQ
      have hexp_eqR : (ratRepToRat exp : ℝ) = (exp.2.1 : ℝ) / (exp.2.2 : ℝ) := by
        have hle0 : ratRepLe (false, 0, 1) exp = true := by
          rw [ratRepLe_iff]
          simpa [ratRepToRat] using hexp_nnQ
        exact ratRepToRat_of_nonneg hle0 hexp_fields.2
      have hVb_lt_pow : V_b T b (ratRepToRat s) <
          (2 : ℝ) ^ (-((exp.2.1 : ℝ) / (exp.2.2 : ℝ))) := by
        have hlog_lt : log2 (V_b T b (ratRepToRat s)) < -((exp.2.1 : ℝ) / (exp.2.2 : ℝ)) := by
          rw [← hexp_eqR, hexp_val]
          unfold C_b at hgt_s
          linarith
        have hrpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog_lt
        have h2log : (2 : ℝ) ^ log2 (V_b T b (ratRepToRat s)) = V_b T b (ratRepToRat s) := by
          unfold log2
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            mul_div_cancel₀ _ log_two_pos.ne', Real.exp_log (V_b_pos T b hs_posR.le)]
        linarith
      obtain ⟨θ, hθ_can, hθ_gt, hθ_lt⟩ := exists_ratRep_between hVb_lt_pow
      have hθ_posR : 0 < (ratRepToRat θ : ℝ) := lt_trans (V_b_pos T b hs_posR.le) hθ_gt
      have hθ_posQ : 0 < ratRepToRat θ := Rat.cast_pos.mp hθ_posR
      obtain ⟨wVb, hwVb⟩ := (V_b_lt_iff_exists_checkVbLt T hd b hs_nn hs_den hθ_posQ).mp hθ_gt
      let w : ℕ := Nat.pair (encodeRat (ratRepToRat s))
        (Nat.pair (encodeRat (ratRepToRat θ)) wVb)
      refine ⟨w, ?_⟩
      unfold checkRbDivGt checkRbDivGtBody
      dsimp only
      simp only [hr_lt_false, Bool.false_eq_true, ↓reduceIte, w, Nat.unpair_pair,
        decodeRatRep_encodeRat, ratToRatRep_ratRepToRat_of_canonical s hs_can,
        ratToRatRep_ratRepToRat_of_canonical θ hθ_can, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨b.2, hs_nn⟩, hs_den⟩, ?_⟩, hexp_fields.1⟩, hexp_fields.2⟩, ?_⟩, hwVb⟩
      · rw [ratRepLt_iff]
        simpa [ratRepToRat] using hθ_posQ
      · rw [ratPow2NegGt_iff θ exp.2.1 hexp_fields.2]
        have hneg_div : -((exp.2.1 : ℝ)) / (exp.2.2 : ℝ) = -((exp.2.1 : ℝ) / (exp.2.2 : ℝ)) := by
          ring
        rw [hneg_div]
        exact ⟨hθ_posR, hθ_lt⟩
    · rintro ⟨w, hchk⟩
      unfold checkRbDivGt checkRbDivGtBody at hchk
      dsimp only at hchk
      simp only [hr_lt_false, Bool.false_eq_true, ↓reduceIte] at hchk
      set p1 := Nat.unpair w
      set p2 := Nat.unpair p1.2
      cases hds : decodeRatRep p1.1 with
      | none => simp [hds] at hchk
      | some s =>
        cases hdθ : decodeRatRep p2.1 with
        | none => simp [hds, hdθ] at hchk
        | some θ =>
          simp only [hds, hdθ, Bool.and_eq_true, decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨⟨⟨_, hs_nn⟩, hs_den⟩, hθ_pos⟩, _⟩, hexp_den⟩, hpow⟩, hwVb⟩
          rw [ratRepLt_iff] at hθ_pos
          have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
          rw [h0] at hθ_pos
          have hVb_lt := (V_b_lt_iff_exists_checkVbLt T hd b hs_nn hs_den hθ_pos).mpr ⟨p2.2, hwVb⟩
          have hpow_spec := (ratPow2NegGt_iff θ _ hexp_den).mp hpow
          have hVb_pow := lt_trans hVb_lt hpow_spec.2
          have hsR_nn : 0 ≤ (ratRepToRat s : ℝ) := by
            rw [ratRepLe_iff, h0] at hs_nn
            exact Rat.cast_nonneg.mpr hs_nn
          have hlog_lt := log2_lt_log2 (V_b_pos T b hsR_nn) hVb_pow
          have h2log : log2 ((2 : ℝ) ^ (-((ratRepMul (false, b.1, 1)
              (ratRepAdd (ratRepMul s (ratToRatRep D)) (ratToRatRep r))).2.1 : ℝ) /
              ((ratRepMul (false, b.1, 1)
              (ratRepAdd (ratRepMul s (ratToRatRep D)) (ratToRatRep r))).2.2 : ℝ))) =
              -((ratRepMul (false, b.1, 1)
                (ratRepAdd (ratRepMul s (ratToRatRep D)) (ratToRatRep r))).2.1 : ℝ) /
                ((ratRepMul (false, b.1, 1)
                (ratRepAdd (ratRepMul s (ratToRatRep D)) (ratToRatRep r))).2.2 : ℝ) := by
            unfold log2
            rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
            field_simp [log_two_pos.ne']
          rw [h2log] at hlog_lt
          set exp := ratRepMul (false, b.1, 1)
            (ratRepAdd (ratRepMul s (ratToRatRep D)) (ratToRatRep r))
          have hexp_val : (ratRepToRat exp : ℝ) =
              (b.1 : ℝ) * ((ratRepToRat s : ℝ) * (D : ℝ) + (r : ℝ)) := by
            dsimp [exp]
            rw [ratRepToRat_mul, ratRepToRat_add, ratRepToRat_mul,
              ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
            push_cast
            simp [ratRepToRat]
          have hexp_nnQ : 0 ≤ ratRepToRat exp := by
            dsimp [exp]
            rw [ratRepToRat_mul, ratRepToRat_add, ratRepToRat_mul,
              ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
            have hbQ : (0 : ℚ) ≤ ratRepToRat (false, b.1, 1) := by simp [ratRepToRat]
            exact mul_nonneg hbQ (add_nonneg (mul_nonneg (Rat.cast_nonneg.mp hsR_nn) hD) hr_nn)
          have hexp_le0 : ratRepLe (false, 0, 1) exp = true := by
            rw [ratRepLe_iff, h0]
            exact hexp_nnQ
          have hexp_eqR : (ratRepToRat exp : ℝ) = (exp.2.1 : ℝ) / (exp.2.2 : ℝ) :=
            ratRepToRat_of_nonneg hexp_le0 hexp_den
          have hCb_gt : (r : ℝ) * (b.1 : ℝ) <
              C_b T b (ratRepToRat s) - (ratRepToRat s : ℝ) * (b.1 : ℝ) * (D : ℝ) := by
            unfold C_b
            have h1 : -((exp.2.1 : ℝ) / (exp.2.2 : ℝ)) = -((exp.2.1 : ℝ)) / (exp.2.2 : ℝ) := by ring
            rw [← h1, ← hexp_eqR, hexp_val] at hlog_lt
            linarith
          have hRb_ge : C_b T b (ratRepToRat s) - (ratRepToRat s : ℝ) * (b.1 : ℝ) * (D : ℝ) ≤
              R_b T b D :=
            le_csSup (R_b_set_bddAbove T b hD) ⟨ratRepToRat s, hsR_nn, rfl⟩
          rw [lt_div_iff₀ hb_pos]
          linarith

/-- Language of `(T, b, r)` satisfying `r < R_b(T, b, D) / b`. -/
def RbDivGtSet (D : ℚ) (_hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ T : LossTable, ∃ b : ℕ+, ∃ r : ℚ,
    x = Nat.pair (encodeLossTable T) (Nat.pair b.1 (encodeRat r)) ∧
    (r : ℝ) < R_b T b D / (b.1 : ℝ)

def checkRbDivGtAux (D : RatRep) (p : (ℕ × ℕ) × LossTableData) (rRep : RatRep) : Bool :=
  decide (0 < (Nat.unpair (Nat.unpair p.1.1).2).1) && ratRepCanonical rRep &&
    checkRbDivGt p.2 (Nat.unpair (Nat.unpair p.1.1).2).1 D rRep p.1.2

private lemma primrec_checkRbDivGtAux (D : RatRep) : Primrec₂ (checkRbDivGtAux D) := by
  unfold checkRbDivGtAux Primrec₂
  let Q := ((ℕ × ℕ) × LossTableData) × RatRep
  have rp : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have rd : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have rr : Primrec (fun q : Q => q.2) := Primrec.snd
  have hzero : Primrec (fun _ : Q => 0) := Primrec.const 0
  have hD : Primrec (fun _ : Q => D) := Primrec.const D
  have hb : Primrec (fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.1).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  have hc1 := (PrimrecRel.decide Primrec.nat_lt).comp hzero (hb.comp rp)
  have hc2 := primrec_ratRepCanonical.comp rr
  have hc3 := primrec_checkRbDivGt.comp
    (Primrec.pair (Primrec.pair rd (Primrec.pair (hb.comp rp) (Primrec.pair hD rr)))
      (Primrec.snd.comp rp))
  have hres := Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3
  exact hres.of_eq (fun _ => rfl)

def checkRbDivGtPred (D : RatRep) (x w : ℕ) : Bool :=
  Option.casesOn (decodeLossTableData (Nat.unpair x).1) false fun d =>
    Option.casesOn (decodeRatRep (Nat.unpair (Nat.unpair x).2).2) false fun rRep =>
      checkRbDivGtAux D ((x, w), d) rRep

private lemma primrec_checkRbDivGtPred_some (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (p : ℕ × ℕ) (d : LossTableData) =>
      Option.casesOn (decodeRatRep (Nat.unpair (Nat.unpair p.1).2).2) false fun rRep =>
        checkRbDivGtAux D (p, d) rRep) := by
  unfold Primrec₂
  have hrOpt : Primrec (fun q : (ℕ × ℕ) × LossTableData =>
      decodeRatRep (Nat.unpair (Nat.unpair q.1.1).2).2) :=
    primrec_decodeRatRep.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))))
  have hres := Primrec.option_casesOn hrOpt (Primrec.const false) (primrec_checkRbDivGtAux D)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRbDivGtPred (D : RatRep) :
    Primrec₂ (checkRbDivGtPred D) := by
  unfold checkRbDivGtPred Primrec₂
  have hdOpt : Primrec (fun p : ℕ × ℕ => decodeLossTableData (Nat.unpair p.1).1) :=
    primrec_decodeLossTableData.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have hres := Primrec.option_casesOn hdOpt (Primrec.const false)
    (primrec_checkRbDivGtPred_some D)
  exact hres.of_eq (fun _ => rfl)

theorem R_b_div_gt_in_Sigma01 (D : ℚ) (hD0 : 0 ≤ D) :
    Sigma01 mathlibComputableModel (RbDivGtSet D hD0) := by
  let R_pred : ℕ → ℕ → Bool := checkRbDivGtPred (ratToRatRep D)
  have hR_prim : Primrec₂ R_pred := primrec_checkRbDivGtPred (ratToRatRep D)
  refine ⟨R_pred, primrec_to_compPred2 hR_prim, fun x => ?_⟩
  constructor
  · rintro ⟨T, b, r, rfl, hlt⟩
    obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
    obtain ⟨w, hw⟩ := (R_b_div_gt_iff_exists_checkRbDivGt T hdec b hD0).mp hlt
    refine ⟨w, ?_⟩
    dsimp [R_pred]
    unfold checkRbDivGtPred checkRbDivGtAux
    rw [Nat.unpair_pair, Nat.unpair_pair, hdec, decodeRatRep_encodeRat]
    simp [b.2, ratToRatRep_canonical, hw]
  · rintro ⟨w, hw⟩
    dsimp [R_pred] at hw
    unfold checkRbDivGtPred checkRbDivGtAux at hw
    cases hd : decodeLossTableData (Nat.unpair x).1 with
    | none => simp [hd] at hw
    | some d =>
      cases hr : decodeRatRep (Nat.unpair (Nat.unpair x).2).2 with
      | none => simp [hd, hr] at hw
      | some rRep =>
        rw [hd, hr] at hw
        dsimp only at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        rcases hw with ⟨⟨hb_pos, hr_can⟩, hchk⟩
        obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp _ d hd
        obtain ⟨_, r, hr_eq, hrRep_eq⟩ := (decodeRatRep_some_iff _ rRep).mp hr
        rw [hrRep_eq] at hchk
        let b : ℕ+ := ⟨(Nat.unpair (Nat.unpair x).2).1, hb_pos⟩
        have hx : x = Nat.pair (encodeLossTable T) (Nat.pair b.1 (encodeRat r)) := by
          dsimp [b]
          rw [← hT, ← hr_eq, Nat.pair_unpair, Nat.pair_unpair]
        have hlt := (R_b_div_gt_iff_exists_checkRbDivGt T (by rw [← hT]; exact hd) b hD0).mpr
          ⟨w, hchk⟩
        exact ⟨T, b, r, hx, hlt⟩

/-- Step check at grid point `k` for `checkRbDivLt`. -/
def checkRbDivLtStep (d : LossTableData) (b N_s : ℕ) (Drep rRep δ : RatRep)
    (θL : List RatRep) (wL : List ℕ) (k : ℕ) : Bool :=
  let s_k : RatRep := (false, k, N_s)
  let θ_k := θL.getD k (false, 0, 1)
  let w_k := wL.getD k 0
  let exp_k := ratRepSub
    (ratRepAdd (ratRepMul (false, b, 1) (ratRepMul s_k Drep))
      (ratRepMul (false, b, 1) rRep)) δ
  decide (exp_k.1 = false) && decide (0 < exp_k.2.2) &&
  ratPow2NegLt θ_k exp_k.2.1 exp_k.2.2 &&
  checkVbGt d b s_k θ_k w_k

/-- Body check of `checkRbDivLt` given decoded `(δ, θL)`. -/
def checkRbDivLtBody (d : LossTableData) (b N_s : ℕ) (Drep rRep δ : RatRep)
    (θL : List RatRep) (wL : List ℕ) : Bool :=
  let K_max := d.1 * Drep.2.2 * N_s / Drep.2.1 + 1
  decide (0 < b) &&
  decide (Drep.1 = false) && decide (0 < Drep.2.1) && decide (0 < Drep.2.2) &&
  decide (θL.length = K_max + 1) &&
  decide (wL.length = K_max + 1) &&
  ratRepLt (false, 0, 1) δ &&
  ratRepLt δ (ratRepMul (false, b, 1) rRep) &&
  ratRepLt (ratRepMul (false, b, 1) (ratRepAdd (false, 1, 1) Drep))
    (ratRepMul (false, N_s, 1) δ) &&
  allRange (K_max + 1) (checkRbDivLtStep d b N_s Drep rRep δ θL wL)

/-- Primitive-recursive certificate checker for `R_b(T, b, D) / b < r` (`0 < D`). -/
def checkRbDivLt (d : LossTableData) (b : ℕ) (Drep rRep : RatRep) (w : ℕ) : Bool :=
  if ratRepLe rRep (false, 0, 1) then false
  else
    let p1 := Nat.unpair w
    let N_s := p1.1 + 1
    let p2 := Nat.unpair p1.2
    let δCode := p2.1
    let p3 := Nat.unpair p2.2
    let θCodes := decodeNatList p3.1
    let wL := decodeNatList p3.2
    Option.casesOn (decodeRatRep δCode) false (fun δ =>
      Option.casesOn (decodeRatList θCodes) false (fun θL =>
        checkRbDivLtBody d b N_s Drep rRep δ θL wL))

private lemma primrec_checkRbDivLtStep :
    Primrec (fun p :
      ((LossTableData × ℕ × ℕ) × (RatRep × RatRep × RatRep) × (List RatRep × List ℕ)) × ℕ =>
      checkRbDivLtStep p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1.1 p.1.2.1.2.1 p.1.2.1.2.2
        p.1.2.2.1 p.1.2.2.2 p.2) := by
  unfold checkRbDivLtStep
  let P := ((LossTableData × ℕ × ℕ) × (RatRep × RatRep × RatRep) × (List RatRep × List ℕ)) × ℕ
  have hq1 : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hq2 : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq3 : Primrec (fun p : P => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hk : Primrec (fun p : P => p.2) := Primrec.snd
  have hd : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp hq1
  have hb : Primrec (fun p : P => p.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hq1)
  have hNs : Primrec (fun p : P => p.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hq1)
  have hD : Primrec (fun p : P => p.1.2.1.1) := Primrec.fst.comp hq2
  have hr : Primrec (fun p : P => p.1.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hq2)
  have hδ : Primrec (fun p : P => p.1.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hq2)
  have hθL : Primrec (fun p : P => p.1.2.2.1) := Primrec.fst.comp hq3
  have hwL : Primrec (fun p : P => p.1.2.2.2) := Primrec.snd.comp hq3
  have hsk := Primrec.pair (Primrec.const false) (Primrec.pair hk hNs)
  have hθk := (Primrec.list_getD (false, 0, 1)).comp hθL hk
  have hwk := (Primrec.list_getD 0).comp hwL hk
  have hexpk := primrec_ratRepSub.comp
    (primrec_ratRepAdd.comp
      (primrec_ratRepMul.comp
        (Primrec.pair (Primrec.const false) (Primrec.pair hb (Primrec.const 1)))
        (primrec_ratRepMul.comp hsk hD))
      (primrec_ratRepMul.comp
        (Primrec.pair (Primrec.const false) (Primrec.pair hb (Primrec.const 1))) hr))
    hδ
  have ha1 := (PrimrecRel.decide Primrec.eq).comp (Primrec.fst.comp hexpk) (Primrec.const false)
  have ha2 := (PrimrecRel.decide Primrec.nat_lt).comp
    (Primrec.const 0) (Primrec.snd.comp (Primrec.snd.comp hexpk))
  have ha3 := primrec_ratPow2NegLt.comp (Primrec.pair hθk
    (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hexpk))
      (Primrec.snd.comp (Primrec.snd.comp hexpk))))
  have ha4 := primrec_checkVbGt.comp
    (Primrec.pair (Primrec.pair hd (Primrec.pair hb (Primrec.pair hsk hθk))) hwk)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp ha1 ha2) ha3) ha4

private lemma primrec_checkRbDivLtBody :
    Primrec (fun p :
      (LossTableData × ℕ × ℕ) × (RatRep × RatRep × RatRep) × (List RatRep × List ℕ) =>
      checkRbDivLtBody p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2) := by
  unfold checkRbDivLtBody
  let P := (LossTableData × ℕ × ℕ) × (RatRep × RatRep × RatRep) × (List RatRep × List ℕ)
  have hq1 : Primrec (fun p : P => p.1) := Primrec.fst
  have hq2 : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hq3 : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hd : Primrec (fun p : P => p.1.1) := Primrec.fst.comp hq1
  have hb : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hq1)
  have hNs : Primrec (fun p : P => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hq1)
  have hD : Primrec (fun p : P => p.2.1.1) := Primrec.fst.comp hq2
  have hr : Primrec (fun p : P => p.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hq2)
  have hδ : Primrec (fun p : P => p.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hq2)
  have hθL : Primrec (fun p : P => p.2.2.1) := Primrec.fst.comp hq3
  have hwL : Primrec (fun p : P => p.2.2.2) := Primrec.snd.comp hq3
  have hKmax := Primrec.succ.comp (Primrec.nat_div.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.fst.comp hd)
      (Primrec.snd.comp (Primrec.snd.comp hD))) hNs)
    (Primrec.fst.comp (Primrec.snd.comp hD)))
  have hc1 := (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) hb
  have hc2 := (PrimrecRel.decide Primrec.eq).comp (Primrec.fst.comp hD) (Primrec.const false)
  have hc3 := (PrimrecRel.decide Primrec.nat_lt).comp
    (Primrec.const 0) (Primrec.fst.comp (Primrec.snd.comp hD))
  have hc4 := (PrimrecRel.decide Primrec.nat_lt).comp
    (Primrec.const 0) (Primrec.snd.comp (Primrec.snd.comp hD))
  have hc5 := (PrimrecRel.decide Primrec.eq).comp
    (Primrec.list_length.comp hθL) (Primrec.succ.comp hKmax)
  have hc6 := (PrimrecRel.decide Primrec.eq).comp
    (Primrec.list_length.comp hwL) (Primrec.succ.comp hKmax)
  have hc7 := primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) hδ
  have hbr := primrec_ratRepMul.comp
    (Primrec.pair (Primrec.const false) (Primrec.pair hb (Primrec.const 1))) hr
  have hc8 := primrec_ratRepLt.comp hδ hbr
  have hc9 := primrec_ratRepLt.comp
    (primrec_ratRepMul.comp
      (Primrec.pair (Primrec.const false) (Primrec.pair hb (Primrec.const 1)))
      (primrec_ratRepAdd.comp (Primrec.const (false, 1, 1)) hD))
    (primrec_ratRepMul.comp
      (Primrec.pair (Primrec.const false) (Primrec.pair hNs (Primrec.const 1))) hδ)
  have hc10 := primrec_allRange (Primrec.succ.comp hKmax)
    (Primrec.to₂ primrec_checkRbDivLtStep)
  have hres := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp hc1 hc2) hc3) hc4) hc5) hc6) hc7) hc8) hc9) hc10
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRbDivLt_some2 :
    Primrec₂ (fun (p : ((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep)
        (θL : List RatRep) =>
      checkRbDivLtBody p.1.1.1 p.1.1.2.1 ((Nat.unpair p.1.2).1 + 1)
        p.1.1.2.2.1 p.1.1.2.2.2 p.2 θL
        (decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair p.1.2).2).2).2)) := by
  unfold Primrec₂
  let P := (LossTableData × ℕ × RatRep × RatRep) × ℕ
  let Q := (P × RatRep) × List RatRep
  have qp : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hD : Primrec (fun p : P => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hr : Primrec (fun p : P => p.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hNs : Primrec (fun p : P => (Nat.unpair p.2).1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hwL : Primrec (fun p : P =>
      decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair p.2).2).2).2) :=
    primrec_decodeNatList.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))))
  have hδ : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hθL : Primrec (fun q : Q => q.2) := Primrec.snd
  have hres := primrec_checkRbDivLtBody.comp (Primrec.pair
    (Primrec.pair (hd.comp qp) (Primrec.pair (hb.comp qp) (hNs.comp qp)))
    (Primrec.pair (Primrec.pair (hD.comp qp) (Primrec.pair (hr.comp qp) hδ))
      (Primrec.pair hθL (hwL.comp qp))))
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRbDivLt_some1 :
    Primrec₂ (σ := Bool) (fun (t : (LossTableData × ℕ × RatRep × RatRep) × ℕ) (δ : RatRep) =>
      Option.casesOn (decodeRatList (decodeNatList
        (Nat.unpair (Nat.unpair (Nat.unpair t.2).2).2).1)) false (fun θL =>
          checkRbDivLtBody t.1.1 t.1.2.1 ((Nat.unpair t.2).1 + 1)
            t.1.2.2.1 t.1.2.2.2 δ θL
            (decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair t.2).2).2).2))) := by
  unfold Primrec₂
  let Q := ((LossTableData × ℕ × RatRep × RatRep) × ℕ) × RatRep
  have hθOpt : Primrec (fun q : Q => decodeRatList (decodeNatList
      (Nat.unpair (Nat.unpair (Nat.unpair q.1.2).2).2).1)) :=
    primrec_decodeRatList.comp (primrec_decodeNatList.comp (Primrec.fst.comp
      (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
        (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))))))))
  have hres := Primrec.option_casesOn hθOpt (Primrec.const false) primrec_checkRbDivLt_some2
  exact hres.of_eq (fun _ => rfl)

lemma primrec_checkRbDivLt :
    Primrec (fun t : (LossTableData × ℕ × RatRep × RatRep) × ℕ =>
      checkRbDivLt t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2) := by
  unfold checkRbDivLt
  dsimp only
  let T := (LossTableData × ℕ × RatRep × RatRep) × ℕ
  have hr : Primrec (fun t : T => t.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hδCode : Primrec (fun t : T => (Nat.unpair (Nat.unpair t.2).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have hzRat : Primrec (fun _ : T => (false, 0, 1)) := Primrec.const (false, 0, 1)
  have htrue : Primrec (fun _ : T => true) := Primrec.const true
  have hfalse : Primrec (fun _ : T => false) := Primrec.const false
  have hcond := Primrec.eq.comp (primrec_ratRepLe.comp hr hzRat) htrue
  have h1 := Primrec.option_casesOn (primrec_decodeRatRep.comp hδCode)
    (Primrec.const false) primrec_checkRbDivLt_some1
  have hres := Primrec.ite hcond hfalse h1
  exact hres.of_eq (fun _ => by dsimp only)

lemma R_b_div_lt_iff_exists_checkRbDivLt (T : LossTable) {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d)
    (b : ℕ+) {D r : ℚ} (hD : 0 < D) :
    R_b T b D / (b.1 : ℝ) < (r : ℝ) ↔
      ∃ w : ℕ, checkRbDivLt d b.1 (ratToRatRep D) (ratToRatRep r) w = true := by
  obtain ⟨rs, hdec, _, _⟩ := decodeLossTableData_encodeLossTable T
  rw [hd] at hdec
  simp only [Option.some.injEq] at hdec
  subst hdec
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hD_posR : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD
  have hD_lt : ratRepLt (false, 0, 1) (ratToRatRep D) = true := by
    rw [ratRepLt_iff, ratRepToRat_ratToRatRep]
    simpa [ratRepToRat] using hD
  obtain ⟨hD_s, hD_n, hD_d, hD_eq⟩ := ratRep_pos_parts hD_lt
  by_cases hr_le0 : r ≤ 0
  · have hr_le_true : ratRepLe (ratToRatRep r) (false, 0, 1) = true := by
      rw [ratRepLe_iff, ratRepToRat_ratToRatRep]
      simpa [ratRepToRat] using hr_le0
    constructor
    · intro hlt
      have hRb_nn : 0 ≤ R_b T b D / (b.1 : ℝ) := div_nonneg (R_b_nonneg T b D hD.le) hb_pos.le
      have hrR_le : (r : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hr_le0
      linarith
    · rintro ⟨w, hw⟩
      unfold checkRbDivLt at hw
      simp [hr_le_true] at hw
  · have hr_pos : 0 < r := lt_of_not_ge hr_le0
    have hr_posR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
    have hr_le_false : ratRepLe (ratToRatRep r) (false, 0, 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, ratRepLe_iff, ratRepToRat_ratToRatRep]
      simpa [ratRepToRat] using not_le_of_gt hr_pos
    constructor
    · intro hlt
      rw [div_lt_iff₀ hb_pos] at hlt
      let gap : ℝ := (r : ℝ) * (b.1 : ℝ) - R_b T b D
      have hgap_pos : 0 < gap := sub_pos.mpr hlt
      let bound : ℝ := min (gap / 3) ((b.1 : ℝ) * (r : ℝ) / 2)
      have hbound_pos : 0 < bound := lt_min (by positivity) (by positivity)
      obtain ⟨δ, hδ_can, hδ_posR, hδ_lt⟩ := exists_ratRep_between hbound_pos
      have hδ_posQ : 0 < ratRepToRat δ := Rat.cast_pos.mp hδ_posR
      have hδ_lt_br : (ratRepToRat δ : ℝ) < (b.1 : ℝ) * (r : ℝ) := by
        have := lt_of_lt_of_le hδ_lt (min_le_right _ _)
        linarith
      have hδ_lt_gap : 2 * (ratRepToRat δ : ℝ) < gap := by
        have := lt_of_lt_of_le hδ_lt (min_le_left _ _)
        linarith
      obtain ⟨N_s, hNs_gt⟩ := exists_nat_gt ((b.1 : ℝ) * (1 + (D : ℝ)) / (ratRepToRat δ : ℝ))
      have hNs_posR : (0 : ℝ) < (N_s : ℝ) := by
        have hpos : 0 < (b.1 : ℝ) * (1 + (D : ℝ)) / (ratRepToRat δ : ℝ) := by positivity
        linarith
      have hNs : 0 < N_s := by exact_mod_cast hNs_posR
      let K_max : ℕ := T.X * (ratToRatRep D).2.2 * N_s / (ratToRatRep D).2.1 + 1
      have hθ_ex : ∀ k : ℕ, ∃ θ : RatRep, ratRepCanonical θ = true ∧
          (ratRepToRat θ : ℝ) < V_b T b (((k : ℝ) / (N_s : ℝ))) ∧
          (2 : ℝ) ^ (-((ratRepToRat (ratRepSub
            (ratRepAdd (ratRepMul (false, b.1, 1) (ratRepMul (false, k, N_s) (ratToRatRep D)))
              (ratRepMul (false, b.1, 1) (ratToRatRep r))) δ) : ℝ))) < (ratRepToRat θ : ℝ) := by
        intro k
        let s_k : ℝ := (k : ℝ) / (N_s : ℝ)
        have hs_k_nn : 0 ≤ s_k := div_nonneg (Nat.cast_nonneg _) hNs_posR.le
        have hCb_le : C_b T b s_k - s_k * (b.1 : ℝ) * (D : ℝ) ≤ R_b T b D :=
          le_csSup (R_b_set_bddAbove T b hD.le) ⟨s_k, hs_k_nn, rfl⟩
        have hlt_exp : -(s_k * (b.1 : ℝ) * (D : ℝ) + (b.1 : ℝ) * (r : ℝ) - (ratRepToRat δ : ℝ)) <
            log2 (V_b T b s_k) := by
          unfold C_b at hCb_le
          dsimp [gap] at hδ_lt_gap
          linarith
        have hpow_lt : (2 : ℝ) ^ (-(s_k * (b.1 : ℝ) * (D : ℝ) + (b.1 : ℝ) * (r : ℝ) -
            (ratRepToRat δ : ℝ))) < V_b T b s_k := by
          have hrpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt_exp
          have h2log : (2 : ℝ) ^ log2 (V_b T b s_k) = V_b T b s_k := by
            unfold log2
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
              mul_div_cancel₀ _ log_two_pos.ne', Real.exp_log (V_b_pos T b hs_k_nn)]
          linarith
        have hexp_eq : (ratRepToRat (ratRepSub
            (ratRepAdd (ratRepMul (false, b.1, 1) (ratRepMul (false, k, N_s) (ratToRatRep D)))
              (ratRepMul (false, b.1, 1) (ratToRatRep r))) δ) : ℝ) =
            s_k * (b.1 : ℝ) * (D : ℝ) + (b.1 : ℝ) * (r : ℝ) - (ratRepToRat δ : ℝ) := by
          rw [ratRepToRat_sub, ratRepToRat_add, ratRepToRat_mul, ratRepToRat_mul, ratRepToRat_mul,
            ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
          simp [ratRepToRat, hNs.ne', s_k]
          ring
        rw [hexp_eq]
        obtain ⟨θ, hθ_can, hθ1, hθ2⟩ := exists_ratRep_between hpow_lt
        exact ⟨θ, hθ_can, hθ2, hθ1⟩
      let θ_fn : ℕ → RatRep := fun k => Classical.choose (hθ_ex k)
      have hθ_spec : ∀ k, ratRepCanonical (θ_fn k) = true ∧
          (ratRepToRat (θ_fn k) : ℝ) < V_b T b ((k : ℝ) / (N_s : ℝ)) ∧
          (2 : ℝ) ^ (-((ratRepToRat (ratRepSub
            (ratRepAdd (ratRepMul (false, b.1, 1) (ratRepMul (false, k, N_s) (ratToRatRep D)))
              (ratRepMul (false, b.1, 1) (ratToRatRep r))) δ) : ℝ))) <
            (ratRepToRat (θ_fn k) : ℝ) :=
        fun k => Classical.choose_spec (hθ_ex k)
      have hw_ex : ∀ k : ℕ, ∃ wk : ℕ,
          checkVbGt (T.X, T.Q, T.A, rs) b.1 (false, k, N_s) (θ_fn k) wk = true := by
        intro k
        have hs_eq : (ratRepToRat (false, k, N_s) : ℝ) = (k : ℝ) / (N_s : ℝ) := by
          simp [ratRepToRat, hNs.ne']
        have hs_nn : ratRepLe (false, 0, 1) (false, k, N_s) = true := by
          rw [ratRepLe_iff]
          have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
          have hk : ratRepToRat (false, k, N_s) = (k : ℚ) / (N_s : ℚ) := by
            simp [ratRepToRat, hNs.ne']
          rw [h0, hk]
          exact div_nonneg (Nat.cast_nonneg k : (0 : ℚ) ≤ _) (Nat.cast_nonneg N_s : (0 : ℚ) ≤ _)
        have hθ_posQ : 0 < ratRepToRat (θ_fn k) := by
          have hposR : 0 < (ratRepToRat (θ_fn k) : ℝ) := lt_trans (by positivity) (hθ_spec k).2.2
          exact Rat.cast_pos.mp hposR
        have hlt_Vb : (ratRepToRat (θ_fn k) : ℝ) < V_b T b (ratRepToRat (false, k, N_s)) := by
          rw [hs_eq]
          exact (hθ_spec k).2.1
        exact (V_b_gt_iff_exists_checkVbGt T hd b hs_nn hNs hθ_posQ).mp hlt_Vb
      let w_fn : ℕ → ℕ := fun k => Classical.choose (hw_ex k)
      have hw_spec : ∀ k, checkVbGt (T.X, T.Q, T.A, rs) b.1 (false, k, N_s) (θ_fn k) (w_fn k) =
          true := fun k => Classical.choose_spec (hw_ex k)
      let θL : List RatRep := (List.range (K_max + 1)).map θ_fn
      let wL : List ℕ := (List.range (K_max + 1)).map w_fn
      have hθL_can : ∀ x ∈ θL, ratRepCanonical x = true := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
        exact (hθ_spec k).1
      let θCodes : List ℕ := (θL.map ratRepToRat).map encodeRat
      let w : ℕ := Nat.pair (N_s - 1) (Nat.pair (encodeRat (ratRepToRat δ))
        (Nat.pair (encodeNatList θCodes) (encodeNatList wL)))
      refine ⟨w, ?_⟩
      unfold checkRbDivLt checkRbDivLtBody
      dsimp only
      simp only [hr_le_false, Bool.false_eq_true, ↓reduceIte, w, θCodes, Nat.unpair_pair,
        Nat.sub_add_cancel hNs, decodeRatRep_encodeRat,
        ratToRatRep_ratRepToRat_of_canonical δ hδ_can, decodeNatList_encodeNatList,
        decodeRatList_map_encodeRat_of_canonical θL hθL_can,
        Bool.and_eq_true, decide_eq_true_eq, allRange_iff]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨b.2, hD_s⟩, hD_n⟩, hD_d⟩, by simp [θL, K_max]⟩, by simp [wL, K_max]⟩, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩
      · rw [ratRepLt_iff]
        simpa [ratRepToRat] using hδ_posQ
      · rw [ratRepLt_iff, ratRepToRat_mul, ratRepToRat_ratToRatRep]
        have h1 : (ratRepToRat δ : ℝ) < (ratRepToRat (false, b.1, 1) : ℝ) * (r : ℝ) := by
          simpa [ratRepToRat] using hδ_lt_br
        rw [← Rat.cast_mul] at h1
        exact Rat.cast_lt.mp h1
      · rw [ratRepLt_iff, ratRepToRat_mul, ratRepToRat_add, ratRepToRat_mul,
          ratRepToRat_ratToRatRep]
        refine (Rat.cast_lt (K := ℝ)).mp ?_
        have h1 : (b.1 : ℝ) * (1 + (D : ℝ)) < (N_s : ℝ) * (ratRepToRat δ : ℝ) :=
          (div_lt_iff₀ hδ_posR).mp hNs_gt
        have hb_eq : (ratRepToRat (false, b.1, 1) : ℝ) = (b.1 : ℝ) := by simp [ratRepToRat]
        have h1_eq : (ratRepToRat (false, 1, 1) : ℝ) = 1 := by simp [ratRepToRat]
        have hNs_eq : (ratRepToRat (false, N_s, 1) : ℝ) = (N_s : ℝ) := by simp [ratRepToRat]
        push_cast
        rw [hb_eq, h1_eq, hNs_eq]
        exact h1
      · intro k hk
        have hθk_get : θL.getD k (false, 0, 1) = θ_fn k := by
          dsimp [θL]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
          rfl
        have hwk_get : wL.getD k 0 = w_fn k := by
          dsimp [wL]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
          rfl
        set exp_k := ratRepSub
          (ratRepAdd (ratRepMul (false, b.1, 1) (ratRepMul (false, k, N_s) (ratToRatRep D)))
            (ratRepMul (false, b.1, 1) (ratToRatRep r))) δ
        have hexp_can : ratRepCanonical exp_k = true := by
          dsimp [exp_k]
          unfold ratRepSub
          exact ratRepAdd_canonical _ _
        have hexp_val : (ratRepToRat exp_k : ℝ) =
            ((k : ℝ) / (N_s : ℝ)) * (b.1 : ℝ) * (D : ℝ) + (b.1 : ℝ) * (r : ℝ) -
              (ratRepToRat δ : ℝ) := by
          dsimp [exp_k]
          rw [ratRepToRat_sub, ratRepToRat_add, ratRepToRat_mul, ratRepToRat_mul, ratRepToRat_mul,
            ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
          simp [ratRepToRat, hNs.ne']
          ring
        have hexp_posR : 0 < (ratRepToRat exp_k : ℝ) := by
          rw [hexp_val]
          have hnn : 0 ≤ ((k : ℝ) / (N_s : ℝ)) * (b.1 : ℝ) * (D : ℝ) := by positivity
          linarith
        have hexp_fields := ratRepCanonical_nonneg_fields hexp_can (Rat.cast_pos.mp hexp_posR).le
        have hexp_eqR : (ratRepToRat exp_k : ℝ) = (exp_k.2.1 : ℝ) / (exp_k.2.2 : ℝ) := by
          have hle0 : ratRepLe (false, 0, 1) exp_k = true := by
            rw [ratRepLe_iff]
            simpa [ratRepToRat] using (Rat.cast_pos.mp hexp_posR).le
          exact ratRepToRat_of_nonneg hle0 hexp_fields.2
        unfold checkRbDivLtStep
        rw [hθk_get, hwk_get]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨hexp_fields.1, hexp_fields.2⟩, ?_⟩, hw_spec k⟩
        rw [ratPow2NegLt_iff _ _ hexp_fields.2]
        have hpos_θ : 0 < (ratRepToRat (θ_fn k) : ℝ) := lt_trans (by positivity) (hθ_spec k).2.2
        refine ⟨hpos_θ, ?_⟩
        have hneg_div : -((exp_k.2.1 : ℝ)) / (exp_k.2.2 : ℝ) = -(ratRepToRat exp_k : ℝ) := by
          rw [hexp_eqR]; ring
        rw [hneg_div]
        exact (hθ_spec k).2.2
    · rintro ⟨w, hchk⟩
      unfold checkRbDivLt checkRbDivLtBody at hchk
      dsimp only at hchk
      simp only [hr_le_false, Bool.false_eq_true, ↓reduceIte] at hchk
      set p1 := Nat.unpair w
      set N_s := p1.1 + 1
      set p2 := Nat.unpair p1.2
      set δCode := p2.1
      set p3 := Nat.unpair p2.2
      set θCodes := decodeNatList p3.1
      set wL := decodeNatList p3.2
      set K_max := T.X * (ratToRatRep D).2.2 * N_s / (ratToRatRep D).2.1 + 1
      cases hdδ : decodeRatRep δCode with
      | none => simp [hdδ] at hchk
      | some δ =>
        cases hdθ : decodeRatList θCodes with
        | none => simp [hdδ, hdθ] at hchk
        | some θL =>
          simp only [hdδ, hdθ, Bool.and_eq_true, decide_eq_true_eq, allRange_iff] at hchk
          rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hδ_pos⟩, hδ_lt_br⟩, hNs_δ⟩, hgrid⟩
          have hNs : 0 < N_s := Nat.succ_pos _
          have hNsR : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hNs
          rw [ratRepLt_iff] at hδ_pos hδ_lt_br hNs_δ
          have h0_rat : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
          rw [h0_rat] at hδ_pos
          have hδ_posR : 0 < (ratRepToRat δ : ℝ) := Rat.cast_pos.mpr hδ_pos
          have hδ_lt_brR : (ratRepToRat δ : ℝ) < (b.1 : ℝ) * (r : ℝ) := by
            have h1 := (Rat.cast_lt (K := ℝ)).mpr hδ_lt_br
            rw [ratRepToRat_mul, ratRepToRat_ratToRatRep] at h1
            simpa [ratRepToRat] using h1
          have hNs_δR : (b.1 : ℝ) * (1 + (D : ℝ)) / (N_s : ℝ) < (ratRepToRat δ : ℝ) := by
            have h1 := (Rat.cast_lt (K := ℝ)).mpr hNs_δ
            rw [ratRepToRat_mul, ratRepToRat_add, ratRepToRat_mul,
              ratRepToRat_ratToRatRep] at h1
            have hb_eq : (ratRepToRat (false, b.1, 1) : ℝ) = (b.1 : ℝ) := by simp [ratRepToRat]
            have h1_eq : (ratRepToRat (false, 1, 1) : ℝ) = 1 := by simp [ratRepToRat]
            have hNs_eq : (ratRepToRat (false, N_s, 1) : ℝ) = (N_s : ℝ) := by simp [ratRepToRat]
            push_cast at h1
            rw [hb_eq, h1_eq, hNs_eq] at h1
            rw [div_lt_iff₀ hNsR]
            linarith
          let valGrid : Fin (K_max + 1) → ℝ := fun k =>
            -log2 (ratRepToRat (θL.getD k.1 (false, 0, 1)) : ℝ) -
              ((k.1 : ℝ) / (N_s : ℝ)) * (b.1 : ℝ) * (D : ℝ)
          have hgrid_lt : ∀ k : Fin (K_max + 1),
              valGrid k < (b.1 : ℝ) * (r : ℝ) - (ratRepToRat δ : ℝ) ∧
              C_b T b ((k.1 : ℝ) / (N_s : ℝ)) <
                -log2 (ratRepToRat (θL.getD k.1 (false, 0, 1)) : ℝ) := by
            intro k
            have hk := hgrid k.1 k.2
            unfold checkRbDivLtStep at hk
            dsimp only at hk
            simp only [Bool.and_eq_true] at hk
            rcases hk with ⟨⟨⟨hexp_s_b, hexp_den_b⟩, hpow⟩, hwVb⟩
            have hexp_den : 0 < (ratRepSub
                (ratRepAdd (ratRepMul (false, b.1, 1) (ratRepMul (false, k.1, N_s) (ratToRatRep D)))
                  (ratRepMul (false, b.1, 1) (ratToRatRep r))) δ).2.2 :=
              of_decide_eq_true hexp_den_b
            set exp_k := ratRepSub
              (ratRepAdd (ratRepMul (false, b.1, 1) (ratRepMul (false, k.1, N_s) (ratToRatRep D)))
                (ratRepMul (false, b.1, 1) (ratToRatRep r))) δ
            have hexp_val : (ratRepToRat exp_k : ℝ) =
                ((k.1 : ℝ) / (N_s : ℝ)) * (b.1 : ℝ) * (D : ℝ) + (b.1 : ℝ) * (r : ℝ) -
                  (ratRepToRat δ : ℝ) := by
              dsimp [exp_k]
              rw [ratRepToRat_sub, ratRepToRat_add, ratRepToRat_mul, ratRepToRat_mul,
                ratRepToRat_mul, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
              simp [ratRepToRat, hNs.ne']
              ring
            have hexp_nnQ : 0 ≤ ratRepToRat exp_k := by
              have hposR : 0 < (ratRepToRat exp_k : ℝ) := by
                rw [hexp_val]
                have hnn : 0 ≤ ((k.1 : ℝ) / (N_s : ℝ)) * (b.1 : ℝ) * (D : ℝ) := by positivity
                linarith
              exact (Rat.cast_pos.mp hposR).le
            have hexp_le0 : ratRepLe (false, 0, 1) exp_k = true := by
              rw [ratRepLe_iff, h0_rat]
              exact hexp_nnQ
            have hexp_eqR : (ratRepToRat exp_k : ℝ) = (exp_k.2.1 : ℝ) / (exp_k.2.2 : ℝ) :=
              ratRepToRat_of_nonneg hexp_le0 hexp_den
            have hpow_spec := (ratPow2NegLt_iff _ _ hexp_den).mp hpow
            have hθ_posQ : 0 < ratRepToRat (θL.getD k.1 (false, 0, 1)) :=
              Rat.cast_pos.mp hpow_spec.1
            have hlog_gt : -((exp_k.2.1 : ℝ) / (exp_k.2.2 : ℝ)) <
                log2 (ratRepToRat (θL.getD k.1 (false, 0, 1)) : ℝ) := by
              have h1 := log2_lt_log2 (by positivity) hpow_spec.2
              have h2 : log2 ((2 : ℝ) ^ (-((exp_k.2.1 : ℝ)) / (exp_k.2.2 : ℝ))) =
                  -((exp_k.2.1 : ℝ) / (exp_k.2.2 : ℝ)) := by
                unfold log2
                rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
                field_simp [log_two_pos.ne']
              linarith
            have hs_nn : ratRepLe (false, 0, 1) (false, k.1, N_s) = true := by
              rw [ratRepLe_iff]
              have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
              have hk : ratRepToRat (false, k.1, N_s) = (k.1 : ℚ) / (N_s : ℚ) := by
                simp [ratRepToRat, hNs.ne']
              rw [h0, hk]
              exact div_nonneg
                (Nat.cast_nonneg k.1 : (0 : ℚ) ≤ _) (Nat.cast_nonneg N_s : (0 : ℚ) ≤ _)
            have hVb := (V_b_gt_iff_exists_checkVbGt T hd b hs_nn hNs hθ_posQ).mpr
              ⟨wL.getD k.1 0, hwVb⟩
            have hs_eq : (ratRepToRat (false, k.1, N_s) : ℝ) = (k.1 : ℝ) / (N_s : ℝ) := by
              simp [ratRepToRat, hNs.ne']
            rw [hs_eq] at hVb
            have hC_lt : C_b T b ((k.1 : ℝ) / (N_s : ℝ)) <
                -log2 (ratRepToRat (θL.getD k.1 (false, 0, 1)) : ℝ) := by
              unfold C_b
              have h1 := log2_lt_log2 hpow_spec.1 hVb
              linarith
            refine ⟨?_, hC_lt⟩
            dsimp [valGrid]
            rw [← hexp_eqR, hexp_val] at hlog_gt
            linarith
          let M_grid : ℝ := Finset.univ.sup' (fin_univ_nonempty (Nat.succ_pos K_max)) valGrid
          have hM_lt : M_grid < (b.1 : ℝ) * (r : ℝ) - (ratRepToRat δ : ℝ) := by
            rw [Finset.sup'_lt_iff]
            intro k _
            exact (hgrid_lt k).1
          let B_up : ℝ := max 0 (M_grid + (ratRepToRat δ : ℝ))
          have hB_lt : B_up < (b.1 : ℝ) * (r : ℝ) := by
            refine max_lt (mul_pos hb_pos hr_posR) ?_
            linarith
          have hRb_le : R_b T b D ≤ B_up := by
            refine csSup_le (R_b_set_nonempty T b D) ?_
            rintro v ⟨s, hs, rfl⟩
            by_cases hs_big : (T.X : ℝ) / (D : ℝ) < s
            · have hC := C_b_le T b hs
              have hlogX := log2_nat_le T.X T.hX
              have hmul : (b.1 : ℝ) * (T.X : ℝ) < s * (b.1 : ℝ) * (D : ℝ) := by
                have h1 := (div_lt_iff₀ hD_posR).mp hs_big
                nlinarith
              have hC_lt_0 : C_b T b s - s * (b.1 : ℝ) * (D : ℝ) < 0 := by
                have h2 : (b.1 : ℝ) * log2 (T.X : ℝ) ≤ (b.1 : ℝ) * (T.X : ℝ) :=
                  mul_le_mul_of_nonneg_left hlogX hb_pos.le
                linarith
              exact le_trans hC_lt_0.le (le_max_left _ _)
            · have hs_le_X : s ≤ (T.X : ℝ) / (D : ℝ) := le_of_not_gt hs_big
              let k : ℕ := Nat.floor (s * (N_s : ℝ))
              have hk_lt : k < K_max + 1 := by
                have h1 : (T.X : ℝ) / (D : ℝ) * (N_s : ℝ) < (K_max : ℝ) := by
                  have hD_eqR : (D : ℝ) =
                      ((ratToRatRep D).2.1 : ℝ) / ((ratToRatRep D).2.2 : ℝ) := by
                    calc
                      (D : ℝ) = (ratRepToRat (ratToRatRep D) : ℝ) := by
                        rw [ratRepToRat_ratToRatRep]
                      _ = ((ratToRatRep D).2.1 : ℝ) / ((ratToRatRep D).2.2 : ℝ) := hD_eq
                  rw [hD_eqR]
                  have hdiv_lt : (T.X : ℝ) * ((ratToRatRep D).2.2 : ℝ) * (N_s : ℝ) <
                      (K_max : ℝ) * ((ratToRatRep D).2.1 : ℝ) := by
                    have hnat_lt : T.X * (ratToRatRep D).2.2 * N_s <
                        K_max * (ratToRatRep D).2.1 := by
                      dsimp [K_max]
                      have hdm := Nat.div_add_mod (T.X * (ratToRatRep D).2.2 * N_s)
                        (ratToRatRep D).2.1
                      have hmod_lt := Nat.mod_lt (T.X * (ratToRatRep D).2.2 * N_s) hD_n
                      nlinarith
                    exact_mod_cast hnat_lt
                  have hdnR : (0 : ℝ) < ((ratToRatRep D).2.1 : ℝ) := Nat.cast_pos.mpr hD_n
                  have hddR : (0 : ℝ) < ((ratToRatRep D).2.2 : ℝ) := Nat.cast_pos.mpr hD_d
                  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hdnR]
                  linarith
                have hsN_lt : s * (N_s : ℝ) < (K_max : ℝ) := by
                  have hmul := mul_le_mul_of_nonneg_right hs_le_X hNsR.le
                  linarith
                have hk_lt_K : k < K_max := (Nat.floor_lt (mul_nonneg hs hNsR.le)).mpr hsN_lt
                omega
              have hdiff_s : |s - (k : ℝ) / (N_s : ℝ)| ≤ 1 / (N_s : ℝ) := by
                have hfl1 : (k : ℝ) ≤ s * (N_s : ℝ) := Nat.floor_le (mul_nonneg hs hNsR.le)
                have hfl2 : s * (N_s : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
                rw [abs_sub_le_iff]
                constructor
                · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNsR]
                  linarith
                · rw [sub_le_iff_le_add, div_le_iff₀ hNsR, add_mul, div_mul_cancel₀ _ hNsR.ne']
                  linarith
              have hlip :
                  |C_b T b s - C_b T b ((k : ℝ) / (N_s : ℝ))| ≤
                    (b.1 : ℝ) * |s - (k : ℝ) / (N_s : ℝ)| :=
                C_b_lipschitz T b hs (div_nonneg (Nat.cast_nonneg k) hNsR.le)
              have hval_diff : (C_b T b s - s * (b.1 : ℝ) * (D : ℝ)) -
                  (C_b T b ((k : ℝ) / (N_s : ℝ)) -
                    ((k : ℝ) / (N_s : ℝ)) * (b.1 : ℝ) * (D : ℝ)) < (ratRepToRat δ : ℝ) := by
                have heq : (C_b T b s - s * (b.1 : ℝ) * (D : ℝ)) -
                    (C_b T b ((k : ℝ) / (N_s : ℝ)) -
                      ((k : ℝ) / (N_s : ℝ)) * (b.1 : ℝ) * (D : ℝ)) =
                    (C_b T b s - C_b T b ((k : ℝ) / (N_s : ℝ))) -
                      (s - (k : ℝ) / (N_s : ℝ)) * ((b.1 : ℝ) * (D : ℝ)) := by ring
                rw [heq]
                have h2 : -(s - (k : ℝ) / (N_s : ℝ)) * ((b.1 : ℝ) * (D : ℝ)) ≤
                    |s - (k : ℝ) / (N_s : ℝ)| * ((b.1 : ℝ) * (D : ℝ)) :=
                  mul_le_mul_of_nonneg_right (neg_le_abs _) (mul_nonneg hb_pos.le hD_posR.le)
                have h1 : C_b T b s - C_b T b ((k : ℝ) / (N_s : ℝ)) ≤
                    (b.1 : ℝ) * |s - (k : ℝ) / (N_s : ℝ)| := le_trans (le_abs_self _) hlip
                calc
                  (C_b T b s - C_b T b ((k : ℝ) / (N_s : ℝ))) -
                      (s - (k : ℝ) / (N_s : ℝ)) * ((b.1 : ℝ) * (D : ℝ))
                      ≤ (b.1 : ℝ) * |s - (k : ℝ) / (N_s : ℝ)| +
                          |s - (k : ℝ) / (N_s : ℝ)| * ((b.1 : ℝ) * (D : ℝ)) := by
                        linarith only [h1, h2]
                  _ = |s - (k : ℝ) / (N_s : ℝ)| * ((b.1 : ℝ) * (1 + (D : ℝ))) := by ring
                  _ ≤ (1 / (N_s : ℝ)) * ((b.1 : ℝ) * (1 + (D : ℝ))) :=
                        mul_le_mul_of_nonneg_right hdiff_s
                          (mul_nonneg hb_pos.le (add_nonneg zero_le_one hD_posR.le))
                  _ = (b.1 : ℝ) * (1 + (D : ℝ)) / (N_s : ℝ) := by ring
                  _ < (ratRepToRat δ : ℝ) := hNs_δR
              let kFin : Fin (K_max + 1) := ⟨k, hk_lt⟩
              have hkC := (hgrid_lt kFin).2
              have hval_grid : C_b T b ((k : ℝ) / (N_s : ℝ)) -
                  ((k : ℝ) / (N_s : ℝ)) * (b.1 : ℝ) * (D : ℝ) < valGrid kFin := by
                dsimp [valGrid, kFin]
                linarith only [hkC]
              have hM_ge : valGrid kFin ≤ M_grid :=
                Finset.le_sup' (f := valGrid) (Finset.mem_univ kFin)
              exact le_trans (by
                linarith only [hval_diff, hval_grid, hM_ge] :
                C_b T b s - s * (b.1 : ℝ) * (D : ℝ) ≤ M_grid + (ratRepToRat δ : ℝ))
                (le_max_right _ _)
          rw [div_lt_iff₀ hb_pos, mul_comm]
          exact lt_of_le_of_lt hRb_le hB_lt

/-- Language of `(T, b, r)` satisfying `R_b(T, b, D) / b < r` (`0 < D`). -/
def RbDivLtSet (D : ℚ) (_hD0 : 0 < D) : ℕ → Prop :=
  fun x => ∃ T : LossTable, ∃ b : ℕ+, ∃ r : ℚ,
    x = Nat.pair (encodeLossTable T) (Nat.pair b.1 (encodeRat r)) ∧
    R_b T b D / (b.1 : ℝ) < (r : ℝ)

def checkRbDivLtAux (D : RatRep) (p : (ℕ × ℕ) × LossTableData) (rRep : RatRep) : Bool :=
  decide (0 < (Nat.unpair (Nat.unpair p.1.1).2).1) && ratRepCanonical rRep &&
    checkRbDivLt p.2 (Nat.unpair (Nat.unpair p.1.1).2).1 D rRep p.1.2

private lemma primrec_checkRbDivLtAux (D : RatRep) : Primrec₂ (checkRbDivLtAux D) := by
  unfold checkRbDivLtAux Primrec₂
  have rp : Primrec (fun q : ((ℕ × ℕ) × LossTableData) × RatRep => q.1.1) :=
    Primrec.fst.comp Primrec.fst
  have rd : Primrec (fun q : ((ℕ × ℕ) × LossTableData) × RatRep => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have rr : Primrec (fun q : ((ℕ × ℕ) × LossTableData) × RatRep => q.2) := Primrec.snd
  have hb : Primrec (fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.1).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  have hc1 := (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) (hb.comp rp)
  have hc2 := primrec_ratRepCanonical.comp rr
  have hc3 := primrec_checkRbDivLt.comp (Primrec.pair
    (Primrec.pair rd (Primrec.pair (hb.comp rp) (Primrec.pair (Primrec.const D) rr)))
    (Primrec.snd.comp rp))
  have hres := Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3
  exact hres.of_eq (fun _ => rfl)

def checkRbDivLtPred (D : RatRep) (x w : ℕ) : Bool :=
  Option.casesOn (decodeLossTableData (Nat.unpair x).1) false (fun d =>
    Option.casesOn (decodeRatRep (Nat.unpair (Nat.unpair x).2).2) false (fun rRep =>
      checkRbDivLtAux D ((x, w), d) rRep))

private lemma primrec_checkRbDivLtPred_some (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (p : ℕ × ℕ) (d : LossTableData) =>
      Option.casesOn (decodeRatRep (Nat.unpair (Nat.unpair p.1).2).2) false (fun rRep =>
        checkRbDivLtAux D (p, d) rRep)) := by
  unfold Primrec₂
  have hrOpt : Primrec (fun p : ℕ × ℕ => decodeRatRep (Nat.unpair (Nat.unpair p.1).2).2) :=
    primrec_decodeRatRep.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))
  have hres := Primrec.option_casesOn (hrOpt.comp Primrec.fst) (Primrec.const false)
    (primrec_checkRbDivLtAux D)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRbDivLtPred (D : RatRep) : Primrec₂ (checkRbDivLtPred D) := by
  unfold checkRbDivLtPred Primrec₂
  have hdOpt : Primrec (fun p : ℕ × ℕ => decodeLossTableData (Nat.unpair p.1).1) :=
    primrec_decodeLossTableData.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have hres := Primrec.option_casesOn hdOpt (Primrec.const false) (primrec_checkRbDivLtPred_some D)
  exact hres.of_eq (fun _ => rfl)

theorem R_b_div_lt_in_Sigma01 (D : ℚ) (hD0 : 0 < D) :
    Sigma01 mathlibComputableModel (RbDivLtSet D hD0) := by
  refine ⟨checkRbDivLtPred (ratToRatRep D),
    primrec_to_compPred2 (primrec_checkRbDivLtPred _), fun x => ?_⟩
  constructor
  · rintro ⟨T, b, r, rfl, hlt⟩
    obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
    obtain ⟨w, hw⟩ := (R_b_div_lt_iff_exists_checkRbDivLt T hdec b hD0).mp hlt
    refine ⟨w, ?_⟩
    unfold checkRbDivLtPred checkRbDivLtAux
    rw [Nat.unpair_pair, Nat.unpair_pair, hdec, decodeRatRep_encodeRat]
    simp [b.2, ratToRatRep_canonical, hw]
  · rintro ⟨w, hw⟩
    unfold checkRbDivLtPred checkRbDivLtAux at hw
    cases hd : decodeLossTableData (Nat.unpair x).1 with
    | none => simp [hd] at hw
    | some d =>
      cases hr : decodeRatRep (Nat.unpair (Nat.unpair x).2).2 with
      | none => simp [hd, hr] at hw
      | some rRep =>
        rw [hd, hr] at hw
        dsimp only at hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        rcases hw with ⟨⟨hb_pos, _⟩, hchk⟩
        obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp _ d hd
        obtain ⟨_, r, hr_eq, hrRep_eq⟩ := (decodeRatRep_some_iff _ rRep).mp hr
        rw [hrRep_eq] at hchk
        let b : ℕ+ := ⟨(Nat.unpair (Nat.unpair x).2).1, hb_pos⟩
        have hx : x = Nat.pair (encodeLossTable T) (Nat.pair b.1 (encodeRat r)) := by
          dsimp [b]
          rw [← hT, ← hr_eq, Nat.pair_unpair, Nat.pair_unpair]
        have hlt := (R_b_div_lt_iff_exists_checkRbDivLt T (by rw [← hT]; exact hd) b hD0).mpr
          ⟨w, hchk⟩
        exact ⟨T, b, r, hx, hlt⟩

/-- §8.4 Strict asymptotic advantage `R_J(T, D) < R_C(T, D)`. -/
def StrictAdvantageSet (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ T : LossTable, x = encodeLossTable T ∧ R_J T D hD0 < R_C T D hD0

/-- §8.4 Strict blocklength-`b` advantage `R_J(T, D) < R_b(T, b, D) / b`. -/
def StrictAdvantageBlockSet (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ T : LossTable, ∃ b : ℕ+,
    x = Nat.pair (encodeLossTable T) b.1 ∧ R_J T D hD0 < R_b T b D / (b.1 : ℝ)

def checkStrictAdvBlkAux (D : RatRep) (p : (ℕ × ℕ) × LossTableData) (rRep : RatRep) : Bool :=
  decide (0 < (Nat.unpair p.1.1).2) && ratRepCanonical rRep &&
    checkRatJCover p.2 D rRep (Nat.unpair (Nat.unpair p.1.2).2).1 &&
    checkRbDivGt p.2 (Nat.unpair p.1.1).2 D rRep (Nat.unpair (Nat.unpair p.1.2).2).2

private lemma primrec_checkStrictAdvBlkAux (D : RatRep) :
    Primrec₂ (checkStrictAdvBlkAux D) := by
  unfold checkStrictAdvBlkAux Primrec₂
  have rp : Primrec (fun q : ((ℕ × ℕ) × LossTableData) × RatRep => q.1.1) :=
    Primrec.fst.comp Primrec.fst
  have rd : Primrec (fun q : ((ℕ × ℕ) × LossTableData) × RatRep => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have rr : Primrec (fun q : ((ℕ × ℕ) × LossTableData) × RatRep => q.2) := Primrec.snd
  have hb : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.1).2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hwCov : Primrec (fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.2).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have hwGt : Primrec (fun p : ℕ × ℕ => (Nat.unpair (Nat.unpair p.2).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have hc1 := (PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) (hb.comp rp)
  have hc2 := primrec_ratRepCanonical.comp rr
  have hc3 := primrec_checkRatJCover.comp (Primrec.pair
    (Primrec.pair rd (Primrec.pair (Primrec.const D) rr)) (hwCov.comp rp))
  have hc4 := primrec_checkRbDivGt.comp (Primrec.pair
    (Primrec.pair rd (Primrec.pair (hb.comp rp) (Primrec.pair (Primrec.const D) rr)))
    (hwGt.comp rp))
  have hres := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4
  exact hres.of_eq (fun _ => rfl)

def checkStrictAdvBlkPred (D : RatRep) (x w : ℕ) : Bool :=
  Option.casesOn (decodeLossTableData (Nat.unpair x).1) false (fun d =>
    Option.casesOn (decodeRatRep (Nat.unpair w).1) false (fun rRep =>
      checkStrictAdvBlkAux D ((x, w), d) rRep))

private lemma primrec_checkStrictAdvBlkPred_some (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (p : ℕ × ℕ) (d : LossTableData) =>
      Option.casesOn (decodeRatRep (Nat.unpair p.2).1) false (fun rRep =>
        checkStrictAdvBlkAux D (p, d) rRep)) := by
  unfold Primrec₂
  have hrOpt : Primrec (fun p : ℕ × ℕ => decodeRatRep (Nat.unpair p.2).1) :=
    primrec_decodeRatRep.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hres := Primrec.option_casesOn (hrOpt.comp Primrec.fst) (Primrec.const false)
    (primrec_checkStrictAdvBlkAux D)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkStrictAdvBlkPred (D : RatRep) :
    Primrec₂ (checkStrictAdvBlkPred D) := by
  unfold checkStrictAdvBlkPred Primrec₂
  have hdOpt : Primrec (fun p : ℕ × ℕ => decodeLossTableData (Nat.unpair p.1).1) :=
    primrec_decodeLossTableData.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have hres := Primrec.option_casesOn hdOpt (Primrec.const false)
    (primrec_checkStrictAdvBlkPred_some D)
  exact hres.of_eq (fun _ => rfl)

theorem strict_advantage_in_Sigma01_core (D : ℚ) (hD0 : 0 < D) (hD1 : D ≤ 1) :
    Sigma01 mathlibComputableModel (StrictAdvantageSet D hD0.le) ∧
    Sigma01 mathlibComputableModel (StrictAdvantageBlockSet D hD0.le) := by
  have hblk_spec : ∀ x, StrictAdvantageBlockSet D hD0.le x ↔
      ∃ w, checkStrictAdvBlkPred (ratToRatRep D) x w = true := by
    intro x
    constructor
    · rintro ⟨T, b, rfl, hlt⟩
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
      obtain ⟨wCov, hwCov⟩ := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 r _ hdec).mp hr1
      obtain ⟨wGt, hwGt⟩ := (R_b_div_gt_iff_exists_checkRbDivGt T hdec b hD0.le).mp hr2
      refine ⟨Nat.pair (encodeRat r) (Nat.pair wCov wGt), ?_⟩
      unfold checkStrictAdvBlkPred checkStrictAdvBlkAux
      dsimp only
      simp only [Nat.unpair_pair, hdec, decodeRatRep_encodeRat]
      simp [b.2, ratToRatRep_canonical, hwCov, hwGt]
    · rintro ⟨w, hw⟩
      unfold checkStrictAdvBlkPred checkStrictAdvBlkAux at hw
      cases hd : decodeLossTableData (Nat.unpair x).1 with
      | none => simp [hd] at hw
      | some d =>
        cases hr : decodeRatRep (Nat.unpair w).1 with
        | none => simp [hd, hr] at hw
        | some rRep =>
          rw [hd, hr] at hw
          dsimp only at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          rcases hw with ⟨⟨⟨hb_pos, _⟩, hcov⟩, hgt⟩
          obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp _ d hd
          obtain ⟨_, r, _, hrRep_eq⟩ := (decodeRatRep_some_iff _ rRep).mp hr
          rw [hrRep_eq] at hcov hgt
          let b : ℕ+ := ⟨(Nat.unpair x).2, hb_pos⟩
          have hx : x = Nat.pair (encodeLossTable T) b.1 := by
            dsimp [b]
            rw [← hT, Nat.pair_unpair]
          have hdec_T : decodeLossTableData (encodeLossTable T) = some d := by
            rw [← hT]; exact hd
          have hr1 := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 r d hdec_T).mpr
            ⟨(Nat.unpair (Nat.unpair w).2).1, hcov⟩
          have hr2 := (R_b_div_gt_iff_exists_checkRbDivGt T hdec_T b hD0.le).mpr
            ⟨(Nat.unpair (Nat.unpair w).2).2, hgt⟩
          exact ⟨T, b, hx, lt_trans hr1 hr2⟩
  have hblk_sigma01 : Sigma01 mathlibComputableModel (StrictAdvantageBlockSet D hD0.le) :=
    ⟨checkStrictAdvBlkPred (ratToRatRep D),
      primrec_to_compPred2 (primrec_checkStrictAdvBlkPred _), hblk_spec⟩
  let R_rc : ℕ → ℕ → Bool := fun x w => checkStrictAdvBlkPred (ratToRatRep D) (Nat.pair x 1) w
  have hR_rc_prim : Primrec₂ R_rc :=
    (primrec_checkStrictAdvBlkPred _).comp₂
      (Primrec₂.natPair.comp₂ Primrec₂.left (Primrec₂.const 1)) Primrec₂.right
  have hrc_spec : ∀ x, StrictAdvantageSet D hD0.le x ↔ ∃ w, R_rc x w = true := by
    intro x
    have hiff := hblk_spec (Nat.pair x 1)
    rw [← hiff]
    constructor
    · rintro ⟨T, rfl, hlt⟩
      have hbridge := (operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0.le hD1).2.1
      have hbridge2 := (operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0.le hD1).1
      have h1coe : ((1 : ℕ+).1 : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; exact Nat.cast_one
      refine ⟨T, 1, rfl, ?_⟩
      rw [h1coe, div_one, ← hbridge, ← hbridge2]
      exact hlt
    · rintro ⟨T, b, hpair, hlt⟩
      have hinj := Nat.pair_eq_pair.mp hpair
      have hb1 : b = 1 := PNat.coe_inj.mp hinj.2.symm
      subst hb1
      have hbridge := (operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0.le hD1).2.1
      have hbridge2 := (operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0.le hD1).1
      have h1coe : ((1 : ℕ+).1 : ℝ) = 1 := by change ((1 : ℕ) : ℝ) = 1; exact Nat.cast_one
      refine ⟨T, hinj.1, ?_⟩
      rw [hbridge2, hbridge]
      rw [h1coe, div_one] at hlt
      exact hlt
  exact ⟨⟨R_rc, primrec_to_compPred2 hR_rc_prim, hrc_spec⟩, hblk_sigma01⟩

/-- §20.1 Attaining blocklength predicate `∃ b : ℕ+, R_J(T, D) = R_b(T, b, D) / b`. -/
def AttainingBlockSet (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ T : LossTable, x = encodeLossTable T ∧
    ∃ b : ℕ+, R_J T D hD0 = R_b T b D / (b.1 : ℝ)

def checkAttainBlkAux (D : RatRep) (p : (ℕ × ℕ × ℕ) × LossTableData) (rRep : RatRep) : Bool :=
  !(ratRepCanonical rRep &&
    checkRbDivGt p.2 p.1.2.1 D rRep (Nat.unpair (Nat.unpair p.1.2.2).2).1 &&
    checkRatJCover p.2 D rRep (Nat.unpair (Nat.unpair p.1.2.2).2).2)

private lemma primrec_checkAttainBlkAux (D : RatRep) :
    Primrec₂ (checkAttainBlkAux D) := by
  unfold checkAttainBlkAux Primrec₂
  have rp : Primrec (fun q : ((ℕ × ℕ × ℕ) × LossTableData) × RatRep => q.1.1) :=
    Primrec.fst.comp Primrec.fst
  have rd : Primrec (fun q : ((ℕ × ℕ × ℕ) × LossTableData) × RatRep => q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have rr : Primrec (fun q : ((ℕ × ℕ × ℕ) × LossTableData) × RatRep => q.2) := Primrec.snd
  have hb : Primrec (fun t : ℕ × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hy : Primrec (fun t : ℕ × ℕ × ℕ => t.2.2) := Primrec.snd.comp Primrec.snd
  have hwGt : Primrec (fun t : ℕ × ℕ × ℕ => (Nat.unpair (Nat.unpair t.2.2).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hy)))
  have hwCov : Primrec (fun t : ℕ × ℕ × ℕ => (Nat.unpair (Nat.unpair t.2.2).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hy)))
  have hc1 := primrec_ratRepCanonical.comp rr
  have hc2 := primrec_checkRbDivGt.comp (Primrec.pair
    (Primrec.pair rd (Primrec.pair (hb.comp rp) (Primrec.pair (Primrec.const D) rr)))
    (hwGt.comp rp))
  have hc3 := primrec_checkRatJCover.comp (Primrec.pair
    (Primrec.pair rd (Primrec.pair (Primrec.const D) rr)) (hwCov.comp rp))
  have hres := Primrec.not.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3)
  exact hres.of_eq (fun _ => rfl)

def checkAttainBlkPred (D : RatRep) (x b y : ℕ) : Bool :=
  Option.casesOn (decodeLossTableData x) false (fun d =>
    decide (0 < b) &&
    Option.casesOn (decodeRatRep (Nat.unpair y).1) true (fun rRep =>
      checkAttainBlkAux D ((x, b, y), d) rRep))

private lemma primrec_checkAttainBlkPred_some (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (t : ℕ × ℕ × ℕ) (d : LossTableData) =>
      decide (0 < t.2.1) &&
      Option.casesOn (decodeRatRep (Nat.unpair t.2.2).1) true (fun rRep =>
        checkAttainBlkAux D (t, d) rRep)) := by
  unfold Primrec₂
  have hrOpt : Primrec (fun t : ℕ × ℕ × ℕ => decodeRatRep (Nat.unpair t.2.2).1) :=
    primrec_decodeRatRep.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
  have hb : Primrec (fun t : ℕ × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  have hres := Primrec.and.comp
    ((PrimrecRel.decide Primrec.nat_lt).comp (Primrec.const 0) (hb.comp Primrec.fst))
    (Primrec.option_casesOn (hrOpt.comp Primrec.fst) (Primrec.const true)
      (primrec_checkAttainBlkAux D))
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkAttainBlkPred (D : RatRep) :
    Primrec (fun t : ℕ × ℕ × ℕ => checkAttainBlkPred D t.1 t.2.1 t.2.2) := by
  unfold checkAttainBlkPred
  have hdOpt : Primrec (fun t : ℕ × ℕ × ℕ => decodeLossTableData t.1) :=
    primrec_decodeLossTableData.comp Primrec.fst
  have hres := Primrec.option_casesOn hdOpt (Primrec.const false)
    (primrec_checkAttainBlkPred_some D)
  exact hres.of_eq (fun _ => rfl)

theorem attaining_block_in_Sigma02_core (D : ℚ) (hD0 : 0 < D) (hD1 : D ≤ 1) :
    Sigma02 mathlibComputableModel (AttainingBlockSet D hD0.le) := by
  refine ⟨checkAttainBlkPred (ratToRatRep D),
    (primrec_checkAttainBlkPred _).to_comp, fun x => ?_⟩
  constructor
  · rintro ⟨T, rfl, b, hEq⟩
    obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
    refine ⟨b.1, fun y => ?_⟩
    unfold checkAttainBlkPred checkAttainBlkAux
    rw [hdec]
    dsimp only
    simp only [b.2, decide_true, Bool.true_and]
    cases hr : decodeRatRep (Nat.unpair y).1 with
    | none => rfl
    | some rRep =>
      dsimp only
      rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff]
      by_cases hcan : ratRepCanonical rRep = true
      · by_cases hgt : checkRbDivGt (T.X, T.Q, T.A, rs) b.1 (ratToRatRep D) rRep
            (Nat.unpair (Nat.unpair y).2).1 = true
        · right
          by_contra hcov
          have hcov' : checkRatJCover (T.X, T.Q, T.A, rs) (ratToRatRep D) rRep
              (Nat.unpair (Nat.unpair y).2).2 = true := by
            cases h : checkRatJCover (T.X, T.Q, T.A, rs) (ratToRatRep D) rRep
                (Nat.unpair (Nat.unpair y).2).2 <;> simp_all
          obtain ⟨_, r, _, hrRep_eq⟩ := (decodeRatRep_some_iff _ rRep).mp hr
          rw [hrRep_eq] at hgt hcov'
          have h1 := (R_b_div_gt_iff_exists_checkRbDivGt T hdec b hD0.le).mpr ⟨_, hgt⟩
          have h2 := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 r _ hdec).mpr ⟨_, hcov'⟩
          linarith
        · left; right
          cases h : checkRbDivGt (T.X, T.Q, T.A, rs) b.1 (ratToRatRep D) rRep
              (Nat.unpair (Nat.unpair y).2).1 <;> simp_all
      · left; left
        cases h : ratRepCanonical rRep <;> simp_all
  · rintro ⟨b_nat, hb_all⟩
    have h0 := hb_all 0
    unfold checkAttainBlkPred at h0
    cases hd : decodeLossTableData x with
    | none => simp [hd] at h0
    | some d =>
      rw [hd] at h0
      dsimp only at h0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      have hb_pos : 0 < b_nat := h0.1
      let b : ℕ+ := ⟨b_nat, hb_pos⟩
      obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp x d hd
      have hdec_T : decodeLossTableData (encodeLossTable T) = some d := by rw [← hT]; exact hd
      have hRJ_le : R_J T D hD0.le ≤ R_b T b D / (b.1 : ℝ) := by
        have hinf := (operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0.le hD1).2.2
        rw [hinf]
        refine ciInf_le ⟨0, by
          rintro _ ⟨b', rfl⟩
          exact div_nonneg (R_b_nonneg T b' D hD0.le) (Nat.cast_nonneg _)⟩ b
      have hRb_le : R_b T b D / (b.1 : ℝ) ≤ R_J T D hD0.le := by
        by_contra hnot
        push Not at hnot
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hnot
        obtain ⟨wGt, hwGt⟩ := (R_b_div_gt_iff_exists_checkRbDivGt T hdec_T b hD0.le).mp hr2
        obtain ⟨wCov, hwCov⟩ := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 r d hdec_T).mp hr1
        have hy := hb_all (Nat.pair (encodeRat r) (Nat.pair wGt wCov))
        unfold checkAttainBlkPred checkAttainBlkAux at hy
        dsimp only at hy
        rw [hd, Nat.unpair_pair, Nat.unpair_pair, decodeRatRep_encodeRat] at hy
        dsimp only at hy
        have hb1 : b_nat = b.1 := rfl
        rw [hb1] at hy
        simp only [b.2, decide_true, Bool.true_and, ratToRatRep_canonical, hwGt, hwCov] at hy
        simp at hy
      exact ⟨T, hT, b, le_antisymm hRJ_le hRb_le⟩


private lemma evalStep_unique {e input k₁ k₂ v₁ v₂ : ℕ}
    (h1 : evalStep e input k₁ = some v₁) (h2 : evalStep e input k₂ = some v₂) :
    v₁ = v₂ := by
  unfold evalStep at h1 h2
  have hs1 := Nat.Partrec.Code.evaln_sound h1
  have hs2 := Nat.Partrec.Code.evaln_sound h2
  exact Part.mem_unique hs1 hs2

private lemma exists_evalStep_double (e : ℕ) :
    ∃ e' : ℕ, ∀ k v : ℕ,
      (∃ step : ℕ, evalStep e' k step = some v) ↔
        (∃ step : ℕ, evalStep e (2 * k + 1) step = some v) := by
  let c := Denumerable.ofNat Nat.Partrec.Code e
  have hc : Nat.Partrec c.eval := Nat.Partrec.Code.exists_code.mpr ⟨c, rfl⟩
  have harg : Primrec (fun k : ℕ => 2 * k + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
  have hf : Nat.Partrec (fun k : ℕ => c.eval (2 * k + 1)) :=
    Partrec.nat_iff.mp ((Partrec.nat_iff.mpr hc).comp harg.to_comp)
  obtain ⟨c', hc'⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨Encodable.encode c', fun k v => ?_⟩
  unfold evalStep
  have hof : Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c') = c' :=
    Denumerable.ofNat_encode c'
  rw [hof]
  have hiff1 : (∃ step : ℕ, c'.evaln step k = some v) ↔ v ∈ c'.eval k := by
    constructor
    · rintro ⟨step, hstep⟩
      exact Nat.Partrec.Code.evaln_sound hstep
    · intro hv
      exact Nat.Partrec.Code.evaln_complete.mp hv
  have hiff2 : (∃ step : ℕ, c.evaln step (2 * k + 1) = some v) ↔ v ∈ c.eval (2 * k + 1) := by
    constructor
    · rintro ⟨step, hstep⟩
      exact Nat.Partrec.Code.evaln_sound hstep
    · intro hv
      exact Nat.Partrec.Code.evaln_complete.mp hv
  rw [hiff1, hiff2, hc']

/-- §20.1 Recognition of computable asymptotic rate `R_J`. -/
def ComputableRateSet (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ T : LossTable, x = encodeLossTable T ∧
    ∃ e : ℕ, ∀ k : ℕ, ∃ q : ℚ,
      (∃ step : ℕ, evalStep e k step = some (encodeRat q)) ∧
      |R_J T D hD0 - (q : ℝ)| ≤ 1 / ((k : ℝ) + 1)

/-- §20.1 Recognition of rational asymptotic rate `R_J`. -/
def RationalRateSet (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ T : LossTable, x = encodeLossTable T ∧
    ∃ q : ℚ, R_J T D hD0 = (q : ℝ)

/-- §20.1 Recognition of algebraic asymptotic rate `R_J`. -/
def AlgebraicRateSet (D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ T : LossTable, x = encodeLossTable T ∧ IsAlgebraic ℚ (R_J T D hD0)

/-- Decode natural code into a signed integer `(isNeg : (unpair c).1 = 1, mag : (unpair c).2)`. -/
def natToIntRat (c : ℕ) : RatRep :=
  let p := Nat.unpair c
  (decide (p.1 = 1), p.2, 1)

/-- Encode `z : ℤ` into a natural code matching `natToIntRat`. -/
def intToNatCode (z : ℤ) : ℕ :=
  Nat.pair (if z < 0 then 1 else 0) z.natAbs

lemma ratRepToRat_natToIntRat_intToNatCode (z : ℤ) :
    ratRepToRat (natToIntRat (intToNatCode z)) = (z : ℚ) := by
  unfold natToIntRat intToNatCode
  rw [Nat.unpair_pair]
  by_cases hz : z < 0
  · simp only [hz, ↓reduceIte, decide_true, ratRepToRat, one_ne_zero, Nat.cast_one, div_one]
    have hz_nn : 0 ≤ -z := by omega
    have hnat : (z.natAbs : ℤ) = -z := by rw [← Int.natAbs_neg, Int.natAbs_of_nonneg hz_nn]
    have hq : (z.natAbs : ℚ) = -(z : ℚ) := by rw [← Int.cast_natCast, hnat, Int.cast_neg]
    linarith
  · have hnn : 0 ≤ z := le_of_not_gt hz
    simp only [hz, ↓reduceIte, Nat.zero_ne_add_one, decide_false, Bool.false_eq_true,
      ratRepToRat, one_ne_zero, Nat.cast_one, div_one]
    have hnat : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hnn
    rw [← Int.cast_natCast, hnat]

lemma primrec_natToIntRat : Primrec natToIntRat := by
  unfold natToIntRat
  exact Primrec.pair
    ((PrimrecRel.decide Primrec.eq).comp
      (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
    (Primrec.pair (Primrec.snd.comp Primrec.unpair) (Primrec.const 1))

/-- Polynomial `ℤ[X]` from encoded integer list `cs`. -/
noncomputable def intCodeListToPoly (cs : List ℕ) : Polynomial ℤ :=
  cs.foldr (fun c p => Polynomial.C (ratRepToRat (natToIntRat c)).num + Polynomial.X * p) 0

lemma intCodeListToPoly_cons (c : ℕ) (cs : List ℕ) :
    intCodeListToPoly (c :: cs) =
      Polynomial.C (ratRepToRat (natToIntRat c)).num +
        Polynomial.X * intCodeListToPoly cs := rfl

lemma ratRepToRat_natToIntRat_num (c : ℕ) :
    ((ratRepToRat (natToIntRat c)).num : ℚ) = ratRepToRat (natToIntRat c) := by
  unfold natToIntRat ratRepToRat
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, div_one]
  cases decide ((Nat.unpair c).1 = 1)
  · simp
  · simp only [↓reduceIte]
    have heq : -((Nat.unpair c).2 : ℚ) = (((-((Nat.unpair c).2 : ℤ) : ℤ) : ℚ)) := by
      push_cast; rfl
    rw [heq, Rat.num_intCast]

/-- Evaluate integer-code polynomial at `r : RatRep` via Horner scheme. -/
def evalIntCodePoly (cs : List ℕ) (r : RatRep) : RatRep :=
  cs.foldr (fun c acc => ratRepAdd (natToIntRat c) (ratRepMul r acc)) (false, 0, 1)

lemma primrec_evalIntCodePoly :
    Primrec (fun p : List ℕ × RatRep => evalIntCodePoly p.1 p.2) := by
  unfold evalIntCodePoly
  let step : (List ℕ × RatRep) → ℕ × RatRep → RatRep := fun p ca =>
    ratRepAdd (natToIntRat ca.1) (ratRepMul p.2 ca.2)
  have hstep : Primrec₂ step :=
    Primrec.to₂ (primrec_ratRepAdd.comp
      (primrec_natToIntRat.comp (Primrec.fst.comp Primrec.snd))
      (primrec_ratRepMul.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldr Primrec.fst (Primrec.const (false, 0, 1)) hstep

lemma evalIntCodePoly_spec (cs : List ℕ) (r : RatRep) :
    (ratRepToRat (evalIntCodePoly cs r) : ℝ) =
      Polynomial.aeval (ratRepToRat r : ℝ) (intCodeListToPoly cs) := by
  induction cs with
  | nil => simp [evalIntCodePoly, intCodeListToPoly, ratRepToRat]
  | cons c cs ih =>
    rw [evalIntCodePoly, List.foldr_cons, intCodeListToPoly_cons, ratRepToRat_add,
      ratRepToRat_mul, Rat.cast_add, Rat.cast_mul]
    change (ratRepToRat (natToIntRat c) : ℝ) +
        (ratRepToRat r : ℝ) * (ratRepToRat (evalIntCodePoly cs r) : ℝ) =
      Polynomial.aeval (ratRepToRat r : ℝ)
        (Polynomial.C (ratRepToRat (natToIntRat c)).num +
          Polynomial.X * intCodeListToPoly cs)
    rw [ih, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have hc : ((ratRepToRat (natToIntRat c)).num : ℝ) = (ratRepToRat (natToIntRat c) : ℝ) := by
      exact_mod_cast ratRepToRat_natToIntRat_num c
    simp only [eq_intCast, hc]

/-- Evaluate formal derivative of `intCodeListToPoly cs` at `r : RatRep`. -/
def derivIntCodePoly (cs : List ℕ) (r : RatRep) : RatRep :=
  ratSumRange cs.length (fun j =>
    if 1 ≤ j then
      ratRepMul (ratRepMul (false, j, 1) (natToIntRat (cs.getD j 0))) (ratRepPow r (j - 1))
    else (false, 0, 1))

lemma primrec_derivIntCodePoly :
    Primrec (fun p : List ℕ × RatRep => derivIntCodePoly p.1 p.2) := by
  unfold derivIntCodePoly
  refine primrec_ratSumRange (Primrec.list_length.comp Primrec.fst) (Primrec₂.mk ?_)
  have qp : Primrec (fun u : (List ℕ × RatRep) × ℕ => u.1) := Primrec.fst
  have qj : Primrec (fun u : (List ℕ × RatRep) × ℕ => u.2) := Primrec.snd
  have hcond := Primrec.nat_le.comp (Primrec.const 1) qj
  have hc := primrec_natToIntRat.comp
    ((Primrec.list_getD 0).comp (Primrec.fst.comp qp) qj)
  have hjr := Primrec.pair (Primrec.const false) (Primrec.pair qj (Primrec.const 1))
  have hrp := primrec_ratRepPow.comp (Primrec.snd.comp qp)
    (Primrec.nat_sub.comp qj (Primrec.const 1))
  have hbr := primrec_ratRepMul.comp (primrec_ratRepMul.comp hjr hc) hrp
  exact Primrec.ite hcond hbr (Primrec.const (false, 0, 1))

private lemma intCodeListToPoly_coeff (cs : List ℕ) (j : ℕ) :
    (intCodeListToPoly cs).coeff j =
      if j < cs.length then (ratRepToRat (natToIntRat (cs.getD j 0))).num else 0 := by
  induction cs generalizing j with
  | nil => simp [intCodeListToPoly]
  | cons c cs ih =>
    rw [intCodeListToPoly_cons, Polynomial.coeff_add, Polynomial.coeff_C]
    cases j with
    | zero =>
      simp only [↓reduceIte, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
        add_zero, List.length_cons, Nat.zero_lt_succ, List.getD_cons_zero]
    | succ m =>
      rw [Polynomial.coeff_X_mul]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add,
        List.length_cons, Nat.succ_lt_succ_iff, List.getD_cons_succ]
      exact ih m

lemma derivIntCodePoly_spec (cs : List ℕ) (r : RatRep) :
    (ratRepToRat (derivIntCodePoly cs r) : ℝ) =
      Polynomial.aeval (ratRepToRat r : ℝ) (Polynomial.derivative (intCodeListToPoly cs)) := by
  unfold derivIntCodePoly
  rw [ratRepToRat_ratSumRange]
  push_cast
  have hdeg : (Polynomial.derivative (intCodeListToPoly cs)).natDegree < cs.length ∨
      cs.length = 0 := by
    by_cases h0 : cs.length = 0
    · exact Or.inr h0
    · left
      have hle : (intCodeListToPoly cs).natDegree ≤ cs.length - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn
        rw [intCodeListToPoly_coeff]
        have hge : ¬ n < cs.length := by omega
        simp [hge]
      have hd_le := Polynomial.natDegree_derivative_le (p := intCodeListToPoly cs)
      omega
  have hsum_range : Polynomial.aeval (ratRepToRat r : ℝ)
      (Polynomial.derivative (intCodeListToPoly cs)) =
      ∑ j ∈ Finset.range cs.length,
        ((if 1 ≤ j then (j : ℝ) * (ratRepToRat (natToIntRat (cs.getD j 0)) : ℝ) *
          (ratRepToRat r : ℝ) ^ (j - 1) else 0)) := by
    cases hdeg with
    | inr h0 =>
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero h0
      subst hcs
      simp [intCodeListToPoly]
    | inl hlt =>
      rw [Polynomial.aeval_eq_sum_range' hlt]
      simp only [Algebra.smul_def, eq_intCast]
      rw [Finset.sum_range (fun j => if 1 ≤ j then
        (j : ℝ) * (ratRepToRat (natToIntRat (cs.getD j 0)) : ℝ) *
          (ratRepToRat r : ℝ) ^ (j - 1) else 0)]
      rw [Finset.sum_range (fun i =>
        ((Polynomial.derivative (intCodeListToPoly cs)).coeff i : ℝ) * (ratRepToRat r : ℝ) ^ i)]
      cases hlen : cs.length with
      | zero => omega
      | succ m =>
        have hsum_shift :
            (∑ j : Fin (m + 1), if 1 ≤ j.1 then
                (j.1 : ℝ) * (ratRepToRat (natToIntRat (cs.getD j.1 0)) : ℝ) *
                  (ratRepToRat r : ℝ) ^ (j.1 - 1)
              else 0) =
            ∑ i : Fin m, ((i.1 + 1 : ℕ) : ℝ) *
              (ratRepToRat (natToIntRat (cs.getD (i.1 + 1) 0)) : ℝ) *
              (ratRepToRat r : ℝ) ^ i.1 := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, zero_add,
            Fin.val_succ, Nat.le_add_left 1 _, Nat.add_sub_cancel]
        rw [hsum_shift, Fin.sum_univ_castSucc]
        have heq_coeff : ∀ i : Fin m,
            ((Polynomial.derivative (intCodeListToPoly cs)).coeff i.1 : ℝ) *
              (ratRepToRat r : ℝ) ^ i.1 =
            ((i.1 + 1 : ℕ) : ℝ) * (ratRepToRat (natToIntRat (cs.getD (i.1 + 1) 0)) : ℝ) *
              (ratRepToRat r : ℝ) ^ i.1 := by
          intro i
          rw [Polynomial.coeff_derivative, intCodeListToPoly_coeff]
          have hi_lt : i.1 + 1 < cs.length := by omega
          simp only [hi_lt, ↓reduceIte, Int.cast_mul]
          have hc : ((ratRepToRat (natToIntRat (cs.getD (i.1 + 1) 0))).num : ℝ) =
              (ratRepToRat (natToIntRat (cs.getD (i.1 + 1) 0)) : ℝ) := by
            exact_mod_cast ratRepToRat_natToIntRat_num (cs.getD (i.1 + 1) 0)
          rw [hc]
          push_cast
          ring
        have hlast_zero : ((Polynomial.derivative (intCodeListToPoly cs)).coeff m : ℝ) *
            (ratRepToRat r : ℝ) ^ m = 0 := by
          rw [Polynomial.coeff_derivative, intCodeListToPoly_coeff]
          have hnot : ¬ m + 1 < cs.length := by omega
          simp [hnot]
        rw [Fin.val_last, hlast_zero, add_zero]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Fin.val_castSucc]
        exact heq_coeff i
  rw [hsum_range, Finset.sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : 1 ≤ j.1
  · simp only [hj, ↓reduceIte, ratRepToRat_mul, ratRepToRat_pow, Rat.cast_mul, Rat.cast_pow]
    have h1 : (ratRepToRat (false, j.1, 1) : ℝ) = (j.1 : ℝ) := by simp [ratRepToRat]
    rw [h1]
  · simp [hj, ratRepToRat]

/-- Absolute value of a `RatRep`. -/
def absRatRep (r : RatRep) : RatRep :=
  (false, r.2.1, r.2.2)

lemma primrec_absRatRep : Primrec absRatRep :=
  Primrec.pair (Primrec.const false) Primrec.snd

lemma ratRepToRat_absRatRep (r : RatRep) :
    (ratRepToRat (absRatRep r) : ℝ) = |(ratRepToRat r : ℝ)| := by
  unfold absRatRep ratRepToRat
  by_cases hd : r.2.2 = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte, Bool.false_eq_true]
    cases r.1
    · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_div, Rat.cast_natCast]
      exact (abs_of_nonneg (by positivity)).symm
    · simp only [↓reduceIte, Rat.cast_neg, Rat.cast_div, Rat.cast_natCast, abs_neg]
      exact (abs_of_nonneg (by positivity)).symm

/-- Rational monotonicity-certificate error bound on `[a, b]` for `intCodeListToPoly cs`. -/
def polyMonoErrRat (cs : List ℕ) (a b : RatRep) : RatRep :=
  let absA := absRatRep a
  let absB := absRatRep b
  let M := if ratRepLe absA absB then absB else absA
  let rad := ratRepDiv (ratRepSub b a) (false, 2, 1)
  ratSumRange cs.length (fun j =>
    if 2 ≤ j then
      let c := natToIntRat (cs.getD j 0)
      ratRepMul (false, c.2.1 * j * (j - 1), 1) (ratRepMul (ratRepPow M (j - 2)) rad)
    else (false, 0, 1))

lemma primrec_polyMonoErrRat :
    Primrec (fun p : List ℕ × RatRep × RatRep => polyMonoErrRat p.1 p.2.1 p.2.2) := by
  unfold polyMonoErrRat
  refine primrec_ratSumRange (Primrec.list_length.comp Primrec.fst) (Primrec₂.mk ?_)
  have qp : Primrec (fun u : (List ℕ × RatRep × RatRep) × ℕ => u.1) := Primrec.fst
  have qj : Primrec (fun u : (List ℕ × RatRep × RatRep) × ℕ => u.2) := Primrec.snd
  have qa : Primrec (fun u : (List ℕ × RatRep × RatRep) × ℕ => u.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp qp)
  have qb : Primrec (fun u : (List ℕ × RatRep × RatRep) × ℕ => u.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp qp)
  have hcond := Primrec.nat_le.comp (Primrec.const 2) qj
  have hM := Primrec.ite
    (Primrec.eq.comp
      (primrec_ratRepLe.comp (primrec_absRatRep.comp qa) (primrec_absRatRep.comp qb))
      (Primrec.const true))
    (primrec_absRatRep.comp qb) (primrec_absRatRep.comp qa)
  have hrad := primrec_ratRepDiv.comp (primrec_ratRepSub.comp qb qa) (Primrec.const (false, 2, 1))
  have hc := primrec_natToIntRat.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp qp) qj)
  have hcoeff := Primrec.pair (Primrec.const false) (Primrec.pair
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp hc)) qj)
      (Primrec.nat_sub.comp qj (Primrec.const 1)))
    (Primrec.const 1))
  have hpow := primrec_ratRepPow.comp hM (Primrec.nat_sub.comp qj (Primrec.const 2))
  have hbr := primrec_ratRepMul.comp hcoeff (primrec_ratRepMul.comp hpow hrad)
  exact Primrec.ite hcond hbr (Primrec.const (false, 0, 1))

/-- Decidable certificate that `intCodeListToPoly cs` is strictly increasing on `[a, b]`
    with `P(a) < 0 < P(b)`. -/
def checkStrictIncIntPoly (cs : List ℕ) (a b : RatRep) : Bool :=
  let c := ratRepDiv (ratRepAdd a b) (false, 2, 1)
  ratRepLt a b &&
  ratRepLt (polyMonoErrRat cs a b) (derivIntCodePoly cs c) &&
  ratRepLt (evalIntCodePoly cs a) (false, 0, 1) &&
  ratRepLt (false, 0, 1) (evalIntCodePoly cs b)

lemma primrec_checkStrictIncIntPoly :
    Primrec (fun p : List ℕ × RatRep × RatRep => checkStrictIncIntPoly p.1 p.2.1 p.2.2) := by
  unfold checkStrictIncIntPoly
  have qcs : Primrec (fun p : List ℕ × RatRep × RatRep => p.1) := Primrec.fst
  have qa : Primrec (fun p : List ℕ × RatRep × RatRep => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have qb : Primrec (fun p : List ℕ × RatRep × RatRep => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have qc := primrec_ratRepDiv.comp (primrec_ratRepAdd.comp qa qb) (Primrec.const (false, 2, 1))
  have h1 := primrec_ratRepLt.comp qa qb
  have h2 := primrec_ratRepLt.comp primrec_polyMonoErrRat
    (primrec_derivIntCodePoly.comp (Primrec.pair qcs qc))
  have h3 := primrec_ratRepLt.comp
    (primrec_evalIntCodePoly.comp (Primrec.pair qcs qa)) (Primrec.const (false, 0, 1))
  have h4 := primrec_ratRepLt.comp
    (Primrec.const (false, 0, 1)) (primrec_evalIntCodePoly.comp (Primrec.pair qcs qb))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4

private lemma monomial_center_bound {x y c M rad : ℝ}
    (hxM : |x| ≤ M) (hyM : |y| ≤ M) (hcM : |c| ≤ M)
    (hxr : |x - c| ≤ rad) (hyr : |y - c| ≤ rad) {j : ℕ} (hj : 1 ≤ j) (t : ℕ) (ht : t < j) :
    |y ^ t * x ^ (j - 1 - t) - c ^ (j - 1)| ≤ ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg c) hcM
  have hrad_nn : 0 ≤ rad := le_trans (abs_nonneg _) hxr
  have hpow_bound : ∀ u : ℝ, |u| ≤ M → |u - c| ≤ rad → ∀ k : ℕ,
      |u ^ k - c ^ k| ≤ (k : ℝ) * M ^ (k - 1) * rad := by
    intro u huM hur k
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_sub_pow_eq_sum c u (m + 1), abs_mul, Nat.add_sub_cancel]
      have hsum : |∑ s ∈ Finset.range (m + 1), u ^ s * c ^ (m - s)| ≤
          ((m + 1 : ℕ) : ℝ) * M ^ m := by
        calc
          |∑ s ∈ Finset.range (m + 1), u ^ s * c ^ (m - s)|
              ≤ ∑ s ∈ Finset.range (m + 1), |u ^ s * c ^ (m - s)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _s ∈ Finset.range (m + 1), M ^ m := by
                refine Finset.sum_le_sum (fun s hs => ?_)
                have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
                rw [abs_mul, abs_pow, abs_pow]
                calc
                  |u| ^ s * |c| ^ (m - s) ≤ M ^ s * M ^ (m - s) :=
                    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) huM s)
                      (pow_le_pow_left₀ (abs_nonneg _) hcM (m - s))
                      (pow_nonneg (abs_nonneg _) _) (pow_nonneg hM_nn s)
                  _ = M ^ (s + (m - s)) := (pow_add M s (m - s)).symm
                  _ = M ^ m := by rw [Nat.add_sub_cancel' hsm]
          _ = ((m + 1 : ℕ) : ℝ) * M ^ m := by simp
      calc
        |u - c| * |∑ s ∈ Finset.range (m + 1), u ^ s * c ^ (m - s)|
            ≤ rad * (((m + 1 : ℕ) : ℝ) * M ^ m) :=
              mul_le_mul hur hsum (abs_nonneg _) hrad_nn
        _ = ((m + 1 : ℕ) : ℝ) * M ^ m * rad := by ring
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have ht0 : t = 0 := by omega
    subst ht0
    simp
  · have hsplit : y ^ t * x ^ (j - 1 - t) - c ^ (j - 1) =
        y ^ t * (x ^ (j - 1 - t) - c ^ (j - 1 - t)) +
        c ^ (j - 1 - t) * (y ^ t - c ^ t) := by
      have hpow : c ^ (j - 1) = c ^ (j - 1 - t) * c ^ t := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    rw [hsplit]
    have ht_le : t ≤ j - 1 := by omega
    have hterm1 : |y ^ t * (x ^ (j - 1 - t) - c ^ (j - 1 - t))| ≤
        ((j - 1 - t : ℕ) : ℝ) * M ^ (j - 2) * rad := by
      rw [abs_mul, abs_pow]
      have hb := hpow_bound x hxM hxr (j - 1 - t)
      by_cases hk0 : j - 1 - t = 0
      · simp [hk0]
      · have hpow_eq : M ^ t * M ^ (j - 1 - t - 1) = M ^ (j - 2) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          |y| ^ t * |x ^ (j - 1 - t) - c ^ (j - 1 - t)|
              ≤ M ^ t * (((j - 1 - t : ℕ) : ℝ) * M ^ (j - 1 - t - 1) * rad) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hyM t) hb
                  (abs_nonneg _) (pow_nonneg hM_nn t)
          _ = ((j - 1 - t : ℕ) : ℝ) * (M ^ t * M ^ (j - 1 - t - 1)) * rad := by ring
          _ = ((j - 1 - t : ℕ) : ℝ) * M ^ (j - 2) * rad := by rw [hpow_eq]
    have hterm2 : |c ^ (j - 1 - t) * (y ^ t - c ^ t)| ≤ (t : ℝ) * M ^ (j - 2) * rad := by
      rw [abs_mul, abs_pow]
      have hb := hpow_bound y hyM hyr t
      by_cases ht0 : t = 0
      · simp [ht0]
      · have hpow_eq : M ^ (j - 1 - t) * M ^ (t - 1) = M ^ (j - 2) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          |c| ^ (j - 1 - t) * |y ^ t - c ^ t|
              ≤ M ^ (j - 1 - t) * ((t : ℝ) * M ^ (t - 1) * rad) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hcM (j - 1 - t)) hb
                  (abs_nonneg _) (pow_nonneg hM_nn _)
          _ = (t : ℝ) * (M ^ (j - 1 - t) * M ^ (t - 1)) * rad := by ring
          _ = (t : ℝ) * M ^ (j - 2) * rad := by rw [hpow_eq]
    have hsum_cast : ((j - 1 - t : ℕ) : ℝ) + (t : ℝ) = ((j - 1 : ℕ) : ℝ) := by
      have : j - 1 - t + t = j - 1 := by omega
      exact_mod_cast this
    calc
      |y ^ t * (x ^ (j - 1 - t) - c ^ (j - 1 - t)) + c ^ (j - 1 - t) * (y ^ t - c ^ t)|
          ≤ |y ^ t * (x ^ (j - 1 - t) - c ^ (j - 1 - t))| + |c ^ (j - 1 - t) * (y ^ t - c ^ t)| :=
            abs_add_le _ _
      _ ≤ ((j - 1 - t : ℕ) : ℝ) * M ^ (j - 2) * rad + (t : ℝ) * M ^ (j - 2) * rad :=
            add_le_add hterm1 hterm2
      _ = (((j - 1 - t : ℕ) : ℝ) + (t : ℝ)) * M ^ (j - 2) * rad := by ring
      _ = ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad := by rw [hsum_cast]

lemma checkStrictIncIntPoly_sound (cs : List ℕ) (a b : RatRep)
    (hchk : checkStrictIncIntPoly cs a b = true) :
    intCodeListToPoly cs ≠ 0 ∧
    (ratRepToRat a : ℝ) < (ratRepToRat b : ℝ) ∧
    (Polynomial.aeval (ratRepToRat a : ℝ) (intCodeListToPoly cs) < 0) ∧
    (0 < Polynomial.aeval (ratRepToRat b : ℝ) (intCodeListToPoly cs)) ∧
    ∀ x y : ℝ, (ratRepToRat a : ℝ) ≤ x → x < y → y ≤ (ratRepToRat b : ℝ) →
      Polynomial.aeval x (intCodeListToPoly cs) < Polynomial.aeval y (intCodeListToPoly cs) := by
  unfold checkStrictIncIntPoly at hchk
  simp only [Bool.and_eq_true, ratRepLt_iff] at hchk
  rcases hchk with ⟨⟨⟨hab, herr_lt⟩, hPa_lt⟩, hPb_gt⟩
  have h0_rat : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
  rw [h0_rat] at hPa_lt hPb_gt
  have habR : (ratRepToRat a : ℝ) < (ratRepToRat b : ℝ) := Rat.cast_lt.mpr hab
  have hPaR : Polynomial.aeval (ratRepToRat a : ℝ) (intCodeListToPoly cs) < 0 := by
    rw [← evalIntCodePoly_spec]
    simpa using (Rat.cast_lt (K := ℝ)).mpr hPa_lt
  have hPbR : 0 < Polynomial.aeval (ratRepToRat b : ℝ) (intCodeListToPoly cs) := by
    rw [← evalIntCodePoly_spec]
    simpa using (Rat.cast_lt (K := ℝ)).mpr hPb_gt
  have hPne : intCodeListToPoly cs ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hPaR
    exact lt_irrefl 0 hPaR
  refine ⟨hPne, habR, hPaR, hPbR, ?_⟩
  let cRep := ratRepDiv (ratRepAdd a b) (false, 2, 1)
  have herr_ltR : (ratRepToRat (polyMonoErrRat cs a b) : ℝ) <
      (ratRepToRat (derivIntCodePoly cs cRep) : ℝ) := Rat.cast_lt.mpr herr_lt
  rw [derivIntCodePoly_spec] at herr_ltR
  let aR : ℝ := (ratRepToRat a : ℝ)
  let bR : ℝ := (ratRepToRat b : ℝ)
  let cR : ℝ := (aR + bR) / 2
  have hcRepR : (ratRepToRat cRep : ℝ) = cR := by
    dsimp [cRep, aR, bR, cR]
    rw [ratRepToRat_div, ratRepToRat_add, Rat.cast_div, Rat.cast_add]
    simp [ratRepToRat]
  rw [hcRepR] at herr_ltR
  let rad : ℝ := (bR - aR) / 2
  have hrad_pos : 0 < rad := by dsimp [rad, aR, bR]; linarith
  let M : ℝ := max |aR| |bR|
  have herr_eq : (ratRepToRat (polyMonoErrRat cs a b) : ℝ) =
      ∑ j ∈ Finset.range cs.length, if 2 ≤ j then
        |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
          M ^ (j - 2) * rad else 0 := by
    unfold polyMonoErrRat
    rw [ratRepToRat_ratSumRange]
    push_cast
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : 2 ≤ j.1
    · simp only [hj, ↓reduceIte, ratRepToRat_mul, ratRepToRat_pow, Rat.cast_mul, Rat.cast_pow]
      have hM_eq : (ratRepToRat (if ratRepLe (absRatRep a) (absRatRep b)
          then absRatRep b else absRatRep a) : ℝ) = M := by
        by_cases hle : ratRepLe (absRatRep a) (absRatRep b) = true
        · simp only [hle, ↓reduceIte]
          rw [ratRepLe_iff] at hle
          have hleR : |aR| ≤ |bR| := by
            have h1 : (ratRepToRat (absRatRep a) : ℝ) ≤ (ratRepToRat (absRatRep b) : ℝ) :=
              Rat.cast_le.mpr hle
            rw [ratRepToRat_absRatRep, ratRepToRat_absRatRep] at h1
            exact h1
          dsimp [M]
          rw [ratRepToRat_absRatRep, max_eq_right hleR]
        · have hgtR : |bR| < |aR| := by
            have hnot : ¬ ratRepToRat (absRatRep a) ≤ ratRepToRat (absRatRep b) := by
              intro h1
              exact hle ((ratRepLe_iff _ _).mpr h1)
            have h1 : (ratRepToRat (absRatRep b) : ℝ) < (ratRepToRat (absRatRep a) : ℝ) :=
              Rat.cast_lt.mpr (lt_of_not_ge hnot)
            rw [ratRepToRat_absRatRep, ratRepToRat_absRatRep] at h1
            exact h1
          simp only [hle, Bool.false_eq_true, ↓reduceIte]
          dsimp [M]
          rw [ratRepToRat_absRatRep, max_eq_left hgtR.le]
      have hrad_eq : (ratRepToRat (ratRepDiv (ratRepSub b a) (false, 2, 1)) : ℝ) = rad := by
        rw [ratRepToRat_div, ratRepToRat_sub, Rat.cast_div, Rat.cast_sub]
        simp [ratRepToRat, rad, aR, bR]
      have hc_eq :
          (ratRepToRat (false, (natToIntRat (cs.getD j.1 0)).2.1 * j.1 * (j.1 - 1), 1) : ℝ) =
          |((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ)| * (j.1 : ℝ) *
            ((j.1 - 1 : ℕ) : ℝ) := by
        have habs_c : ((natToIntRat (cs.getD j.1 0)).2.1 : ℝ) =
            |((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ)| := by
          have hnum : ((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ) =
              (ratRepToRat (natToIntRat (cs.getD j.1 0)) : ℝ) := by
            exact_mod_cast ratRepToRat_natToIntRat_num (cs.getD j.1 0)
          rw [hnum, ← ratRepToRat_absRatRep]
          simp [natToIntRat, absRatRep, ratRepToRat]
        have hc1 :
            (ratRepToRat (false, (natToIntRat (cs.getD j.1 0)).2.1 * j.1 * (j.1 - 1), 1) : ℝ) =
            ((natToIntRat (cs.getD j.1 0)).2.1 : ℝ) * (j.1 : ℝ) * ((j.1 - 1 : ℕ) : ℝ) := by
          simp [ratRepToRat]
        rw [hc1, habs_c]
      rw [hM_eq, hrad_eq, hc_eq]
      ring
    · simp [hj, ratRepToRat]
  intro x y hx hyx hy
  have hxM : |x| ≤ M := by
    rw [abs_le]
    have haM : -M ≤ aR := by
      have := le_trans (neg_abs_le aR) (le_refl _)
      have h1 : |aR| ≤ M := le_max_left _ _
      linarith
    have hbM : bR ≤ M := le_trans (le_abs_self bR) (le_max_right _ _)
    constructor <;> linarith
  have hyM : |y| ≤ M := by
    rw [abs_le]
    have haM : -M ≤ aR := by
      have := le_trans (neg_abs_le aR) (le_refl _)
      have h1 : |aR| ≤ M := le_max_left _ _
      linarith
    have hbM : bR ≤ M := le_trans (le_abs_self bR) (le_max_right _ _)
    constructor <;> linarith
  have hcM : |cR| ≤ M := by
    have h1 : |cR| = |(aR + bR) / 2| := rfl
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri : |aR + bR| ≤ max |aR| |bR| + max |aR| |bR| :=
      le_trans (abs_add_le aR bR) (add_le_add (le_max_left |aR| |bR|) (le_max_right |aR| |bR|))
    linarith
  have hxr : |x - cR| ≤ rad := by
    rw [abs_le]
    dsimp [cR, rad]
    constructor <;> linarith
  have hyr : |y - cR| ≤ rad := by
    rw [abs_le]
    dsimp [cR, rad]
    constructor <;> linarith
  have hP_diff :
      Polynomial.aeval y (intCodeListToPoly cs) - Polynomial.aeval x (intCodeListToPoly cs) =
      (y - x) * ∑ j ∈ Finset.range cs.length,
        ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
          ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) := by
    have hdeg_le : (intCodeListToPoly cs).natDegree < cs.length ∨ cs.length = 0 := by
      by_cases h0 : cs.length = 0
      · exact Or.inr h0
      · left
        have hle : (intCodeListToPoly cs).natDegree ≤ cs.length - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro n hn
          rw [intCodeListToPoly_coeff]
          have hnot : ¬ n < cs.length := by omega
          simp [hnot]
        omega
    have haeval : ∀ u : ℝ, Polynomial.aeval u (intCodeListToPoly cs) =
        ∑ j ∈ Finset.range cs.length,
          ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) * u ^ j := by
      intro u
      cases hdeg_le with
      | inr h0 =>
        have hcs : cs = [] := List.eq_nil_of_length_eq_zero h0
        subst hcs
        simp [intCodeListToPoly]
      | inl hlt =>
        rw [Polynomial.aeval_eq_sum_range' hlt]
        simp only [Algebra.smul_def, eq_intCast]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [intCodeListToPoly_coeff]
        have hj' : j < cs.length := Finset.mem_range.mp hj
        simp [hj']
    rw [haeval y, haeval x, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← mul_sub, pow_sub_pow_eq_sum x y j]
    ring
  have hderiv_sum :
      Polynomial.aeval cR (Polynomial.derivative (intCodeListToPoly cs)) =
      ∑ j ∈ Finset.range cs.length,
        ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
          ((j : ℝ) * cR ^ (j - 1)) := by
    have heq : (ratRepToRat (derivIntCodePoly cs cRep) : ℝ) =
        Polynomial.aeval cR (Polynomial.derivative (intCodeListToPoly cs)) := by
      rw [derivIntCodePoly_spec, hcRepR]
    rw [← heq]
    unfold derivIntCodePoly
    rw [ratRepToRat_ratSumRange]
    push_cast
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : 1 ≤ j.1
    · simp only [hj, ↓reduceIte, ratRepToRat_mul, ratRepToRat_pow, Rat.cast_mul, Rat.cast_pow,
        hcRepR]
      have h1 : (ratRepToRat (false, j.1, 1) : ℝ) = (j.1 : ℝ) := by simp [ratRepToRat]
      have hnum : ((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ) =
          (ratRepToRat (natToIntRat (cs.getD j.1 0)) : ℝ) := by
        exact_mod_cast ratRepToRat_natToIntRat_num (cs.getD j.1 0)
      rw [h1, hnum]
      ring
    · have hj0 : j.1 = 0 := by omega
      simp [hj0, ratRepToRat]
  have herr_diff :
      |∑ j ∈ Finset.range cs.length,
        ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
          ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) -
        Polynomial.aeval cR (Polynomial.derivative (intCodeListToPoly cs))| ≤
      (ratRepToRat (polyMonoErrRat cs a b) : ℝ) := by
    rw [hderiv_sum, ← Finset.sum_sub_distrib, herr_eq]
    calc
      |∑ j ∈ Finset.range cs.length,
          (((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
            ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) -
          ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
            ((j : ℝ) * cR ^ (j - 1)))|
          ≤ ∑ j ∈ Finset.range cs.length,
              |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) -
              ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                ((j : ℝ) * cR ^ (j - 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range cs.length, if 2 ≤ j then
              |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| * (j : ℝ) *
                ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad else 0 := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have hfactor :
                ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                  ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) -
                ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                  ((j : ℝ) * cR ^ (j - 1)) =
                ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                  (∑ t ∈ Finset.range j, (y ^ t * x ^ (j - 1 - t) - cR ^ (j - 1))) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
            rw [hfactor, abs_mul]
            by_cases hj0 : j = 0
            · subst hj0; simp
            · by_cases hj1 : j = 1
              · subst hj1; simp
              · have hj2 : 2 ≤ j := by omega
                simp only [hj2, ↓reduceIte]
                have hsum_bd : |∑ t ∈ Finset.range j, (y ^ t * x ^ (j - 1 - t) - cR ^ (j - 1))| ≤
                    (j : ℝ) * ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad := by
                  calc
                    |∑ t ∈ Finset.range j, (y ^ t * x ^ (j - 1 - t) - cR ^ (j - 1))|
                        ≤ ∑ t ∈ Finset.range j, |y ^ t * x ^ (j - 1 - t) - cR ^ (j - 1)| :=
                          Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _t ∈ Finset.range j, ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad :=
                          Finset.sum_le_sum (fun t ht =>
                            monomial_center_bound hxM hyM hcM hxr hyr (by omega) t
                              (Finset.mem_range.mp ht))
                    _ = (j : ℝ) * ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad := by
                          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                          ring
                calc
                  |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| *
                      |∑ t ∈ Finset.range j, (y ^ t * x ^ (j - 1 - t) - cR ^ (j - 1))|
                      ≤ |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| *
                          ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad) :=
                        mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)
                  _ = |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| * (j : ℝ) *
                        ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad := by ring
  have hslope_pos : 0 < ∑ j ∈ Finset.range cs.length,
      ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
        ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) := by
    have := (abs_sub_le_iff.mp herr_diff).2
    linarith
  have hdiff_pos : 0 < Polynomial.aeval y (intCodeListToPoly cs) -
      Polynomial.aeval x (intCodeListToPoly cs) := by
    rw [hP_diff]
    exact mul_pos (sub_pos.mpr hyx) hslope_pos
  linarith

private lemma exists_strictIncIntPoly_of_isAlgebraic {α : ℝ} (hα : IsAlgebraic ℚ α) :
    ∃ cs : List ℕ, ∃ a b : RatRep,
      ratRepCanonical a = true ∧ ratRepCanonical b = true ∧
      (ratRepToRat a : ℝ) < α ∧ α < (ratRepToRat b : ℝ) ∧
      Polynomial.aeval α (intCodeListToPoly cs) = 0 ∧
      checkStrictIncIntPoly cs a b = true := by
  classical
  obtain ⟨q, hq_ne, hq_root⟩ := hα
  let D : ℤ := ∏ i ∈ Finset.range (q.natDegree + 1), ((q.coeff i).den : ℤ)
  have hD_pos : 0 < D := Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (q.coeff i).den_pos)
  let P0 : Polynomial ℤ := ∑ i ∈ Finset.range (q.natDegree + 1),
    Polynomial.C ((q.coeff i).num * (D / (q.coeff i).den)) * Polynomial.X ^ i
  have hP0_map : Polynomial.map (algebraMap ℤ ℚ) P0 = Polynomial.C (D : ℚ) * q := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp [P0]
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : j < q.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Int.cast_mul]
        have hdvd : ((q.coeff j).den : ℤ) ∣ D :=
          Finset.dvd_prod_of_mem (fun i => ((q.coeff i).den : ℤ))
            (Finset.mem_range.mpr hj)
        have hmul_div : ((D / (q.coeff j).den : ℤ) : ℚ) = (D : ℚ) / ((q.coeff j).den : ℚ) := by
          have hdenQ : ((q.coeff j).den : ℚ) ≠ 0 := by exact_mod_cast (q.coeff j).den_nz
          rw [Int.cast_div hdvd hdenQ]
          simp
        rw [hmul_div]
        have hqd : ((q.coeff j).num : ℚ) / ((q.coeff j).den : ℚ) = q.coeff j :=
          Rat.num_div_den (q.coeff j)
        calc
          ((q.coeff j).num : ℚ) * ((D : ℚ) / ((q.coeff j).den : ℚ))
              = (D : ℚ) * (((q.coeff j).num : ℚ) / ((q.coeff j).den : ℚ)) := by ring
          _ = (D : ℚ) * q.coeff j := by rw [hqd]
      · intro i _ hij
        have hji : j ≠ i := fun h => hij h.symm
        simp only [Polynomial.coeff_C_mul_X_pow, hji, ↓reduceIte]
      · intro hj'; exact (hj' (Finset.mem_range.mpr hj)).elim
    · have hj_ge : q.natDegree < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_ge, mul_zero]
      rw [Finset.sum_eq_zero (fun i hi => ?_)]
      · simp
      · have hij : j ≠ i := by
          have := Finset.mem_range.mp hi
          omega
        simp only [Polynomial.coeff_C_mul_X_pow, hij, ↓reduceIte]
  have hP0_ne : P0 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hP0_map
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hc0 : Polynomial.C (D : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hD0
    rcases mul_eq_zero.mp hP0_map.symm with hC | hq0
    · exact hc0 hC
    · exact hq_ne hq0
  have hP0_root : Polynomial.aeval α P0 = 0 := by
    have hmap : Polynomial.aeval α P0 =
        Polynomial.aeval α (Polynomial.map (algebraMap ℤ ℚ) P0) := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [hmap, hP0_map, map_mul, hq_root, mul_zero]
  have hex_deg : ∃ d : ℕ, ∃ P : Polynomial ℤ,
      P ≠ 0 ∧ Polynomial.aeval α P = 0 ∧ P.natDegree = d :=
    ⟨P0.natDegree, P0, hP0_ne, hP0_root, rfl⟩
  let dMin := Nat.find hex_deg
  obtain ⟨P1, hP1_ne, hP1_root, hP1_deg⟩ := Nat.find_spec hex_deg
  have hP1_deg_pos : 1 ≤ P1.natDegree := by
    by_contra h0
    have hdeg0 : P1.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hC, Polynomial.C_ne_zero] at hP1_ne
    rw [hC, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hP1_root
    exact hP1_ne hP1_root
  have hP1'_ne : Polynomial.derivative P1 ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff (P1.natDegree - 1)) h0
    have hcast : ((P1.natDegree - 1 : ℕ) : ℤ) + 1 = (P1.natDegree : ℤ) := by omega
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative,
      Nat.sub_add_cancel hP1_deg_pos, hcast] at hc
    have hnat_ne : (P1.natDegree : ℤ) ≠ 0 := by exact_mod_cast (by omega : P1.natDegree ≠ 0)
    have hlead : P1.coeff P1.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP1_ne
    exact (mul_ne_zero hlead hnat_ne) hc
  have hP1'_root : Polynomial.aeval α (Polynomial.derivative P1) ≠ 0 := by
    intro h0
    have hlt : (Polynomial.derivative P1).natDegree < dMin := by
      dsimp [dMin]
      rw [← hP1_deg]
      exact Polynomial.natDegree_derivative_lt (by omega : P1.natDegree ≠ 0)
    exact Nat.find_min hex_deg hlt ⟨Polynomial.derivative P1, hP1'_ne, h0, rfl⟩
  let sgn : ℤ := if 0 < Polynomial.aeval α (Polynomial.derivative P1) then 1 else -1
  let P : Polynomial ℤ := Polynomial.C sgn * P1
  have hP_root : Polynomial.aeval α P = 0 := by
    dsimp [P]
    rw [map_mul, hP1_root, mul_zero]
  have hP'_pos : 0 < Polynomial.aeval α (Polynomial.derivative P) := by
    have hderiv : Polynomial.derivative P = Polynomial.C sgn * Polynomial.derivative P1 := by
      dsimp [P]
      rw [Polynomial.derivative_C_mul]
    rw [hderiv, map_mul, Polynomial.aeval_C]
    dsimp [sgn]
    split_ifs with hpos
    · simpa using hpos
    · have hneg : Polynomial.aeval α (Polynomial.derivative P1) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) hP1'_root
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_pos]
      exact hneg
  let cs : List ℕ := (List.range (P.natDegree + 1)).map (fun i => intToNatCode (P.coeff i))
  have hcs_eq : intCodeListToPoly cs = P := by
    ext j
    rw [intCodeListToPoly_coeff]
    dsimp [cs]
    rw [List.length_map, List.length_range]
    by_cases hj : j < P.natDegree + 1
    · simp only [hj, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
      simp only [Option.map_some, Option.getD_some]
      have hnum : ((ratRepToRat (natToIntRat (intToNatCode (P.coeff j)))).num : ℤ) =
          P.coeff j := by
        have hq : ratRepToRat (natToIntRat (intToNatCode (P.coeff j))) = (P.coeff j : ℚ) :=
          ratRepToRat_natToIntRat_intToNatCode (P.coeff j)
        rw [hq]
        simp
      exact hnum
    · have hge : P.natDegree < j := by omega
      simp only [hj, ↓reduceIte]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt hge).symm
  let Q_val : ℝ := Polynomial.aeval α (Polynomial.derivative P)
  have hQ_cont : Continuous (fun x : ℝ => Polynomial.aeval x (Polynomial.derivative P)) := by
    have hfun : (fun x : ℝ => Polynomial.aeval x (Polynomial.derivative P)) =
        fun x : ℝ => ∑ i ∈ Finset.range ((Polynomial.derivative P).natDegree + 1),
          (((Polynomial.derivative P).coeff i : ℤ) : ℝ) * x ^ i := by
      funext x
      rw [Polynomial.aeval_eq_sum_range]
      simp only [Algebra.smul_def, eq_intCast]
    rw [hfun]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_pow i))
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp hQ_cont.continuousAt
    (Q_val / 2) (by positivity)
  let M0 : ℝ := |α| + 1
  let L_const : ℝ := ∑ j ∈ Finset.range cs.length, if 2 ≤ j then
    |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| * (j : ℝ) * ((j - 1 : ℕ) : ℝ) *
      M0 ^ (j - 2) else 0
  have hL_nn : 0 ≤ L_const := Finset.sum_nonneg (fun j _ => by
    split_ifs <;> positivity)
  let δ1 : ℝ := min (min δ0 1) (Q_val / (4 * (L_const + 1)))
  have hδ1_pos : 0 < δ1 := lt_min (lt_min hδ0_pos zero_lt_one) (by positivity)
  obtain ⟨a, ha_can, ha_gt, ha_lt⟩ := exists_ratRep_between (show α - δ1 / 2 < α by linarith)
  obtain ⟨b, hb_can, hb_gt, hb_lt⟩ := exists_ratRep_between (show α < α + δ1 / 2 by linarith)
  refine ⟨cs, a, b, ha_can, hb_can, ha_lt, hb_gt, by rw [hcs_eq]; exact hP_root, ?_⟩
  let aR : ℝ := (ratRepToRat a : ℝ)
  let bR : ℝ := (ratRepToRat b : ℝ)
  let cR : ℝ := (aR + bR) / 2
  let rad : ℝ := (bR - aR) / 2
  let M : ℝ := max |aR| |bR|
  have ha_dist : |aR - α| < δ1 / 2 := by rw [abs_sub_lt_iff]; constructor <;> linarith
  have hb_dist : |bR - α| < δ1 / 2 := by rw [abs_sub_lt_iff]; constructor <;> linarith
  have hc_dist : |cR - α| < δ0 := by
    have h1 : |cR - α| = |((aR - α) + (bR - α)) / 2| := by dsimp [cR]; ring_nf
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |(aR - α) + (bR - α)| ≤ |aR - α| + |bR - α| := abs_add_le _ _
    have hδ1_le : δ1 ≤ δ0 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hQ_c : Q_val / 2 < Polynomial.aeval cR (Polynomial.derivative P) := by
    have hd := hδ0 (by simpa [Real.dist_eq] using hc_dist)
    rw [Real.dist_eq] at hd
    have := (abs_sub_lt_iff.mp hd).2
    dsimp [Q_val] at this ⊢
    linarith
  have hrad_lt : rad < δ1 / 2 := by
    dsimp [rad]
    linarith
  have hrad_nn : 0 ≤ rad := by dsimp [rad]; linarith
  have hM_le : M ≤ M0 := by
    have hδ1_le1 : δ1 ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have ha_abs : |aR| ≤ M0 := by
      have htri := abs_sub_le aR α 0
      have h1 : |aR| ≤ |aR - α| + |α| := by simpa using abs_add_le (aR - α) α
      dsimp [M0]
      linarith
    have hb_abs : |bR| ≤ M0 := by
      have h1 : |bR| ≤ |bR - α| + |α| := by simpa using abs_add_le (bR - α) α
      dsimp [M0]
      linarith
    exact max_le ha_abs hb_abs
  have herr_lt_Q : (ratRepToRat (polyMonoErrRat cs a b) : ℝ) <
      Polynomial.aeval cR (Polynomial.derivative P) := by
    have herr_le : (ratRepToRat (polyMonoErrRat cs a b) : ℝ) ≤ L_const * rad := by
      unfold polyMonoErrRat
      rw [ratRepToRat_ratSumRange]
      push_cast
      dsimp [L_const]
      rw [Finset.sum_mul, Finset.sum_range]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hj : 2 ≤ j.1
      · simp only [hj, ↓reduceIte, ratRepToRat_mul, ratRepToRat_pow, Rat.cast_mul, Rat.cast_pow]
        have hM_eq : (ratRepToRat (if ratRepLe (absRatRep a) (absRatRep b)
            then absRatRep b else absRatRep a) : ℝ) = M := by
          by_cases hle : ratRepLe (absRatRep a) (absRatRep b) = true
          · simp only [hle, ↓reduceIte]
            rw [ratRepLe_iff] at hle
            have hleR : |aR| ≤ |bR| := by
              have h1 : (ratRepToRat (absRatRep a) : ℝ) ≤ (ratRepToRat (absRatRep b) : ℝ) :=
                Rat.cast_le.mpr hle
              rw [ratRepToRat_absRatRep, ratRepToRat_absRatRep] at h1
              exact h1
            rw [ratRepToRat_absRatRep]
            exact (max_eq_right hleR).symm
          · have hgtR : |bR| < |aR| := by
              have hnot : ¬ ratRepToRat (absRatRep a) ≤ ratRepToRat (absRatRep b) := by
                intro h1; exact hle ((ratRepLe_iff _ _).mpr h1)
              have h1 : (ratRepToRat (absRatRep b) : ℝ) < (ratRepToRat (absRatRep a) : ℝ) :=
                Rat.cast_lt.mpr (lt_of_not_ge hnot)
              rw [ratRepToRat_absRatRep, ratRepToRat_absRatRep] at h1
              exact h1
            simp only [hle, Bool.false_eq_true, ↓reduceIte]
            rw [ratRepToRat_absRatRep]
            exact (max_eq_left hgtR.le).symm
        have hrad_eq : (ratRepToRat (ratRepDiv (ratRepSub b a) (false, 2, 1)) : ℝ) = rad := by
          rw [ratRepToRat_div, ratRepToRat_sub, Rat.cast_div, Rat.cast_sub]
          simp [ratRepToRat, rad, aR, bR]
        have hc_eq :
            (ratRepToRat (false, (natToIntRat (cs.getD j.1 0)).2.1 * j.1 * (j.1 - 1), 1) : ℝ) =
            |((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ)| * (j.1 : ℝ) *
              ((j.1 - 1 : ℕ) : ℝ) := by
          have habs_c : ((natToIntRat (cs.getD j.1 0)).2.1 : ℝ) =
              |((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ)| := by
            have hnum : ((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ) =
                (ratRepToRat (natToIntRat (cs.getD j.1 0)) : ℝ) := by
              exact_mod_cast ratRepToRat_natToIntRat_num (cs.getD j.1 0)
            rw [hnum, ← ratRepToRat_absRatRep]
            simp [natToIntRat, absRatRep, ratRepToRat]
          have hc1 :
              (ratRepToRat (false, (natToIntRat (cs.getD j.1 0)).2.1 * j.1 *
                (j.1 - 1), 1) : ℝ) =
              ((natToIntRat (cs.getD j.1 0)).2.1 : ℝ) * (j.1 : ℝ) * ((j.1 - 1 : ℕ) : ℝ) := by
            simp [ratRepToRat]
          rw [hc1, habs_c]
        rw [hM_eq, hrad_eq, hc_eq]
        have hM_nn : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
        have hpow_le : M ^ (j.1 - 2) ≤ M0 ^ (j.1 - 2) := pow_le_pow_left₀ hM_nn hM_le _
        have hmul_le : |((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ)| * (j.1 : ℝ) *
            ((j.1 - 1 : ℕ) : ℝ) * (M ^ (j.1 - 2) * rad) ≤
            |((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ)| * (j.1 : ℝ) *
              ((j.1 - 1 : ℕ) : ℝ) * (M0 ^ (j.1 - 2) * rad) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hrad_nn) ?_
          positivity
        linarith
      · simp [hj, ratRepToRat]
    have hL_rad : L_const * rad < Q_val / 2 := by
      have hδ1_le : δ1 ≤ Q_val / (4 * (L_const + 1)) := min_le_right _ _
      have hrad_le : rad ≤ Q_val / (4 * (L_const + 1)) := le_trans hrad_lt.le (by linarith)
      have hL_lt : L_const < L_const + 1 := by linarith
      calc
        L_const * rad ≤ L_const * (Q_val / (4 * (L_const + 1))) :=
          mul_le_mul_of_nonneg_left hrad_le hL_nn
        _ ≤ (L_const + 1) * (Q_val / (4 * (L_const + 1))) :=
          mul_le_mul_of_nonneg_right hL_lt.le (by positivity)
        _ = Q_val / 4 := by
          have hne : L_const + 1 ≠ 0 := by positivity
          rw [mul_div_assoc', mul_comm (L_const + 1) Q_val, mul_comm 4 (L_const + 1),
            ← div_div, mul_div_cancel_right₀ _ hne]
        _ < Q_val / 2 := by linarith
    linarith
  have hcRep_mono : checkStrictIncIntPoly cs a b = true := by
    let cRep := ratRepDiv (ratRepAdd a b) (false, 2, 1)
    have hcRep_eq : (ratRepToRat cRep : ℝ) = cR := by
      dsimp [cRep, aR, bR, cR]
      rw [ratRepToRat_div, ratRepToRat_add, Rat.cast_div, Rat.cast_add]
      simp [ratRepToRat]
    have herr_ltR : ratRepToRat (polyMonoErrRat cs a b) <
        ratRepToRat (derivIntCodePoly cs cRep) := by
      refine (Rat.cast_lt (K := ℝ)).mp ?_
      rw [derivIntCodePoly_spec, hcRep_eq, hcs_eq]
      exact herr_lt_Q
    have hderiv_pos : ∀ x y : ℝ, aR ≤ x → x < y → y ≤ bR →
        Polynomial.aeval x P < Polynomial.aeval y P := by
      intro x y hx hyx hy
      have hxM : |x| ≤ M := by
        rw [abs_le]
        have haM : -M ≤ aR := by
          have := neg_abs_le aR; have h1 : |aR| ≤ M := le_max_left _ _; linarith
        have hbM : bR ≤ M := le_trans (le_abs_self bR) (le_max_right _ _)
        constructor <;> linarith
      have hyM : |y| ≤ M := by
        rw [abs_le]
        have haM : -M ≤ aR := by
          have := neg_abs_le aR; have h1 : |aR| ≤ M := le_max_left _ _; linarith
        have hbM : bR ≤ M := le_trans (le_abs_self bR) (le_max_right _ _)
        constructor <;> linarith
      have hcM : |cR| ≤ M := by
        have h1 : |cR| = |(aR + bR) / 2| := rfl
        rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri : |aR + bR| ≤ max |aR| |bR| + max |aR| |bR| :=
      le_trans (abs_add_le aR bR) (add_le_add (le_max_left |aR| |bR|) (le_max_right |aR| |bR|))
        linarith
      have hxr : |x - cR| ≤ rad := by
        rw [abs_le]; dsimp [cR, rad]; constructor <;> linarith
      have hyr : |y - cR| ≤ rad := by
        rw [abs_le]; dsimp [cR, rad]; constructor <;> linarith
      have hdeg_le : P.natDegree < cs.length ∨ cs.length = 0 := by
        by_cases h0 : cs.length = 0
        · exact Or.inr h0
        · left
          have hle : (intCodeListToPoly cs).natDegree ≤ cs.length - 1 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro n hn
            rw [intCodeListToPoly_coeff]
            have hnot : ¬ n < cs.length := by omega
            simp [hnot]
          rw [hcs_eq] at hle
          omega
      have hP_diff : Polynomial.aeval y P - Polynomial.aeval x P =
          (y - x) * ∑ j ∈ Finset.range cs.length,
            ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
              ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) := by
        have haeval : ∀ u : ℝ, Polynomial.aeval u P =
            ∑ j ∈ Finset.range cs.length,
              ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) * u ^ j := by
          intro u
          cases hdeg_le with
          | inr h0 =>
            have hcs : cs = [] := List.eq_nil_of_length_eq_zero h0
            have hP0 : P = 0 := by rw [← hcs_eq, hcs, intCodeListToPoly]; rfl
            rw [hP0, hcs]
            simp
          | inl hlt =>
            rw [Polynomial.aeval_eq_sum_range' hlt]
            simp only [Algebra.smul_def, eq_intCast]
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [← hcs_eq, intCodeListToPoly_coeff]
            simp [Finset.mem_range.mp hj]
        rw [haeval y, haeval x, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← mul_sub, pow_sub_pow_eq_sum x y j]
        ring
      have hderiv_sum : Polynomial.aeval cR (Polynomial.derivative P) =
          ∑ j ∈ Finset.range cs.length,
            ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
              ((j : ℝ) * cR ^ (j - 1)) := by
        have heq : (ratRepToRat (derivIntCodePoly cs cRep) : ℝ) =
            Polynomial.aeval cR (Polynomial.derivative P) := by
          rw [derivIntCodePoly_spec, hcRep_eq, hcs_eq]
        rw [← heq]
        unfold derivIntCodePoly
        rw [ratRepToRat_ratSumRange]
        push_cast
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hj : 1 ≤ j.1
        · simp only [hj, ↓reduceIte, ratRepToRat_mul, ratRepToRat_pow, Rat.cast_mul, Rat.cast_pow,
            hcRep_eq]
          have h1 : (ratRepToRat (false, j.1, 1) : ℝ) = (j.1 : ℝ) := by simp [ratRepToRat]
          have hnum : ((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ) =
              (ratRepToRat (natToIntRat (cs.getD j.1 0)) : ℝ) := by
            exact_mod_cast ratRepToRat_natToIntRat_num (cs.getD j.1 0)
          rw [h1, hnum]
          ring
        · have hj0 : j.1 = 0 := by omega
          simp [hj0, ratRepToRat]
      have herr_eq : (ratRepToRat (polyMonoErrRat cs a b) : ℝ) =
          ∑ j ∈ Finset.range cs.length, if 2 ≤ j then
            |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| * (j : ℝ) *
              ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad else 0 := by
        unfold polyMonoErrRat
        rw [ratRepToRat_ratSumRange]
        push_cast
        rw [Finset.sum_range]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hj : 2 ≤ j.1
        · simp only [hj, ↓reduceIte, ratRepToRat_mul, ratRepToRat_pow, Rat.cast_mul, Rat.cast_pow]
          have hM_eq : (ratRepToRat (if ratRepLe (absRatRep a) (absRatRep b)
              then absRatRep b else absRatRep a) : ℝ) = M := by
            by_cases hle : ratRepLe (absRatRep a) (absRatRep b) = true
            · simp only [hle, ↓reduceIte]
              rw [ratRepLe_iff] at hle
              have hleR : |aR| ≤ |bR| := by
                have h1 : (ratRepToRat (absRatRep a) : ℝ) ≤ (ratRepToRat (absRatRep b) : ℝ) :=
                  Rat.cast_le.mpr hle
                rw [ratRepToRat_absRatRep, ratRepToRat_absRatRep] at h1
                exact h1
              rw [ratRepToRat_absRatRep]
              exact (max_eq_right hleR).symm
            · have hgtR : |bR| < |aR| := by
                have hnot : ¬ ratRepToRat (absRatRep a) ≤ ratRepToRat (absRatRep b) := by
                  intro h1; exact hle ((ratRepLe_iff _ _).mpr h1)
                have h1 : (ratRepToRat (absRatRep b) : ℝ) < (ratRepToRat (absRatRep a) : ℝ) :=
                  Rat.cast_lt.mpr (lt_of_not_ge hnot)
                rw [ratRepToRat_absRatRep, ratRepToRat_absRatRep] at h1
                exact h1
              simp only [hle, Bool.false_eq_true, ↓reduceIte]
              rw [ratRepToRat_absRatRep]
              exact (max_eq_left hgtR.le).symm
          have hrad_eq : (ratRepToRat (ratRepDiv (ratRepSub b a) (false, 2, 1)) : ℝ) = rad := by
            rw [ratRepToRat_div, ratRepToRat_sub, Rat.cast_div, Rat.cast_sub]
            simp [ratRepToRat, rad, aR, bR]
          have hc_eq : (ratRepToRat (false, (natToIntRat (cs.getD j.1 0)).2.1 * j.1 *
              (j.1 - 1), 1) : ℝ) =
              |((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ)| * (j.1 : ℝ) *
                ((j.1 - 1 : ℕ) : ℝ) := by
            have habs_c : ((natToIntRat (cs.getD j.1 0)).2.1 : ℝ) =
                |((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ)| := by
              have hnum : ((ratRepToRat (natToIntRat (cs.getD j.1 0))).num : ℝ) =
                  (ratRepToRat (natToIntRat (cs.getD j.1 0)) : ℝ) := by
                exact_mod_cast ratRepToRat_natToIntRat_num (cs.getD j.1 0)
              rw [hnum, ← ratRepToRat_absRatRep]
              simp [natToIntRat, absRatRep, ratRepToRat]
            have hc1 :
                (ratRepToRat (false, (natToIntRat (cs.getD j.1 0)).2.1 * j.1 *
                  (j.1 - 1), 1) : ℝ) =
                ((natToIntRat (cs.getD j.1 0)).2.1 : ℝ) * (j.1 : ℝ) * ((j.1 - 1 : ℕ) : ℝ) := by
              simp [ratRepToRat]
            rw [hc1, habs_c]
          rw [hM_eq, hrad_eq, hc_eq]
          ring
        · simp [hj, ratRepToRat]
      have herr_diff :
          |∑ j ∈ Finset.range cs.length,
            ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
              ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) -
            Polynomial.aeval cR (Polynomial.derivative P)| ≤
          (ratRepToRat (polyMonoErrRat cs a b) : ℝ) := by
        rw [hderiv_sum, ← Finset.sum_sub_distrib, herr_eq]
        calc
          |∑ j ∈ Finset.range cs.length,
              (((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) -
              ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                ((j : ℝ) * cR ^ (j - 1)))|
              ≤ ∑ j ∈ Finset.range cs.length,
                  |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                    ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) -
                  ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                    ((j : ℝ) * cR ^ (j - 1))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range cs.length, if 2 ≤ j then
                  |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| * (j : ℝ) *
                    ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad else 0 := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                have hfactor :
                    ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                      ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) -
                    ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                      ((j : ℝ) * cR ^ (j - 1)) =
                    ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
                      (∑ t ∈ Finset.range j, (y ^ t * x ^ (j - 1 - t) - cR ^ (j - 1))) := by
                  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  ring
                rw [hfactor, abs_mul]
                by_cases hj0 : j = 0
                · subst hj0; simp
                · by_cases hj1 : j = 1
                  · subst hj1; simp
                  · have hj2 : 2 ≤ j := by omega
                    simp only [hj2, ↓reduceIte]
                    have hsum_bd :
                        |∑ t ∈ Finset.range j, (y ^ t * x ^ (j - 1 - t) - cR ^ (j - 1))| ≤
                          (j : ℝ) * ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad := by
                      calc
                        |∑ t ∈ Finset.range j, (y ^ t * x ^ (j - 1 - t) - cR ^ (j - 1))|
                            ≤ ∑ t ∈ Finset.range j, |y ^ t * x ^ (j - 1 - t) - cR ^ (j - 1)| :=
                              Finset.abs_sum_le_sum_abs _ _
                        _ ≤ ∑ _t ∈ Finset.range j, ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad :=
                              Finset.sum_le_sum (fun t ht =>
                                monomial_center_bound hxM hyM hcM hxr hyr (by omega) t
                                  (Finset.mem_range.mp ht))
                        _ = (j : ℝ) * ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad := by
                              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
                    calc
                      |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| *
                          |∑ t ∈ Finset.range j, (y ^ t * x ^ (j - 1 - t) - cR ^ (j - 1))|
                          ≤ |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| *
                              ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad) :=
                            mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)
                      _ = |((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ)| * (j : ℝ) *
                            ((j - 1 : ℕ) : ℝ) * M ^ (j - 2) * rad := by ring
      have hslope_pos : 0 < ∑ j ∈ Finset.range cs.length,
          ((ratRepToRat (natToIntRat (cs.getD j 0))).num : ℝ) *
            ∑ t ∈ Finset.range j, y ^ t * x ^ (j - 1 - t) := by
        have := (abs_sub_le_iff.mp herr_diff).2
        linarith
      have hdiff_pos : 0 < Polynomial.aeval y P - Polynomial.aeval x P := by
        rw [hP_diff]
        exact mul_pos (sub_pos.mpr hyx) hslope_pos
      linarith
    have hPa_lt : ratRepToRat (evalIntCodePoly cs a) < ratRepToRat (false, 0, 1) := by
      refine (Rat.cast_lt (K := ℝ)).mp ?_
      rw [evalIntCodePoly_spec, hcs_eq]
      have hlt := hderiv_pos aR α le_rfl ha_lt hb_gt.le
      rw [hP_root] at hlt
      have h0 : (ratRepToRat (false, 0, 1) : ℝ) = 0 := by simp [ratRepToRat]
      rw [h0]
      exact hlt
    have hPb_gt : ratRepToRat (false, 0, 1) < ratRepToRat (evalIntCodePoly cs b) := by
      refine (Rat.cast_lt (K := ℝ)).mp ?_
      rw [evalIntCodePoly_spec, hcs_eq]
      have hlt := hderiv_pos α bR ha_lt.le hb_gt le_rfl
      rw [hP_root] at hlt
      have h0 : (ratRepToRat (false, 0, 1) : ℝ) = 0 := by simp [ratRepToRat]
      rw [h0]
      exact hlt
    unfold checkStrictIncIntPoly
    simp only [Bool.and_eq_true, ratRepLt_iff]
    exact ⟨⟨⟨Rat.cast_lt.mp (lt_trans ha_lt hb_gt), herr_ltR⟩, hPa_lt⟩, hPb_gt⟩
  exact hcRep_mono

def checkCompRateHi (D : RatRep) (d : LossTableData) (e k step wHi : ℕ) : Bool :=
  Option.casesOn (evalStep e k step) false fun qCode =>
    Option.casesOn (decodeRatRep qCode) false fun qRep =>
      ratRepCanonical qRep &&
        checkRatJCover d D (ratRepAdd qRep (false, 1, k + 1)) wHi

private lemma primrec_checkCompRateHi_some2 (D : RatRep) :
    Primrec₂ (fun (u : (LossTableData × ℕ × ℕ × ℕ × ℕ) × ℕ) (qRep : RatRep) =>
      ratRepCanonical qRep && checkRatJCover u.1.1 D
        (ratRepAdd qRep (false, 1, u.1.2.2.1 + 1)) u.1.2.2.2.2) := by
  unfold Primrec₂
  let P := LossTableData × ℕ × ℕ × ℕ × ℕ
  let U := (P × ℕ) × RatRep
  have rt : Primrec (fun v : U => v.1.1) := Primrec.fst.comp Primrec.fst
  have rq : Primrec (fun v : U => v.2) := Primrec.snd
  have hd : Primrec (fun t : P => t.1) := Primrec.fst
  have hk : Primrec (fun t : P => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hw : Primrec (fun t : P => t.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hc1 := primrec_ratRepCanonical.comp rq
  have hc2 := primrec_checkRatJCover.comp
    (Primrec.pair (Primrec.pair (hd.comp rt) (Primrec.pair (Primrec.const D)
      (primrec_ratRepAdd.comp rq (Primrec.pair (Primrec.const false)
        (Primrec.pair (Primrec.const 1) (Primrec.succ.comp (hk.comp rt)))))))
      (hw.comp rt))
  have hres := Primrec.and.comp hc1 hc2
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkCompRateHi_some1 (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (t : LossTableData × ℕ × ℕ × ℕ × ℕ) (qCode : ℕ) =>
      Option.casesOn (decodeRatRep qCode) false fun qRep =>
        ratRepCanonical qRep && checkRatJCover t.1 D (ratRepAdd qRep (false, 1, t.2.2.1 + 1))
          t.2.2.2.2) := by
  unfold Primrec₂
  have hres := Primrec.option_casesOn (primrec_decodeRatRep.comp Primrec.snd)
    (Primrec.const false) (primrec_checkCompRateHi_some2 D)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkCompRateHi (D : RatRep) :
    Primrec (fun t : LossTableData × ℕ × ℕ × ℕ × ℕ =>
      checkCompRateHi D t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  unfold checkCompRateHi
  let P := LossTableData × ℕ × ℕ × ℕ × ℕ
  have he : Primrec (fun t : P => t.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun t : P => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hst : Primrec (fun t : P => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hev : Primrec (fun t : P => evalStep t.2.1 t.2.2.1 t.2.2.2.1) :=
    (evalStep_primrec.comp (Primrec.pair (Primrec.pair he hk) hst)).of_eq (fun _ => rfl)
  have hres := Primrec.option_casesOn hev (Primrec.const false) (primrec_checkCompRateHi_some1 D)
  exact hres.of_eq (fun _ => rfl)

def checkCompRateLo (D : RatRep) (d : LossTableData) (e k step' wLo : ℕ) : Bool :=
  Option.casesOn (evalStep e k step') true fun qCode =>
    Option.casesOn (decodeRatRep qCode) false fun qRep =>
      ratRepCanonical qRep &&
        !(checkRatJCover d D (ratRepSub qRep (false, 1, k + 1)) wLo)

private lemma primrec_checkCompRateLo_some2 (D : RatRep) :
    Primrec₂ (fun (u : (LossTableData × ℕ × ℕ × ℕ × ℕ) × ℕ) (qRep : RatRep) =>
      ratRepCanonical qRep && !(checkRatJCover u.1.1 D
        (ratRepSub qRep (false, 1, u.1.2.2.1 + 1)) u.1.2.2.2.2)) := by
  unfold Primrec₂
  let P := LossTableData × ℕ × ℕ × ℕ × ℕ
  let U := (P × ℕ) × RatRep
  have rt : Primrec (fun v : U => v.1.1) := Primrec.fst.comp Primrec.fst
  have rq : Primrec (fun v : U => v.2) := Primrec.snd
  have hd : Primrec (fun t : P => t.1) := Primrec.fst
  have hk : Primrec (fun t : P => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hw : Primrec (fun t : P => t.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hc1 := primrec_ratRepCanonical.comp rq
  have hc2 := Primrec.not.comp (primrec_checkRatJCover.comp
    (Primrec.pair (Primrec.pair (hd.comp rt) (Primrec.pair (Primrec.const D)
      (primrec_ratRepSub.comp rq (Primrec.pair (Primrec.const false)
        (Primrec.pair (Primrec.const 1) (Primrec.succ.comp (hk.comp rt)))))))
      (hw.comp rt)))
  have hres := Primrec.and.comp hc1 hc2
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkCompRateLo_some1 (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (t : LossTableData × ℕ × ℕ × ℕ × ℕ) (qCode : ℕ) =>
      Option.casesOn (decodeRatRep qCode) false fun qRep =>
        ratRepCanonical qRep &&
          !(checkRatJCover t.1 D (ratRepSub qRep (false, 1, t.2.2.1 + 1)) t.2.2.2.2)) := by
  unfold Primrec₂
  have hres := Primrec.option_casesOn (primrec_decodeRatRep.comp Primrec.snd)
    (Primrec.const false) (primrec_checkCompRateLo_some2 D)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkCompRateLo (D : RatRep) :
    Primrec (fun t : LossTableData × ℕ × ℕ × ℕ × ℕ =>
      checkCompRateLo D t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  unfold checkCompRateLo
  let P := LossTableData × ℕ × ℕ × ℕ × ℕ
  have he : Primrec (fun t : P => t.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun t : P => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hst : Primrec (fun t : P => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hev : Primrec (fun t : P => evalStep t.2.1 t.2.2.1 t.2.2.2.1) :=
    (evalStep_primrec.comp (Primrec.pair (Primrec.pair he hk) hst)).of_eq (fun _ => rfl)
  have hres := Primrec.option_casesOn hev (Primrec.const true) (primrec_checkCompRateLo_some1 D)
  exact hres.of_eq (fun _ => rfl)

def checkCompRateStep (D : RatRep) (x e y z : ℕ) : Bool :=
  let py := Nat.unpair y
  let k := py.1
  let py2 := Nat.unpair py.2
  let step' := py2.1
  let wLo := py2.2
  let pz := Nat.unpair z
  let step := pz.1
  let wHi := pz.2
  Option.casesOn (decodeLossTableData x) false fun d =>
    checkCompRateHi D d e k step wHi && checkCompRateLo D d e k step' wLo

private lemma primrec_checkCompRateStep_some (D : RatRep) :
    Primrec₂ (fun (t : ℕ × ℕ × ℕ × ℕ) (d : LossTableData) =>
      checkCompRateHi D d t.2.1 (Nat.unpair t.2.2.1).1
        (Nat.unpair t.2.2.2).1 (Nat.unpair t.2.2.2).2 &&
      checkCompRateLo D d t.2.1 (Nat.unpair t.2.2.1).1
        (Nat.unpair (Nat.unpair t.2.2.1).2).1 (Nat.unpair (Nat.unpair t.2.2.1).2).2) := by
  unfold Primrec₂
  let T := ℕ × ℕ × ℕ × ℕ
  have he : Primrec (fun t : T => t.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun t : T => (Nat.unpair t.2.2.1).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hst' : Primrec (fun t : T => (Nat.unpair (Nat.unpair t.2.2.1).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  have hwLo : Primrec (fun t : T => (Nat.unpair (Nat.unpair t.2.2.1).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  have hst : Primrec (fun t : T => (Nat.unpair t.2.2.2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hwHi : Primrec (fun t : T => (Nat.unpair t.2.2.2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have rt : Primrec (fun u : T × LossTableData => u.1) := Primrec.fst
  have rd : Primrec (fun u : T × LossTableData => u.2) := Primrec.snd
  have hb1 := (primrec_checkCompRateHi D).comp (Primrec.pair rd (Primrec.pair (he.comp rt)
    (Primrec.pair (hk.comp rt) (Primrec.pair (hst.comp rt) (hwHi.comp rt)))))
  have hb2 := (primrec_checkCompRateLo D).comp (Primrec.pair rd (Primrec.pair (he.comp rt)
    (Primrec.pair (hk.comp rt) (Primrec.pair (hst'.comp rt) (hwLo.comp rt)))))
  have hres := Primrec.and.comp hb1 hb2
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkCompRateStep (D : RatRep) :
    Primrec (fun t : ℕ × ℕ × ℕ × ℕ => checkCompRateStep D t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold checkCompRateStep
  dsimp only
  have hres := Primrec.option_casesOn (primrec_decodeLossTableData.comp Primrec.fst)
    (Primrec.const false) (primrec_checkCompRateStep_some D)
  exact hres.of_eq (fun _ => rfl)

def checkRatRateBody (D : RatRep) (d : LossTableData) (qRep : RatRep) (k wLo wHi : ℕ) : Bool :=
  ratRepCanonical qRep &&
    checkRatJCover d D (ratRepAdd qRep (false, 1, k + 1)) wHi &&
    !(checkRatJCover d D qRep wLo)

private lemma primrec_checkRatRateBody (D : RatRep) :
    Primrec (fun t : LossTableData × RatRep × ℕ × ℕ × ℕ =>
      checkRatRateBody D t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) := by
  unfold checkRatRateBody
  let P := LossTableData × RatRep × ℕ × ℕ × ℕ
  have hd : Primrec (fun t : P => t.1) := Primrec.fst
  have hq : Primrec (fun t : P => t.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun t : P => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hwLo : Primrec (fun t : P => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hwHi : Primrec (fun t : P => t.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hc1 := primrec_ratRepCanonical.comp hq
  have hc2 := primrec_checkRatJCover.comp (Primrec.pair (Primrec.pair hd (Primrec.pair
    (Primrec.const D) (primrec_ratRepAdd.comp hq (Primrec.pair (Primrec.const false)
      (Primrec.pair (Primrec.const 1) (Primrec.succ.comp hk)))))) hwHi)
  have hc3 := Primrec.not.comp (primrec_checkRatJCover.comp
    (Primrec.pair (Primrec.pair hd (Primrec.pair (Primrec.const D) hq)) hwLo))
  exact Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3

def checkRatRateStep (D : RatRep) (x qCode y wHi : ℕ) : Bool :=
  let py := Nat.unpair y
  let k := py.1
  let wLo := py.2
  Option.casesOn (decodeLossTableData x) false fun d =>
    Option.casesOn (decodeRatRep qCode) false fun qRep =>
      checkRatRateBody D d qRep k wLo wHi

private lemma primrec_checkRatRateStep_some2 (D : RatRep) :
    Primrec₂ (fun (u : (ℕ × ℕ × ℕ × ℕ) × LossTableData) (qRep : RatRep) =>
      checkRatRateBody D u.2 qRep (Nat.unpair u.1.2.2.1).1
        (Nat.unpair u.1.2.2.1).2 u.1.2.2.2) := by
  unfold Primrec₂
  let T := ℕ × ℕ × ℕ × ℕ
  let Q := (T × LossTableData) × RatRep
  have rt : Primrec (fun u : Q => u.1.1) := Primrec.fst.comp Primrec.fst
  have rd : Primrec (fun u : Q => u.1.2) := Primrec.snd.comp Primrec.fst
  have rq : Primrec (fun u : Q => u.2) := Primrec.snd
  have hk : Primrec (fun t : T => (Nat.unpair t.2.2.1).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hwLo : Primrec (fun t : T => (Nat.unpair t.2.2.1).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hwHi : Primrec (fun t : T => t.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hres := (primrec_checkRatRateBody D).comp (Primrec.pair rd (Primrec.pair rq
    (Primrec.pair (hk.comp rt) (Primrec.pair (hwLo.comp rt) (hwHi.comp rt)))))
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRatRateStep_some1 (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (t : ℕ × ℕ × ℕ × ℕ) (d : LossTableData) =>
      Option.casesOn (decodeRatRep t.2.1) false fun qRep =>
        checkRatRateBody D d qRep (Nat.unpair t.2.2.1).1 (Nat.unpair t.2.2.1).2 t.2.2.2) := by
  unfold Primrec₂
  have hqOpt : Primrec (fun u : (ℕ × ℕ × ℕ × ℕ) × LossTableData => decodeRatRep u.1.2.1) :=
    primrec_decodeRatRep.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hres := Primrec.option_casesOn hqOpt (Primrec.const false) (primrec_checkRatRateStep_some2 D)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkRatRateStep (D : RatRep) :
    Primrec (fun t : ℕ × ℕ × ℕ × ℕ => checkRatRateStep D t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold checkRatRateStep
  dsimp only
  have hx : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => decodeLossTableData t.1) :=
    primrec_decodeLossTableData.comp Primrec.fst
  have hres := Primrec.option_casesOn hx (Primrec.const false) (primrec_checkRatRateStep_some1 D)
  exact hres.of_eq (fun _ => rfl)

def checkAlgRateU (D : RatRep) (d : LossTableData) (cs : List ℕ) (a b : RatRep)
    (k uCode wLo wHi2 : ℕ) : Bool :=
  Option.casesOn (decodeRatRep uCode) true fun u =>
    if ratRepCanonical u && ratRepLe a u && ratRepLe u b then
      let pu := evalIntCodePoly cs u
      if ratRepLt pu (false, 0, 1) then !(checkRatJCover d D u wLo)
      else if ratRepLt (false, 0, 1) pu then
        checkRatJCover d D (ratRepAdd u (false, 1, k + 1)) wHi2
      else true
    else true

private lemma primrec_checkAlgRateU_some (D : RatRep) :
    Primrec₂ (fun (t : LossTableData × List ℕ × RatRep × RatRep × ℕ × ℕ × ℕ × ℕ)
        (u : RatRep) =>
      if ratRepCanonical u && ratRepLe t.2.2.1 u && ratRepLe u t.2.2.2.1 then
        if ratRepLt (evalIntCodePoly t.2.1 u) (false, 0, 1) then
          !(checkRatJCover t.1 D u t.2.2.2.2.2.2.1)
        else if ratRepLt (false, 0, 1) (evalIntCodePoly t.2.1 u) then
          checkRatJCover t.1 D (ratRepAdd u (false, 1, t.2.2.2.2.1 + 1)) t.2.2.2.2.2.2.2
        else true
      else true) := by
  unfold Primrec₂
  let P := LossTableData × List ℕ × RatRep × RatRep × ℕ × ℕ × ℕ × ℕ
  have hd : Primrec (fun t : P => t.1) := Primrec.fst
  have hcs : Primrec (fun t : P => t.2.1) := Primrec.fst.comp Primrec.snd
  have ha : Primrec (fun t : P => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec (fun t : P => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hk : Primrec (fun t : P => t.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hwL : Primrec (fun t : P => t.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hwH : Primrec (fun t : P => t.2.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have sp : Primrec (fun v : P × RatRep => v.1) := Primrec.fst
  have su : Primrec (fun v : P × RatRep => v.2) := Primrec.snd
  have hcond := Primrec.and.comp (Primrec.and.comp (primrec_ratRepCanonical.comp su)
    (primrec_ratRepLe.comp (ha.comp sp) su)) (primrec_ratRepLe.comp su (hb.comp sp))
  have hpu := primrec_evalIntCodePoly.comp (Primrec.pair (hcs.comp sp) su)
  have hneg := Primrec.not.comp (primrec_checkRatJCover.comp
    (Primrec.pair (Primrec.pair (hd.comp sp) (Primrec.pair (Primrec.const D) su)) (hwL.comp sp)))
  have hpos := primrec_checkRatJCover.comp (Primrec.pair (Primrec.pair (hd.comp sp)
    (Primrec.pair (Primrec.const D) (primrec_ratRepAdd.comp su (Primrec.pair (Primrec.const false)
      (Primrec.pair (Primrec.const 1) (Primrec.succ.comp (hk.comp sp))))))) (hwH.comp sp))
  exact Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
    (Primrec.ite (Primrec.eq.comp (primrec_ratRepLt.comp hpu (Primrec.const (false, 0, 1)))
      (Primrec.const true)) hneg
      (Primrec.ite (Primrec.eq.comp (primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) hpu)
        (Primrec.const true)) hpos (Primrec.const true)))
    (Primrec.const true)

private lemma primrec_checkAlgRateU (D : RatRep) :
    Primrec (fun t : LossTableData × List ℕ × RatRep × RatRep × ℕ × ℕ × ℕ × ℕ =>
      checkAlgRateU D t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
        t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2) := by
  unfold checkAlgRateU
  dsimp only
  let P := LossTableData × List ℕ × RatRep × RatRep × ℕ × ℕ × ℕ × ℕ
  have huC : Primrec (fun t : P => t.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.option_casesOn (primrec_decodeRatRep.comp huC) (Primrec.const true)
    (primrec_checkAlgRateU_some D)

def checkAlgRateBody (D : RatRep) (d : LossTableData) (cs : List ℕ) (a b : RatRep)
    (k uCode wLo wHi1 wHi2 : ℕ) : Bool :=
  ratRepCanonical a && ratRepCanonical b && checkStrictIncIntPoly cs a b &&
    checkRatJCover d D (ratRepAdd b (false, 1, k + 1)) wHi1 &&
    !(checkRatJCover d D a wLo) &&
    checkAlgRateU D d cs a b k uCode wLo wHi2

private lemma primrec_checkAlgRateBody (D : RatRep) :
    Primrec (fun t : LossTableData × List ℕ × RatRep × RatRep × ℕ × ℕ × ℕ × ℕ × ℕ =>
      checkAlgRateBody D t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
        t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2) := by
  unfold checkAlgRateBody
  let P := LossTableData × List ℕ × RatRep × RatRep × ℕ × ℕ × ℕ × ℕ × ℕ
  have hd : Primrec (fun t : P => t.1) := Primrec.fst
  have hcs : Primrec (fun t : P => t.2.1) := Primrec.fst.comp Primrec.snd
  have ha : Primrec (fun t : P => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec (fun t : P => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hk : Primrec (fun t : P => t.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have huC : Primrec (fun t : P => t.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hwL : Primrec (fun t : P => t.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hwH1 : Primrec (fun t : P => t.2.2.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  have hwH2 : Primrec (fun t : P => t.2.2.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  have hc1 := primrec_ratRepCanonical.comp ha
  have hc2 := primrec_ratRepCanonical.comp hb
  have hc3 := primrec_checkStrictIncIntPoly.comp (Primrec.pair hcs (Primrec.pair ha hb))
  have hc4 := primrec_checkRatJCover.comp (Primrec.pair (Primrec.pair hd
    (Primrec.pair (Primrec.const D) (primrec_ratRepAdd.comp hb (Primrec.pair (Primrec.const false)
      (Primrec.pair (Primrec.const 1) (Primrec.succ.comp hk)))))) hwH1)
  have hc5 := Primrec.not.comp (primrec_checkRatJCover.comp
    (Primrec.pair (Primrec.pair hd (Primrec.pair (Primrec.const D) ha)) hwL))
  have hc6 := (primrec_checkAlgRateU D).comp (Primrec.pair hd (Primrec.pair hcs (Primrec.pair ha
    (Primrec.pair hb (Primrec.pair hk (Primrec.pair huC (Primrec.pair hwL hwH2)))))))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4) hc5) hc6

def checkAlgRateStep (D : RatRep) (x i y z : ℕ) : Bool :=
  let pi := Nat.unpair i
  let cs := decodeNatList pi.1
  let pi2 := Nat.unpair pi.2
  let aCode := pi2.1
  let bCode := pi2.2
  let py := Nat.unpair y
  let k := py.1
  let py2 := Nat.unpair py.2
  let uCode := py2.1
  let wLo := py2.2
  let pz := Nat.unpair z
  let wHi1 := pz.1
  let wHi2 := pz.2
  Option.casesOn (decodeLossTableData x) false fun d =>
    Option.casesOn (decodeRatRep aCode) false fun a =>
      Option.casesOn (decodeRatRep bCode) false fun b =>
        checkAlgRateBody D d cs a b k uCode wLo wHi1 wHi2

private lemma primrec_checkAlgRateStep_some3 (D : RatRep) :
    Primrec₂ (fun (u : ((ℕ × ℕ × ℕ × ℕ) × LossTableData) × RatRep) (b : RatRep) =>
      checkAlgRateBody D u.1.2 (decodeNatList (Nat.unpair u.1.1.2.1).1) u.2 b
        (Nat.unpair u.1.1.2.2.1).1 (Nat.unpair (Nat.unpair u.1.1.2.2.1).2).1
        (Nat.unpair (Nat.unpair u.1.1.2.2.1).2).2 (Nat.unpair u.1.1.2.2.2).1
        (Nat.unpair u.1.1.2.2.2).2) := by
  unfold Primrec₂
  let T := ℕ × ℕ × ℕ × ℕ
  let Q := ((T × LossTableData) × RatRep) × RatRep
  have rt : Primrec (fun u : Q => u.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have rd : Primrec (fun u : Q => u.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ra : Primrec (fun u : Q => u.1.2) := Primrec.snd.comp Primrec.fst
  have rb : Primrec (fun u : Q => u.2) := Primrec.snd
  have hcs : Primrec (fun t : T => decodeNatList (Nat.unpair t.2.1).1) :=
    primrec_decodeNatList.comp (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.fst.comp Primrec.snd)))
  have hk : Primrec (fun t : T => (Nat.unpair t.2.2.1).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have huC : Primrec (fun t : T => (Nat.unpair (Nat.unpair t.2.2.1).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  have hwLo : Primrec (fun t : T => (Nat.unpair (Nat.unpair t.2.2.1).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  have hwHi1 : Primrec (fun t : T => (Nat.unpair t.2.2.2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hwHi2 : Primrec (fun t : T => (Nat.unpair t.2.2.2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hres := (primrec_checkAlgRateBody D).comp (Primrec.pair rd (Primrec.pair (hcs.comp rt)
    (Primrec.pair ra (Primrec.pair rb (Primrec.pair (hk.comp rt) (Primrec.pair (huC.comp rt)
      (Primrec.pair (hwLo.comp rt) (Primrec.pair (hwHi1.comp rt) (hwHi2.comp rt)))))))))
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkAlgRateStep_some2 (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (u : (ℕ × ℕ × ℕ × ℕ) × LossTableData) (a : RatRep) =>
      Option.casesOn (decodeRatRep (Nat.unpair (Nat.unpair u.1.2.1).2).2) false fun b =>
        checkAlgRateBody D u.2 (decodeNatList (Nat.unpair u.1.2.1).1) a b
          (Nat.unpair u.1.2.2.1).1 (Nat.unpair (Nat.unpair u.1.2.2.1).2).1
          (Nat.unpair (Nat.unpair u.1.2.2.1).2).2 (Nat.unpair u.1.2.2.2).1
          (Nat.unpair u.1.2.2.2).2) := by
  unfold Primrec₂
  let Q := ((ℕ × ℕ × ℕ × ℕ) × LossTableData) × RatRep
  have hbOpt : Primrec (fun u : Q => decodeRatRep (Nat.unpair (Nat.unpair u.1.1.2.1).2).2) :=
    primrec_decodeRatRep.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp
        (Primrec.fst.comp Primrec.fst)))))))
  have hres := Primrec.option_casesOn hbOpt (Primrec.const false) (primrec_checkAlgRateStep_some3 D)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkAlgRateStep_some1 (D : RatRep) :
    Primrec₂ (σ := Bool) (fun (t : ℕ × ℕ × ℕ × ℕ) (d : LossTableData) =>
      Option.casesOn (decodeRatRep (Nat.unpair (Nat.unpair t.2.1).2).1) false fun a =>
        Option.casesOn (decodeRatRep (Nat.unpair (Nat.unpair t.2.1).2).2) false fun b =>
          checkAlgRateBody D d (decodeNatList (Nat.unpair t.2.1).1) a b
            (Nat.unpair t.2.2.1).1 (Nat.unpair (Nat.unpair t.2.2.1).2).1
            (Nat.unpair (Nat.unpair t.2.2.1).2).2 (Nat.unpair t.2.2.2).1
            (Nat.unpair t.2.2.2).2) := by
  unfold Primrec₂
  have haOpt : Primrec (fun u : (ℕ × ℕ × ℕ × ℕ) × LossTableData =>
      decodeRatRep (Nat.unpair (Nat.unpair u.1.2.1).2).1) :=
    primrec_decodeRatRep.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))))
  have hres := Primrec.option_casesOn haOpt (Primrec.const false) (primrec_checkAlgRateStep_some2 D)
  exact hres.of_eq (fun _ => rfl)

private lemma primrec_checkAlgRateStep (D : RatRep) :
    Primrec (fun t : ℕ × ℕ × ℕ × ℕ => checkAlgRateStep D t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hx : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => decodeLossTableData t.1) :=
    primrec_decodeLossTableData.comp Primrec.fst
  have hres := Primrec.option_casesOn hx (Primrec.const false) (primrec_checkAlgRateStep_some1 D)
  refine hres.of_eq (fun t => ?_)
  unfold checkAlgRateStep
  dsimp only

/-- §20.1 Recognition of computable, rational, and algebraic `R_J` in `Sigma03`. -/
theorem recognition_in_Sigma03_core (D : ℚ) (hD0 : 0 < D) (hD1 : D ≤ 1) :
    Sigma03 mathlibComputableModel (ComputableRateSet D hD0.le) ∧
    Sigma03 mathlibComputableModel (RationalRateSet D hD0.le) ∧
    Sigma03 mathlibComputableModel (AlgebraicRateSet D hD0.le) := by
  -- 1. Computable `R_J` in `Sigma03`
  let R_comp : ℕ → ℕ → ℕ → ℕ → Bool := checkCompRateStep (ratToRatRep D)
  have hR_comp_prim : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => R_comp t.1 t.2.1 t.2.2.1 t.2.2.2) :=
    primrec_checkCompRateStep (ratToRatRep D)
  have hcomp_spec : ∀ x, ComputableRateSet D hD0.le x ↔ ∃ e, ∀ y, ∃ z, R_comp x e y z = true := by
    intro x
    constructor
    · rintro ⟨T, rfl, e, he⟩
      obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
      obtain ⟨e', he'⟩ := exists_evalStep_double e
      refine ⟨e', fun y => ?_⟩
      let k := (Nat.unpair y).1
      let step' := (Nat.unpair (Nat.unpair y).2).1
      let wLo := (Nat.unpair (Nat.unpair y).2).2
      obtain ⟨q, ⟨step0, hstep0⟩, hq_err⟩ := he (2 * k + 1)
      obtain ⟨step, hstep⟩ := (he' k (encodeRat q)).mpr ⟨step0, hstep0⟩
      have hq_err_strict : |R_J T D hD0.le - (q : ℝ)| < 1 / ((k : ℝ) + 1) := by
        have hkR : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 : 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by
          rw [div_lt_div_iff₀ (by positivity) hkR]
          push_cast
          linarith
        exact lt_of_le_of_lt hq_err h1
      have hlt_hi : R_J T D hD0.le < ((q + 1 / ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
        push_cast
        have := (abs_sub_lt_iff.mp hq_err_strict).1
        linarith
      obtain ⟨wHi, hwHi⟩ := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ _ hdec).mp hlt_hi
      have hq_add_eq : ratRepAdd (ratToRatRep q) (false, 1, k + 1) =
          ratToRatRep (q + 1 / ((k + 1 : ℕ) : ℚ)) := by
        refine ratRepCanonical_eq_of_ratRepToRat_eq _ _ (ratRepAdd_canonical _ _)
          (ratToRatRep_canonical _) ?_
        rw [ratRepToRat_add, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
        simp [ratRepToRat]
      have hgt_lo : ((q - 1 / ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) < R_J T D hD0.le := by
        push_cast
        have := (abs_sub_lt_iff.mp hq_err_strict).2
        linarith
      have hlo_false : ∀ qCode', evalStep e' k step' = some qCode' →
          checkCompRateLo (ratToRatRep D) (T.X, T.Q, T.A, rs) e' k step' wLo = true := by
        intro qCode' hq'
        unfold checkCompRateLo
        rw [hq']
        dsimp only
        have hcode_eq : qCode' = encodeRat q := evalStep_unique hq' hstep
        subst hcode_eq
        rw [decodeRatRep_encodeRat]
        dsimp only
        simp only [ratToRatRep_canonical, Bool.true_and, Bool.not_eq_true']
        have hq_sub_eq : ratRepSub (ratToRatRep q) (false, 1, k + 1) =
            ratToRatRep (q - 1 / ((k + 1 : ℕ) : ℚ)) := by
          refine ratRepCanonical_eq_of_ratRepToRat_eq _ _ (by
            unfold ratRepSub; exact ratRepAdd_canonical _ _) (ratToRatRep_canonical _) ?_
          rw [ratRepToRat_sub, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
          simp [ratRepToRat]
        rw [hq_sub_eq]
        by_contra hcov
        have hcov' : checkRatJCover (T.X, T.Q, T.A, rs) (ratToRatRep D)
            (ratToRatRep (q - 1 / ((k + 1 : ℕ) : ℚ))) wLo = true :=
          Bool.eq_true_of_not_eq_false hcov
        have hlt_bad := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ _ hdec).mpr ⟨wLo, hcov'⟩
        linarith
      refine ⟨Nat.pair step wHi, ?_⟩
      dsimp [R_comp]
      unfold checkCompRateStep checkCompRateHi
      rw [hdec]
      dsimp only
      simp only [Nat.unpair_pair]
      rw [hstep]
      dsimp only
      rw [decodeRatRep_encodeRat]
      dsimp only
      have hb1 : (ratRepCanonical (ratToRatRep q) &&
          checkRatJCover (T.X, T.Q, T.A, rs) (ratToRatRep D)
            (ratRepAdd (ratToRatRep q) (false, 1, k + 1)) wHi) = true := by
        rw [hq_add_eq]
        simp only [ratToRatRep_canonical, Bool.true_and]
        exact hwHi
      have hb2 : checkCompRateLo (ratToRatRep D) (T.X, T.Q, T.A, rs) e' k step' wLo = true := by
        cases hq' : evalStep e' k step' with
        | none => unfold checkCompRateLo; rw [hq']
        | some qCode' => exact hlo_false qCode' hq'
      dsimp only [k, step', wLo] at hb1 hb2
      rw [hb1, hb2]
      rfl
    · rintro ⟨e, he⟩
      obtain ⟨z0, hz0⟩ := he 0
      dsimp [R_comp] at hz0
      unfold checkCompRateStep at hz0
      cases hd : decodeLossTableData x with
      | none => simp [hd] at hz0
      | some d =>
        obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp x d hd
        have hdec_T : decodeLossTableData (encodeLossTable T) = some d := by rw [← hT]; exact hd
        refine ⟨T, hT, e, fun k => ?_⟩
        obtain ⟨zk, hzk⟩ := he (Nat.pair k 0)
        dsimp [R_comp] at hzk
        unfold checkCompRateStep checkCompRateHi at hzk
        rw [hd] at hzk
        dsimp only at hzk
        simp only [Nat.unpair_pair] at hzk
        simp only [Bool.and_eq_true] at hzk
        have hb1 := hzk.1
        cases hs : evalStep e k (Nat.unpair zk).1 with
        | none => simp [hs] at hb1
        | some qCode =>
          cases hdr : decodeRatRep qCode with
          | none => simp [hs, hdr] at hb1
          | some qRep =>
            simp only [hs, hdr, Bool.and_eq_true] at hb1
            obtain ⟨_, q, hqCode, hqRep_eq⟩ := (decodeRatRep_some_iff qCode qRep).mp hdr
            have hq_add_eq : ratRepAdd qRep (false, 1, k + 1) =
                ratToRatRep (q + 1 / ((k + 1 : ℕ) : ℚ)) := by
              rw [hqRep_eq]
              refine ratRepCanonical_eq_of_ratRepToRat_eq _ _ (ratRepAdd_canonical _ _)
                (ratToRatRep_canonical _) ?_
              rw [ratRepToRat_add, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
              simp [ratRepToRat]
            have hlt_hi : R_J T D hD0.le < (q : ℝ) + 1 / ((k : ℝ) + 1) := by
              have hcov := hb1.2
              rw [hq_add_eq] at hcov
              have := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ d hdec_T).mpr ⟨_, hcov⟩
              simpa using this
            have hle_lo : (q : ℝ) - 1 / ((k : ℝ) + 1) ≤ R_J T D hD0.le := by
              by_contra hlt_bad
              push Not at hlt_bad
              have hlt_badQ : R_J T D hD0.le < ((q - 1 / ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
                simpa using hlt_bad
              obtain ⟨wLo, hwLo⟩ := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ d hdec_T).mp
                hlt_badQ
              obtain ⟨z', hz'⟩ := he (Nat.pair k (Nat.pair (Nat.unpair zk).1 wLo))
              dsimp [R_comp] at hz'
              unfold checkCompRateStep checkCompRateLo at hz'
              rw [hd] at hz'
              dsimp only at hz'
              simp only [Nat.unpair_pair] at hz'
              simp only [Bool.and_eq_true] at hz'
              have hb2 := hz'.2
              rw [hs] at hb2
              dsimp only at hb2
              rw [hdr] at hb2
              dsimp only at hb2
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb2
              have hq_sub_eq : ratRepSub qRep (false, 1, k + 1) =
                  ratToRatRep (q - 1 / ((k + 1 : ℕ) : ℚ)) := by
                rw [hqRep_eq]
                refine ratRepCanonical_eq_of_ratRepToRat_eq _ _ (by
                  unfold ratRepSub; exact ratRepAdd_canonical _ _) (ratToRatRep_canonical _) ?_
                rw [ratRepToRat_sub, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
                simp [ratRepToRat]
              rw [hq_sub_eq, hwLo] at hb2
              exact Bool.false_ne_true hb2.2.symm
            refine ⟨q, ⟨(Nat.unpair zk).1, by rwa [← hqCode]⟩,
              abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  have hcomp_sigma03 : Sigma03 mathlibComputableModel (ComputableRateSet D hD0.le) :=
    ⟨R_comp, primrec_to_compPred4 hR_comp_prim, hcomp_spec⟩
  -- 2. Rational `R_J` in `Sigma03`
  let R_rat : ℕ → ℕ → ℕ → ℕ → Bool := checkRatRateStep (ratToRatRep D)
  have hR_rat_prim : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => R_rat t.1 t.2.1 t.2.2.1 t.2.2.2) :=
    primrec_checkRatRateStep (ratToRatRep D)
  have hrat_spec : ∀ x,
      RationalRateSet D hD0.le x ↔ ∃ qCode, ∀ y, ∃ wHi, R_rat x qCode y wHi = true := by
    intro x
    constructor
    · rintro ⟨T, rfl, q, hEq⟩
      obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
      refine ⟨encodeRat q, fun y => ?_⟩
      let k := (Nat.unpair y).1
      let wLo := (Nat.unpair y).2
      have hlt : R_J T D hD0.le < ((q + 1 / ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
        rw [hEq]
        push_cast
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨wHi, hwHi⟩ := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ _ hdec).mp hlt
      have hq_add_eq : ratRepAdd (ratToRatRep q) (false, 1, k + 1) =
          ratToRatRep (q + 1 / ((k + 1 : ℕ) : ℚ)) := by
        refine ratRepCanonical_eq_of_ratRepToRat_eq _ _ (ratRepAdd_canonical _ _)
          (ratToRatRep_canonical _) ?_
        rw [ratRepToRat_add, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
        simp [ratRepToRat]
      have hlo_false : checkRatJCover (T.X, T.Q, T.A, rs) (ratToRatRep D) (ratToRatRep q) wLo =
          false := by
        by_contra htrue
        have htrue' : checkRatJCover (T.X, T.Q, T.A, rs) (ratToRatRep D) (ratToRatRep q) wLo =
            true := Bool.eq_true_of_not_eq_false htrue
        have hlt_bad := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 q _ hdec).mpr ⟨wLo, htrue'⟩
        linarith
      refine ⟨wHi, ?_⟩
      dsimp [R_rat]
      unfold checkRatRateStep checkRatRateBody
      rw [hdec]
      dsimp only
      rw [decodeRatRep_encodeRat]
      dsimp only
      rw [hq_add_eq]
      dsimp only [k, wLo] at hwHi hlo_false
      rw [ratToRatRep_canonical, hwHi, hlo_false]
      rfl
    · rintro ⟨qCode, hq⟩
      obtain ⟨w0, hw0⟩ := hq 0
      dsimp [R_rat] at hw0
      unfold checkRatRateStep checkRatRateBody at hw0
      cases hd : decodeLossTableData x with
      | none => simp [hd] at hw0
      | some d =>
        cases hdr : decodeRatRep qCode with
        | none => simp [hd, hdr] at hw0
        | some qRep =>
          simp only [hd, hdr, Bool.and_eq_true, Bool.not_eq_true'] at hw0
          obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp x d hd
          have hdec_T : decodeLossTableData (encodeLossTable T) = some d := by rw [← hT]; exact hd
          obtain ⟨_, q, _, hqRep_eq⟩ := (decodeRatRep_some_iff qCode qRep).mp hdr
          have hle : R_J T D hD0.le ≤ (q : ℝ) := by
            by_contra hgt
            push Not at hgt
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
            obtain ⟨wHi, hwHi⟩ := hq (Nat.pair k 0)
            dsimp [R_rat] at hwHi
            unfold checkRatRateStep checkRatRateBody at hwHi
            rw [hd] at hwHi
            dsimp only at hwHi
            rw [hdr] at hwHi
            dsimp only at hwHi
            simp only [Nat.unpair_pair] at hwHi
            rw [hqRep_eq] at hwHi
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwHi
            have hq_add_eq : ratRepAdd (ratToRatRep q) (false, 1, k + 1) =
                ratToRatRep (q + 1 / ((k + 1 : ℕ) : ℚ)) := by
              refine ratRepCanonical_eq_of_ratRepToRat_eq _ _ (ratRepAdd_canonical _ _)
                (ratToRatRep_canonical _) ?_
              rw [ratRepToRat_add, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
              simp [ratRepToRat]
            have hcov := hwHi.1.2
            rw [hq_add_eq] at hcov
            have hlt := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ d hdec_T).mpr ⟨wHi, hcov⟩
            have hlt' : R_J T D hD0.le < (q : ℝ) + 1 / ((k : ℝ) + 1) := by simpa using hlt
            linarith
          have hge : (q : ℝ) ≤ R_J T D hD0.le := by
            by_contra hlt
            push Not at hlt
            obtain ⟨wLo, hwLo⟩ := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 q d hdec_T).mp hlt
            obtain ⟨wHi, hwHi⟩ := hq (Nat.pair 0 wLo)
            dsimp [R_rat] at hwHi
            unfold checkRatRateStep checkRatRateBody at hwHi
            rw [hd] at hwHi
            dsimp only at hwHi
            rw [hdr] at hwHi
            dsimp only at hwHi
            simp only [Nat.unpair_pair] at hwHi
            rw [hqRep_eq, hwLo] at hwHi
            simp at hwHi
          exact ⟨T, hT, q, le_antisymm hle hge⟩
  have hrat_sigma03 : Sigma03 mathlibComputableModel (RationalRateSet D hD0.le) :=
    ⟨R_rat, primrec_to_compPred4 hR_rat_prim, hrat_spec⟩
  -- 3. Algebraic `R_J` in `Sigma03`
  let R_alg : ℕ → ℕ → ℕ → ℕ → Bool := checkAlgRateStep (ratToRatRep D)
  have hR_alg_prim : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => R_alg t.1 t.2.1 t.2.2.1 t.2.2.2) :=
    primrec_checkAlgRateStep (ratToRatRep D)
  have halg_spec : ∀ x, AlgebraicRateSet D hD0.le x ↔ ∃ i, ∀ y, ∃ z, R_alg x i y z = true := by
    intro x
    constructor
    · rintro ⟨T, rfl, halg⟩
      obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
      obtain ⟨cs, a, b, ha_can, hb_can, ha_lt, hb_gt, hroot, hchk⟩ :=
        exists_strictIncIntPoly_of_isAlgebraic halg
      obtain ⟨_, _, hPaR, hPbR, hmono⟩ := checkStrictIncIntPoly_sound cs a b hchk
      refine ⟨Nat.pair (encodeNatList cs)
        (Nat.pair (encodeRat (ratRepToRat a)) (encodeRat (ratRepToRat b))), fun y => ?_⟩
      let k := (Nat.unpair y).1
      let uCode := (Nat.unpair (Nat.unpair y).2).1
      let wLo := (Nat.unpair (Nat.unpair y).2).2
      have hb_plus_lt : R_J T D hD0.le <
          (((ratRepToRat b + 1 / ((k + 1 : ℕ) : ℚ)) : ℚ) : ℝ) := by
        push_cast
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨wHi1, hwHi1⟩ := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ _ hdec).mp hb_plus_lt
      have hb_add_eq : ratRepAdd b (false, 1, k + 1) =
          ratToRatRep (ratRepToRat b + 1 / ((k + 1 : ℕ) : ℚ)) := by
        refine ratRepCanonical_eq_of_ratRepToRat_eq _ _ (ratRepAdd_canonical _ _)
          (ratToRatRep_canonical _) ?_
        rw [ratRepToRat_add, ratRepToRat_ratToRatRep]
        simp [ratRepToRat]
      have ha_false : checkRatJCover (T.X, T.Q, T.A, rs) (ratToRatRep D) a wLo = false := by
        rw [← ratToRatRep_ratRepToRat_of_canonical a ha_can]
        by_contra htrue
        have htrue' : checkRatJCover (T.X, T.Q, T.A, rs) (ratToRatRep D)
            (ratToRatRep (ratRepToRat a)) wLo = true :=
          Bool.eq_true_of_not_eq_false htrue
        have hbad := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ _ hdec).mpr ⟨wLo, htrue'⟩
        linarith
      have hu_ex : ∃ wHi2 : ℕ, checkAlgRateU (ratToRatRep D) (T.X, T.Q, T.A, rs)
          cs a b k uCode wLo wHi2 = true := by
        unfold checkAlgRateU
        cases hdu : decodeRatRep uCode with
        | none => exact ⟨0, rfl⟩
        | some u =>
          dsimp only
          by_cases hcond : (ratRepCanonical u && ratRepLe a u && ratRepLe u b) = true
          · simp only [hcond, ↓reduceIte]
            simp only [Bool.and_eq_true, ratRepLe_iff] at hcond
            rcases hcond with ⟨⟨hu_can, hau⟩, hub⟩
            have hauR : (ratRepToRat a : ℝ) ≤ (ratRepToRat u : ℝ) := Rat.cast_le.mpr hau
            have hubR : (ratRepToRat u : ℝ) ≤ (ratRepToRat b : ℝ) := Rat.cast_le.mpr hub
            by_cases hneg : ratRepLt (evalIntCodePoly cs u) (false, 0, 1) = true
            · simp only [hneg, ↓reduceIte, Bool.not_eq_true']
              refine ⟨0, ?_⟩
              rw [ratRepLt_iff] at hneg
              have hnegR := (Rat.cast_lt (K := ℝ)).mpr hneg
              rw [evalIntCodePoly_spec] at hnegR
              have hPu_neg :
                  Polynomial.aeval (ratRepToRat u : ℝ) (intCodeListToPoly cs) < 0 := by
                have h0 : (ratRepToRat (false, 0, 1) : ℝ) = 0 := by simp [ratRepToRat]
                rw [h0] at hnegR
                exact hnegR
              have hu_lt_RJ : (ratRepToRat u : ℝ) < R_J T D hD0.le := by
                by_contra hnot
                have hRJ_le_u : R_J T D hD0.le ≤ (ratRepToRat u : ℝ) := le_of_not_gt hnot
                rcases eq_or_lt_of_le hRJ_le_u with hEq | hlt
                · rw [← hEq, hroot] at hPu_neg
                  exact lt_irrefl 0 hPu_neg
                · have hinc := hmono (R_J T D hD0.le) (ratRepToRat u) ha_lt.le hlt hubR
                  rw [hroot] at hinc
                  linarith
              rw [← ratToRatRep_ratRepToRat_of_canonical u hu_can]
              by_contra htrue
              have htrue' : checkRatJCover (T.X, T.Q, T.A, rs) (ratToRatRep D)
                  (ratToRatRep (ratRepToRat u)) wLo = true :=
                Bool.eq_true_of_not_eq_false htrue
              have hbad := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ _ hdec).mpr ⟨wLo, htrue'⟩
              linarith
            · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
              by_cases hpos : ratRepLt (false, 0, 1) (evalIntCodePoly cs u) = true
              · simp only [hpos, ↓reduceIte]
                rw [ratRepLt_iff] at hpos
                have hposR := (Rat.cast_lt (K := ℝ)).mpr hpos
                rw [evalIntCodePoly_spec] at hposR
                have hPu_pos :
                    0 < Polynomial.aeval (ratRepToRat u : ℝ) (intCodeListToPoly cs) := by
                  have h0 : (ratRepToRat (false, 0, 1) : ℝ) = 0 := by simp [ratRepToRat]
                  rw [h0] at hposR
                  exact hposR
                have hRJ_lt_u : R_J T D hD0.le < (ratRepToRat u : ℝ) := by
                  by_contra hnot
                  have hu_le_RJ : (ratRepToRat u : ℝ) ≤ R_J T D hD0.le := le_of_not_gt hnot
                  rcases eq_or_lt_of_le hu_le_RJ with hEq | hlt
                  · rw [hEq, hroot] at hPu_pos
                    exact lt_irrefl 0 hPu_pos
                  · have hinc := hmono (ratRepToRat u) (R_J T D hD0.le) hauR hlt hb_gt.le
                    rw [hroot] at hinc
                    linarith
                have hu_plus_lt : R_J T D hD0.le <
                    (((ratRepToRat u + 1 / ((k + 1 : ℕ) : ℚ)) : ℚ) : ℝ) := by
                  push_cast
                  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                  linarith
                obtain ⟨wHi2, hwHi2⟩ :=
                  (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ _ hdec).mp hu_plus_lt
                have hu_add_eq : ratRepAdd u (false, 1, k + 1) =
                    ratToRatRep (ratRepToRat u + 1 / ((k + 1 : ℕ) : ℚ)) := by
                  refine ratRepCanonical_eq_of_ratRepToRat_eq _ _ (ratRepAdd_canonical _ _)
                    (ratToRatRep_canonical _) ?_
                  rw [ratRepToRat_add, ratRepToRat_ratToRatRep]
                  simp [ratRepToRat]
                refine ⟨wHi2, ?_⟩
                rw [hu_add_eq]
                exact hwHi2
              · exact ⟨0, by simp [hpos]⟩
          · exact ⟨0, by simp only [hcond, Bool.false_eq_true, ↓reduceIte]⟩
      obtain ⟨wHi2, hwHi2⟩ := hu_ex
      refine ⟨Nat.pair wHi1 wHi2, ?_⟩
      dsimp [R_alg]
      unfold checkAlgRateStep checkAlgRateBody
      rw [hdec]
      dsimp only
      simp only [Nat.unpair_pair, decodeNatList_encodeNatList, decodeRatRep_encodeRat]
      rw [ratToRatRep_ratRepToRat_of_canonical a ha_can,
        ratToRatRep_ratRepToRat_of_canonical b hb_can, hb_add_eq]
      dsimp only [k, uCode, wLo] at ha_false hwHi2
      simp only [ha_can, hb_can, hchk, hwHi1, ha_false, Bool.not_false, Bool.true_and]
      exact hwHi2
    · rintro ⟨i, hi⟩
      obtain ⟨z0, hz0⟩ := hi 0
      dsimp [R_alg] at hz0
      unfold checkAlgRateStep checkAlgRateBody at hz0
      dsimp only at hz0
      let pi := Nat.unpair i
      let cs := decodeNatList pi.1
      cases hd : decodeLossTableData x with
      | none => simp [hd] at hz0
      | some d =>
        cases hda : decodeRatRep (Nat.unpair (Nat.unpair i).2).1 with
        | none => simp [hd, hda] at hz0
        | some a =>
          cases hdb : decodeRatRep (Nat.unpair (Nat.unpair i).2).2 with
          | none => simp [hd, hda, hdb] at hz0
          | some b =>
            simp only [hd, hda, hdb, Bool.and_eq_true, Bool.not_eq_true'] at hz0
            rcases hz0 with ⟨⟨⟨⟨⟨ha_can, hb_can⟩, hchk⟩, _⟩, _⟩, _⟩
            obtain ⟨T, hT, _⟩ := decodeLossTableData_some_imp x d hd
            have hdec_T : decodeLossTableData (encodeLossTable T) = some d := by
              rw [← hT]; exact hd
            obtain ⟨hPne, habR, hPaR, hPbR, _⟩ := checkStrictIncIntPoly_sound cs a b hchk
            have ha_le : (ratRepToRat a : ℝ) ≤ R_J T D hD0.le := by
              by_contra hlt
              push Not at hlt
              obtain ⟨wLo, hwLo⟩ := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ d hdec_T).mp hlt
              obtain ⟨z', hz'⟩ := hi (Nat.pair 0 (Nat.pair 0 wLo))
              dsimp [R_alg] at hz'
              unfold checkAlgRateStep checkAlgRateBody at hz'
              rw [hd] at hz'
              dsimp only at hz'
              rw [hda] at hz'
              dsimp only at hz'
              rw [hdb] at hz'
              dsimp only at hz'
              simp only [Nat.unpair_pair] at hz'
              rw [ratToRatRep_ratRepToRat_of_canonical a ha_can] at hwLo
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz'
              rw [hwLo] at hz'
              exact Bool.false_ne_true hz'.1.2.symm
            have hb_ge : R_J T D hD0.le ≤ (ratRepToRat b : ℝ) := by
              by_contra hgt
              push Not at hgt
              obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
              obtain ⟨z', hz'⟩ := hi (Nat.pair k 0)
              dsimp [R_alg] at hz'
              unfold checkAlgRateStep checkAlgRateBody at hz'
              rw [hd] at hz'
              dsimp only at hz'
              rw [hda] at hz'
              dsimp only at hz'
              rw [hdb] at hz'
              dsimp only at hz'
              simp only [Nat.unpair_pair] at hz'
              simp only [Bool.and_eq_true] at hz'
              have hb_add_eq : ratRepAdd b (false, 1, k + 1) =
                  ratToRatRep (ratRepToRat b + 1 / ((k + 1 : ℕ) : ℚ)) := by
                refine ratRepCanonical_eq_of_ratRepToRat_eq _ _ (ratRepAdd_canonical _ _)
                  (ratToRatRep_canonical _) ?_
                rw [ratRepToRat_add, ratRepToRat_ratToRatRep]
                simp [ratRepToRat]
              have hcov := hz'.1.1.2
              rw [hb_add_eq] at hcov
              have hlt := (R_J_lt_iff_exists_ratJCover T D hD0 hD1 _ d hdec_T).mpr ⟨_, hcov⟩
              have hlt' : R_J T D hD0.le < (ratRepToRat b : ℝ) + 1 / ((k : ℝ) + 1) := by
                simpa using hlt
              linarith
            have hroot : Polynomial.aeval (R_J T D hD0.le) (intCodeListToPoly cs) = 0 := by
              by_contra hne0
              have hP_cont : Continuous (fun r : ℝ =>
                  Polynomial.aeval r (intCodeListToPoly cs)) := by
                have hfun : (fun r : ℝ => Polynomial.aeval r (intCodeListToPoly cs)) =
                    fun r : ℝ => ∑ i ∈ Finset.range ((intCodeListToPoly cs).natDegree + 1),
                      (((intCodeListToPoly cs).coeff i : ℤ) : ℝ) * r ^ i := by
                  funext r
                  rw [Polynomial.aeval_eq_sum_range]
                  simp only [Algebra.smul_def, eq_intCast]
                rw [hfun]
                exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_pow i))
              rcases lt_or_gt_of_ne hne0 with hneg | hpos
              · have hRJ_lt_b : R_J T D hD0.le < (ratRepToRat b : ℝ) := by
                  rcases eq_or_lt_of_le hb_ge with hEq | hlt
                  · rw [hEq] at hneg
                    linarith
                  · exact hlt
                obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hP_cont.continuousAt
                  (-(Polynomial.aeval (R_J T D hD0.le) (intCodeListToPoly cs)) / 2) (by linarith)
                obtain ⟨u, hu_can, hu_gt, hu_lt⟩ := exists_ratRep_between
                  (show R_J T D hD0.le < min (ratRepToRat b : ℝ) (R_J T D hD0.le + δ) from
                    lt_min hRJ_lt_b (by linarith))
                have hu_lt_b : (ratRepToRat u : ℝ) < (ratRepToRat b : ℝ) :=
                  lt_of_lt_of_le hu_lt (min_le_left _ _)
                have hau_le : ratRepLe a u = true := by
                  rw [ratRepLe_iff]
                  exact Rat.cast_le.mp (le_trans ha_le hu_gt.le)
                have hub_le : ratRepLe u b = true := by
                  rw [ratRepLe_iff]
                  exact Rat.cast_le.mp hu_lt_b.le
                have hu_dist : dist (ratRepToRat u : ℝ) (R_J T D hD0.le) < δ := by
                  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
                  have := lt_of_lt_of_le hu_lt (min_le_right _ _)
                  linarith
                have hPu_neg :
                    Polynomial.aeval (ratRepToRat u : ℝ) (intCodeListToPoly cs) < 0 := by
                  have hd := hδ hu_dist
                  rw [Real.dist_eq] at hd
                  have := (abs_sub_lt_iff.mp hd).1
                  linarith
                have hPu_lt : ratRepLt (evalIntCodePoly cs u) (false, 0, 1) = true := by
                  rw [ratRepLt_iff]
                  have hltR : (ratRepToRat (evalIntCodePoly cs u) : ℝ) <
                      (ratRepToRat (false, 0, 1) : ℝ) := by
                    rw [evalIntCodePoly_spec]
                    simpa [ratRepToRat] using hPu_neg
                  exact Rat.cast_lt.mp hltR
                obtain ⟨wLo, hwLo⟩ :=
                  (R_J_lt_iff_exists_ratJCover T D hD0 hD1 (ratRepToRat u) d hdec_T).mp hu_gt
                obtain ⟨z', hz'⟩ := hi (Nat.pair 0 (Nat.pair (encodeRat (ratRepToRat u)) wLo))
                dsimp [R_alg] at hz'
                unfold checkAlgRateStep checkAlgRateBody checkAlgRateU at hz'
                rw [hd] at hz'
                dsimp only at hz'
                rw [hda] at hz'
                dsimp only at hz'
                rw [hdb] at hz'
                dsimp only at hz'
                simp only [Nat.unpair_pair, decodeRatRep_encodeRat] at hz'
                rw [ratToRatRep_ratRepToRat_of_canonical u hu_can] at hz'
                rw [ratToRatRep_ratRepToRat_of_canonical u hu_can] at hwLo
                dsimp only [cs, pi] at hPu_lt
                simp only [Bool.and_eq_true, hu_can, hau_le, hub_le, and_self, ↓reduceIte,
                  hPu_lt, Bool.not_eq_true'] at hz'
                rw [hwLo] at hz'
                exact Bool.false_ne_true hz'.2.symm
              · have ha_lt_RJ : (ratRepToRat a : ℝ) < R_J T D hD0.le := by
                  rcases eq_or_lt_of_le ha_le with hEq | hlt
                  · rw [← hEq] at hpos
                    linarith
                  · exact hlt
                obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hP_cont.continuousAt
                  ((Polynomial.aeval (R_J T D hD0.le) (intCodeListToPoly cs)) / 2) (by linarith)
                obtain ⟨u, hu_can, hu_gt, hu_lt⟩ := exists_ratRep_between
                  (show max (ratRepToRat a : ℝ) (R_J T D hD0.le - δ) < R_J T D hD0.le from
                    max_lt ha_lt_RJ (by linarith))
                have ha_lt_u : (ratRepToRat a : ℝ) < (ratRepToRat u : ℝ) :=
                  lt_of_le_of_lt (le_max_left _ _) hu_gt
                have hau_le : ratRepLe a u = true := by
                  rw [ratRepLe_iff]
                  exact Rat.cast_le.mp ha_lt_u.le
                have hub_le : ratRepLe u b = true := by
                  rw [ratRepLe_iff]
                  exact Rat.cast_le.mp (le_trans hu_lt.le hb_ge)
                have hu_dist : dist (ratRepToRat u : ℝ) (R_J T D hD0.le) < δ := by
                  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hu_lt)]
                  have := lt_of_le_of_lt (le_max_right _ _) hu_gt
                  linarith
                have hPu_pos :
                    0 < Polynomial.aeval (ratRepToRat u : ℝ) (intCodeListToPoly cs) := by
                  have hd := hδ hu_dist
                  rw [Real.dist_eq] at hd
                  have := (abs_sub_lt_iff.mp hd).2
                  linarith
                have hPu_nlt : ratRepLt (evalIntCodePoly cs u) (false, 0, 1) = false := by
                  rw [Bool.eq_false_iff, ne_eq, ratRepLt_iff]
                  intro hbad
                  have hbadR := (Rat.cast_lt (K := ℝ)).mpr hbad
                  rw [evalIntCodePoly_spec] at hbadR
                  have h0 : (ratRepToRat (false, 0, 1) : ℝ) = 0 := by simp [ratRepToRat]
                  rw [h0] at hbadR
                  linarith
                have hPu_gt : ratRepLt (false, 0, 1) (evalIntCodePoly cs u) = true := by
                  rw [ratRepLt_iff]
                  have hgtR : (ratRepToRat (false, 0, 1) : ℝ) <
                      (ratRepToRat (evalIntCodePoly cs u) : ℝ) := by
                    rw [evalIntCodePoly_spec]
                    simpa [ratRepToRat] using hPu_pos
                  exact Rat.cast_lt.mp hgtR
                obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hu_lt)
                obtain ⟨z', hz'⟩ := hi (Nat.pair k (Nat.pair (encodeRat (ratRepToRat u)) 0))
                dsimp [R_alg] at hz'
                unfold checkAlgRateStep checkAlgRateBody checkAlgRateU at hz'
                rw [hd] at hz'
                dsimp only at hz'
                rw [hda] at hz'
                dsimp only at hz'
                rw [hdb] at hz'
                dsimp only at hz'
                simp only [Nat.unpair_pair, decodeRatRep_encodeRat] at hz'
                rw [ratToRatRep_ratRepToRat_of_canonical u hu_can] at hz'
                dsimp only [cs, pi] at hPu_nlt hPu_gt
                simp only [Bool.and_eq_true, hu_can, hau_le, hub_le, and_self, ↓reduceIte, hPu_nlt,
                  Bool.false_eq_true, hPu_gt] at hz'
                have hu_add_eq : ratRepAdd u (false, 1, k + 1) =
                    ratToRatRep (ratRepToRat u + 1 / ((k + 1 : ℕ) : ℚ)) := by
                  refine ratRepCanonical_eq_of_ratRepToRat_eq _ _ (ratRepAdd_canonical _ _)
                    (ratToRatRep_canonical _) ?_
                  rw [ratRepToRat_add, ratRepToRat_ratToRatRep]
                  simp [ratRepToRat]
                have hcov := hz'.2
                rw [hu_add_eq] at hcov
                have hlt := (R_J_lt_iff_exists_ratJCover T D hD0 hD1
                  (ratRepToRat u + 1 / ((k + 1 : ℕ) : ℚ)) d hdec_T).mpr
                  ⟨(Nat.unpair z').2, hcov⟩
                have hlt' : R_J T D hD0.le < (ratRepToRat u : ℝ) + 1 / ((k : ℝ) + 1) := by
                  simpa using hlt
                linarith
            refine ⟨T, hT, Polynomial.map (algebraMap ℤ ℚ) (intCodeListToPoly cs), ?_, ?_⟩
            · exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr hPne
            · rw [Polynomial.aeval_map_algebraMap]
              exact hroot
  have halg_sigma03 : Sigma03 mathlibComputableModel (AlgebraicRateSet D hD0.le) :=
    ⟨R_alg, primrec_to_compPred4 hR_alg_prim, halg_spec⟩
  exact ⟨hcomp_sigma03, hrat_sigma03, halg_sigma03⟩

/-! ## Section 3: Unconditional Bounded-Alphabet Decidability (§18.6) -/


end ArithmeticHierarchyUpper

end UMT2
