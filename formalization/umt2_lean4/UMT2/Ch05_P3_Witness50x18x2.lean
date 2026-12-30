/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch03_HypergraphAndNonAdditivity
public import UMT2.Ch05_P1_BinaryLift
public import UMT2.Ch05_P2_TwoActionAnd100x30x3
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Field
/-!
# UMT-2 Chapter 5 (Part 3): Two-Price `50 × 18 × 2` Witness & Restricted Minimality
-/
@[expose] public section
namespace UMT2
open scoped BigOperators
/-! ## Section 4: Two-Price `50 × 18 × 2` Witness & Restricted Minimality (§19.6) -/
section Witness50x18x2

/-- Canonical encoding of the 10 two-element subsets of `Fin 5` (`0..9`). -/
def mark5Pair (u : Fin 10) : Fin 5 × Fin 5 :=
  match u.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
  | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)
def mark5HasBit (u : Fin 10) (b : Fin 5) : Bool :=
  decide (b = (mark5Pair u).1 ∨ b = (mark5Pair u).2)
private lemma mark5HasBit_sep (u1 u2 : Fin 10) (hne : u1 ≠ u2) :
    ∃ b : Fin 5, mark5HasBit u1 b = true ∧ mark5HasBit u2 b = false := by
  fin_cases u1 <;> fin_cases u2 <;>
    first | exact absurd rfl hne |
      exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
      exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩

/-- Question descriptor for the 13 mark questions (`0..12` corresponding to `q = 5..17`). -/
def markQSpec (k : Fin 13) : (Fin 5 × Fin 5) × Option (Fin 5 × Fin 5) :=
  match k.1 with
  | 0 => ((0, 0), some (1, 2)) | 1 => ((0, 1), some (1, 3)) | 2 => ((1, 0), some (2, 2))
  | 3 => ((1, 1), some (2, 3)) | 4 => ((2, 0), some (3, 2)) | 5 => ((2, 1), some (3, 3))
  | 6 => ((3, 0), some (4, 2)) | 7 => ((3, 1), some (4, 3)) | 8 => ((4, 0), some (0, 2))
  | 9 => ((4, 1), some (0, 3)) | 10 => ((0, 4), some (1, 4)) | 11 => ((2, 4), some (3, 4))
  | _ => ((4, 4), none)
private lemma markQSpec_covers (i : Fin 5) (b : Fin 5) :
    ∃ k : Fin 13, (markQSpec k).1 = (i, b) ∨ (markQSpec k).2 = some (i, b) := by
  fin_cases i <;> fin_cases b <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
      exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ |
      exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩ |
      exact ⟨9, by decide⟩ | exact ⟨10, by decide⟩ | exact ⟨11, by decide⟩ | exact ⟨12, by decide⟩
private lemma markQSpec_support (k : Fin 13) (i b : Fin 5)
    (h : (markQSpec k).1 = (i, b) ∨ (markQSpec k).2 = some (i, b)) :
    (markQSpec k).1.1 = i ∨
      ∃ j : Fin 5, (markQSpec k).1.1 = j ∧ (markQSpec k).2 = some (i, b) ∧ i.1 = (j.1 + 1) % 5 := by
  fin_cases k <;> fin_cases i <;> fin_cases b <;> simp_all [markQSpec]
private lemma markQSpec_adj_pair (k : Fin 13) :
    ∃ j : Fin 5, ((markQSpec k).1.1 = j) ∧
      (∀ p, (markQSpec k).2 = some p → p.1 = ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩) := by
  fin_cases k <;> simp [markQSpec]
private lemma markQSpec_distinct_groups (k : Fin 13) :
    ∀ p, (markQSpec k).2 = some p → (markQSpec k).1.1 ≠ p.1 := by
  fin_cases k <;> simp [markQSpec]

/-- Two-price `{1/2, 1}` witness table `50 × 18 × 2` of §19.6. -/
def table50 : LossTable where
  X := 50; Q := 18; A := 2; hX := by decide
  hQ := by decide
  hA := by decide
  c x' q' a' :=
    let iu := (finProdEquiv 5 10).symm x'; let i := iu.1; let u := iu.2
    if hq : q'.1 < 5 then
      if (i.1 = q'.1 ∧ a'.1 = 0) ∨ (i.1 = (q'.1 + 1) % 5 ∧ a'.1 = 1) then 1 else 0
    else
      let k : Fin 13 := ⟨q'.1 - 5, by have := q'.2; omega⟩; let sp := markQSpec k
      let bitOpt : Option (Fin 5) :=
        if sp.1.1 = i then some sp.1.2
        else match sp.2 with
          | some p => if p.1 = i then some p.2 else none
          | none => none
      match bitOpt with
      | none => 0
      | some b =>
        if mark5HasBit u b then (if a'.1 = 0 then 1 else 0)
        else (if a'.1 = 1 then 1 / 2 else 0)
  h_bounds := fun x' q' a' => by
    dsimp; by_cases hq : q'.1 < 5
    · simp only [hq, ↓reduceDIte]; split_ifs <;> norm_num
    · simp only [hq, ↓reduceDIte]; split <;> [norm_num; (split_ifs <;> norm_num)]
  h_row_min := fun x' q' => by
    let iu := (finProdEquiv 5 10).symm x'; let i := iu.1; let u := iu.2
    by_cases hq : q'.1 < 5
    · by_cases hij : i.1 = q'.1
      · refine ⟨⟨1, by decide⟩, ?_⟩
        have hne : i.1 ≠ (q'.1 + 1) % 5 := by omega
        dsimp [iu, i] at hne; dsimp; simp [hq, hne]
      · refine ⟨⟨0, by decide⟩, ?_⟩
        dsimp [iu, i] at hij; dsimp; simp [hq, hij]
    · let k : Fin 13 := ⟨q'.1 - 5, by have := q'.2; omega⟩
      let sp := markQSpec k
      let bitOpt : Option (Fin 5) :=
        if sp.1.1 = i then some sp.1.2
        else match sp.2 with
          | some p => if p.1 = i then some p.2 else none
          | none => none
      cases hopt : bitOpt with
      | none =>
        refine ⟨⟨0, by decide⟩, ?_⟩
        dsimp only [bitOpt, sp, k, i, iu] at hopt
        dsimp only; simp only [hq, ↓reduceDIte]; rw [hopt]
      | some b =>
        dsimp only [bitOpt, sp, k, i, iu] at hopt
        by_cases hb : mark5HasBit u b = true
        · refine ⟨⟨1, by decide⟩, ?_⟩
          dsimp only [u, iu] at hb
          dsimp only; simp only [hq, ↓reduceDIte]; rw [hopt]; simp [hb]
        · refine ⟨⟨0, by decide⟩, ?_⟩
          dsimp only [u, iu] at hb
          have hbf : mark5HasBit ((finProdEquiv 5 10).symm x').2 b = false :=
            Bool.eq_false_iff.mpr hb
          dsimp only; simp only [hq, ↓reduceDIte]; rw [hopt]; simp [hbf]

lemma table50_X : table50.X = 50 := rfl
lemma table50_Q : table50.Q = 18 := rfl
lemma table50_A : table50.A = 2 := rfl

lemma table50_c_apply (x' : Fin table50.X) (q' : Fin table50.Q)
    (a' : Fin table50.A) :
    table50.c x' q' a' =
      (let iu := (finProdEquiv 5 10).symm (Fin.cast table50_X x')
       let i := iu.1; let u := iu.2
       if hq : q'.1 < 5 then
         if (i.1 = q'.1 ∧ a'.1 = 0) ∨ (i.1 = (q'.1 + 1) % 5 ∧ a'.1 = 1) then (1 : ℚ) else 0
       else
         let k : Fin 13 := ⟨q'.1 - 5, by have : q'.1 < 18 := q'.2; omega⟩
         let sp := markQSpec k
         let bitOpt : Option (Fin 5) :=
           if sp.1.1 = i then some sp.1.2
           else match sp.2 with
             | some p => if p.1 = i then some p.2 else none
             | none => none
         match bitOpt with
         | none => (0 : ℚ)
         | some b =>
           if mark5HasBit u b then (if a'.1 = 0 then (1 : ℚ) else 0)
           else (if a'.1 = 1 then (1 / 2 : ℚ) else 0)) := rfl

private lemma fin_t50A_cases (a : Fin table50.A) : a.1 = 0 ∨ a.1 = 1 := by
  have : a.1 < 2 := a.2; omega

/-- One-price `{0, 1}` control obtained from `table50` by replacing `1/2 ↦ 1`. -/
private lemma sum_t50_A (f : Fin table50.A → ℝ) :
    (∑ a : Fin table50.A, f a) =
      f ⟨0, by rw [table50_A]; decide⟩ + f ⟨1, by rw [table50_A]; decide⟩ :=
  sum_fin_eq_two table50_A f

def table50OnePrice : LossTable where
  X := 50; Q := 18; A := 2; hX := by decide
  hQ := by decide
  hA := by decide
  c x q a :=
    if table50.c (Fin.cast table50_X.symm x) (Fin.cast table50_Q.symm q)
        (Fin.cast table50_A.symm a) = 0 then 0 else 1
  h_bounds := fun _ _ _ => by split_ifs <;> norm_num
  h_row_min := fun x q => by
    obtain ⟨a, ha⟩ := table50.h_row_min (Fin.cast table50_X.symm x)
      (Fin.cast table50_Q.symm q)
    refine ⟨Fin.cast table50_A a, ?_⟩
    have hcast : Fin.cast table50_A.symm (Fin.cast table50_A a) = a := Fin.ext rfl
    split_ifs with h
    · rfl
    · exact absurd ((congrArg (table50.c (Fin.cast table50_X.symm x)
        (Fin.cast table50_Q.symm q)) hcast).trans ha) h

lemma table50OnePrice_X : table50OnePrice.X = 50 := rfl
lemma table50OnePrice_Q : table50OnePrice.Q = 18 := rfl
lemma table50OnePrice_A : table50OnePrice.A = 2 := rfl

lemma table50OnePrice_c_apply (x : Fin table50OnePrice.X) (q : Fin table50OnePrice.Q)
    (a : Fin table50OnePrice.A) :
    table50OnePrice.c x q a =
      if table50.c (Fin.cast (table50OnePrice_X.trans table50_X.symm) x)
          (Fin.cast (table50OnePrice_Q.trans table50_Q.symm) q)
          (Fin.cast (table50OnePrice_A.trans table50_A.symm) a) = 0 then 0 else 1 := by
  have hx : Fin.cast table50_X.symm (Fin.cast table50OnePrice_X x) =
      Fin.cast (table50OnePrice_X.trans table50_X.symm) x := Fin.ext rfl
  have hq : Fin.cast table50_Q.symm (Fin.cast table50OnePrice_Q q) =
      Fin.cast (table50OnePrice_Q.trans table50_Q.symm) q := Fin.ext rfl
  have ha : Fin.cast table50_A.symm (Fin.cast table50OnePrice_A a) =
      Fin.cast (table50OnePrice_A.trans table50_A.symm) a := Fin.ext rfl
  change (if table50.c (Fin.cast table50_X.symm (Fin.cast table50OnePrice_X x))
      (Fin.cast table50_Q.symm (Fin.cast table50OnePrice_Q q))
      (Fin.cast table50_A.symm (Fin.cast table50OnePrice_A a)) = 0 then 0 else 1) = _
  rw [hx, hq, ha]

private lemma table50OnePrice_c_raw (x : Fin 50) (q : Fin 18) (a : Fin 2) :
    table50OnePrice.c (Fin.cast table50OnePrice_X.symm x)
      (Fin.cast table50OnePrice_Q.symm q) (Fin.cast table50OnePrice_A.symm a) =
      if table50.c (Fin.cast table50_X.symm x) (Fin.cast table50_Q.symm q)
        (Fin.cast table50_A.symm a) = 0 then 0 else 1 := by
  rw [table50OnePrice_c_apply]
  have hx : Fin.cast (table50OnePrice_X.trans table50_X.symm)
      (Fin.cast table50OnePrice_X.symm x) = Fin.cast table50_X.symm x := Fin.ext rfl
  have hq : Fin.cast (table50OnePrice_Q.trans table50_Q.symm)
      (Fin.cast table50OnePrice_Q.symm q) = Fin.cast table50_Q.symm q := Fin.ext rfl
  have ha : Fin.cast (table50OnePrice_A.trans table50_A.symm)
      (Fin.cast table50OnePrice_A.symm a) = Fin.cast table50_A.symm a := Fin.ext rfl
  rw [hx, hq, ha]

private lemma fin_t50OP_A_cases (a : Fin table50OnePrice.A) : a.1 = 0 ∨ a.1 = 1 := by
  have : a.1 < 2 := a.2; omega

private lemma table50_mark_row_val (k : Fin 13) (i : Fin 5) (u : Fin 10) (a : Fin 2) :
    let q' : Fin 18 := ⟨k.1 + 5, by omega⟩; let sp := markQSpec k
    table50.c (Fin.cast table50_X.symm (finProdEquiv 5 10 (i, u)))
        (Fin.cast table50_Q.symm q') (Fin.cast table50_A.symm a) =
      if sp.1.1 = i then if mark5HasBit u sp.1.2 then (if a.1 = 0 then 1 else 0)
        else (if a.1 = 1 then 1 / 2 else 0)
      else match sp.2 with
        | some p =>
          if p.1 = i then if mark5HasBit u p.2 then (if a.1 = 0 then 1 else 0)
            else (if a.1 = 1 then 1 / 2 else 0)
          else 0
        | none => 0 := by
  intro q' sp; rw [table50_c_apply]
  have hx : Fin.cast table50_X (Fin.cast table50_X.symm (finProdEquiv 5 10 (i, u))) =
      finProdEquiv 5 10 (i, u) := Fin.ext rfl
  dsimp only; rw [hx, (finProdEquiv 5 10).symm_apply_apply]
  have hnq : ¬ (Fin.cast table50_Q.symm q').1 < 5 := by simp [q']
  have hk_eq : (⟨(Fin.cast table50_Q.symm q').1 - 5, by
      have : (Fin.cast table50_Q.symm q').1 < 18 := (Fin.cast table50_Q.symm q').2
      omega⟩ : Fin 13) = k := by
    ext; simp [q']
  simp only [hnq, ↓reduceDIte, hk_eq]
  simp only [Fin.val_cast]; dsimp [sp]
  by_cases h1 : (markQSpec k).1.1 = i
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    cases h2 : (markQSpec k).2 with
    | none => rfl
    | some p => by_cases hp : p.1 = i <;> simp only [hp, ↓reduceIte]

private lemma table50_edge_sep (i : Fin 5) (u1 u2 : Fin 10)
    (l : Fin 50 → ℝ) (hl : IsUpperVector table50 1 (fun w => l ⟨(w 0).1, table50_X ▸ (w 0).2⟩)) :
    1 ≤ l (finProdEquiv 5 10 (i, u1)) +
      l (finProdEquiv 5 10 (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, u2)) := by
  let i1 : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
  let wa : Fin table50.X := Fin.cast table50_X.symm (finProdEquiv 5 10 (i, u1))
  let wb : Fin table50.X := Fin.cast table50_X.symm (finProdEquiv 5 10 (i1, u2))
  have hne_i : i ≠ i1 := fun h => by have := Fin.ext_iff.mp h; dsimp [i1] at this; omega
  have hne_w : wa ≠ wb := fun h =>
    hne_i (Prod.ext_iff.mp ((finProdEquiv 5 10).injective (Fin.ext (congrArg Fin.val h)))).1
  let q : Fin table50.Q := ⟨i.1, by rw [table50_Q]; omega⟩
  have hlb := one_letter_two_point_lb table50 wa wb hne_w (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) q _ hl fun act => by
    have hq5 : q.1 < 5 := i.2; have hnq : q.1 ≠ (q.1 + 1) % 5 := by dsimp [q]; omega
    have hca : table50.c wa q act = if act.1 = 0 then 1 else 0 := by
      rw [table50_c_apply]
      have hwa : Fin.cast table50_X wa = finProdEquiv 5 10 (i, u1) := Fin.ext rfl
      dsimp only; rw [hwa, (finProdEquiv 5 10).symm_apply_apply]
      simp [hq5, show i.1 = q.1 from rfl, hnq]
    have hcb : table50.c wb q act = if act.1 = 1 then 1 else 0 := by
      rw [table50_c_apply]
      have hwb : Fin.cast table50_X wb = finProdEquiv 5 10 (i1, u2) := Fin.ext rfl
      dsimp only; rw [hwb, (finProdEquiv 5 10).symm_apply_apply]
      simp [hq5, show i1.1 = (q.1 + 1) % 5 from rfl, hnq.symm]
    rw [hca, hcb]
    rcases fin_t50A_cases act with ha0 | ha0
    · simp [ha0]
    · simp [ha0]
  have hwa_eq : (⟨wa.1, table50_X ▸ wa.2⟩ : Fin 50) = finProdEquiv 5 10 (i, u1) := Fin.ext rfl
  have hwb_eq : (⟨wb.1, table50_X ▸ wb.2⟩ : Fin 50) = finProdEquiv 5 10 (i1, u2) := Fin.ext rfl
  dsimp only at hlb; rw [hwa_eq, hwb_eq] at hlb; linarith

private lemma table50_mark_sep (i : Fin 5) (u1 u2 : Fin 10) (hne : u1 ≠ u2)
    (l : Fin 50 → ℝ) (hl : IsUpperVector table50 1 (fun w => l ⟨(w 0).1, table50_X ▸ (w 0).2⟩)) :
    1 ≤ l (finProdEquiv 5 10 (i, u1)) + 2 * l (finProdEquiv 5 10 (i, u2)) := by
  obtain ⟨b, hb1, hb2⟩ := mark5HasBit_sep u1 u2 hne; obtain ⟨k, hk⟩ := markQSpec_covers i b
  let q : Fin 18 := ⟨k.1 + 5, by omega⟩
  let qT : Fin table50.Q := Fin.cast table50_Q.symm q
  let wa : Fin table50.X := Fin.cast table50_X.symm (finProdEquiv 5 10 (i, u1))
  let wb : Fin table50.X := Fin.cast table50_X.symm (finProdEquiv 5 10 (i, u2))
  have hne_w : wa ≠ wb := fun h =>
    hne (Prod.ext_iff.mp ((finProdEquiv 5 10).injective (Fin.ext (congrArg Fin.val h)))).2
  have hca : ∀ a : Fin table50.A, table50.c wa qT a = if a.1 = 0 then 1 else 0 := fun a => by
    let a2 : Fin 2 := Fin.cast table50_A a
    have ha' : a = Fin.cast table50_A.symm a2 := Fin.ext rfl
    rw [ha', table50_mark_row_val]; simp only [Fin.val_cast]
    rcases hk with hk1 | hk2
    · simp only [congrArg Prod.fst hk1, congrArg Prod.snd hk1, eq_true hb1, ↓reduceIte]
    · have hne1 : (markQSpec k).1.1 ≠ i := fun h =>
        markQSpec_distinct_groups k (i, b) hk2 (by rw [h])
      simp only [eq_false hne1, hk2, eq_true hb1, ↓reduceIte]
  have hcb : ∀ a : Fin table50.A, table50.c wb qT a = if a.1 = 1 then 1 / 2 else 0 := fun a => by
    let a2 : Fin 2 := Fin.cast table50_A a
    have ha' : a = Fin.cast table50_A.symm a2 := Fin.ext rfl
    have hb2f : (mark5HasBit u2 b = true) = False :=
      eq_false (fun h => Bool.noConfusion (hb2.symm.trans h))
    rw [ha', table50_mark_row_val]; simp only [Fin.val_cast]
    rcases hk with hk1 | hk2
    · simp only [congrArg Prod.fst hk1, congrArg Prod.snd hk1, hb2f, ↓reduceIte]
    · have hne1 : (markQSpec k).1.1 ≠ i := fun h =>
        markQSpec_distinct_groups k (i, b) hk2 (by rw [h])
      simp only [eq_false hne1, hk2, hb2f, ↓reduceIte]
  have hlb := one_letter_two_point_lb table50 wa wb hne_w (1 / 3) (2 / 3) (1 / 3)
    (by norm_num) (by norm_num) (by norm_num) qT _ hl fun act => by
    rw [hca act, hcb act]
    rcases fin_t50A_cases act with ha0 | ha0
    · simp [ha0]
    · simp [ha0]; norm_num
  have hwa_eq : (⟨wa.1, table50_X ▸ wa.2⟩ : Fin 50) = finProdEquiv 5 10 (i, u1) := Fin.ext rfl
  have hwb_eq : (⟨wb.1, table50_X ▸ wb.2⟩ : Fin 50) = finProdEquiv 5 10 (i, u2) := Fin.ext rfl
  dsimp only at hlb; rw [hwa_eq, hwb_eq] at hlb; linarith

private def table50_q_supp (q : Fin 18) : Fin 5 × Option (Fin 5) :=
  if hq : q.1 < 5 then (⟨q.1, hq⟩, some ⟨(q.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩)
  else let km : Fin 13 := ⟨q.1 - 5, by have := q.2; omega⟩
       ((markQSpec km).1.1, ((markQSpec km).2).map Prod.fst)

private lemma table50_mark_s13_ub (q' : Fin table50.Q) (u' : Fin table50.X)
    (hnq : ¬ q'.1 < 5) :
    let iu := (finProdEquiv 5 10).symm (Fin.cast table50_X u')
    let jq := (table50_q_supp (Fin.cast table50_Q q')).1.1
    ∑ a : Fin table50.A, (if a.1 = 0 then (1 / 3 : ℝ) else 2 / 3) * (table50.c u' q' a : ℝ) ≤
      if iu.1.1 = jq ∨ iu.1.1 = (jq + 1) % 5 then (1 / 3 : ℝ) else 0 := by
  let iu := (finProdEquiv 5 10).symm (Fin.cast table50_X u')
  have hq18 : q'.1 < 18 := table50_Q ▸ q'.2
  let km : Fin 13 := ⟨q'.1 - 5, by omega⟩
  have hj : (table50_q_supp (Fin.cast table50_Q q')).1 = (markQSpec km).1.1 ∧
      ∀ p, (markQSpec km).2 = some p →
        p.1.1 = ((table50_q_supp (Fin.cast table50_Q q')).1.1 + 1) % 5 := by
    dsimp only [table50_q_supp]
    split_ifs with h
    · exact absurd h hnq
    · change (markQSpec km).1.1 = (markQSpec km).1.1 ∧
          ∀ p, (markQSpec km).2 = some p → p.1.1 = ((markQSpec km).1.1.1 + 1) % 5
      obtain ⟨j, hj1, hj2⟩ := markQSpec_adj_pair km
      have hj1v : (markQSpec km).1.1.1 = j.1 := congrArg Fin.val hj1
      exact ⟨rfl, fun p hp => by rw [hj1v]; exact congrArg Fin.val (hj2 p hp)⟩
  have hrow : ∀ a : Fin 2, table50.c u' q' (Fin.cast table50_A.symm a) =
      table50.c (Fin.cast table50_X.symm (finProdEquiv 5 10 iu))
        (Fin.cast table50_Q.symm ⟨km.1 + 5, by omega⟩) (Fin.cast table50_A.symm a) := fun a => by
    have hu_eq : u' = Fin.cast table50_X.symm (finProdEquiv 5 10 iu) := by
      ext; simp [iu, (finProdEquiv 5 10).apply_symm_apply]
    have hq_eq' : q' = Fin.cast table50_Q.symm ⟨km.1 + 5, by omega⟩ := by
      ext; simp [km]; omega
    rw [← hu_eq, ← hq_eq']
  have h10 : ¬ ((1 : ℕ) = 0) := by decide
  have h0_eq : (⟨0, by rw [table50_A]; decide⟩ : Fin table50.A) =
      Fin.cast table50_A.symm ⟨0, by decide⟩ := Fin.ext rfl
  have h1_eq : (⟨1, by rw [table50_A]; decide⟩ : Fin table50.A) =
      Fin.cast table50_A.symm ⟨1, by decide⟩ := Fin.ext rfl
  rw [sum_t50_A]; simp only [h10, ↓reduceIte]
  rw [h0_eq, h1_eq]
  have hrow0 := hrow ⟨0, by decide⟩; have hrow1 := hrow ⟨1, by decide⟩
  rw [table50_mark_row_val] at hrow0 hrow1
  rw [hrow0, hrow1]
  by_cases h1 : (markQSpec km).1.1 = ((finProdEquiv 5 10).symm (Fin.cast table50_X u')).1
  · have hi_eq : ((finProdEquiv 5 10).symm (Fin.cast table50_X u')).1.1 =
        (table50_q_supp (Fin.cast table50_Q q')).1.1 := by
      rw [← h1, hj.1]
    by_cases hb : mark5HasBit ((finProdEquiv 5 10).symm (Fin.cast table50_X u')).2
        (markQSpec km).1.2 = true <;>
      (simp [h1, hi_eq, hb]; norm_num)
  · cases h2 : (markQSpec km).2 with
    | none => simp [h1]; split_ifs <;> norm_num
    | some p =>
      by_cases hp : p.1 = ((finProdEquiv 5 10).symm (Fin.cast table50_X u')).1
      · have hi_eq : ((finProdEquiv 5 10).symm (Fin.cast table50_X u')).1.1 =
            ((table50_q_supp (Fin.cast table50_Q q')).1.1 + 1) % 5 := by
          rw [← hp]; exact hj.2 p h2
        by_cases hb : mark5HasBit ((finProdEquiv 5 10).symm (Fin.cast table50_X u')).2
            p.2 = true <;>
          (simp [h1, hp, hi_eq, hb]; norm_num)
      · simp [h1, hp]; split_ifs <;> norm_num

lemma table50_S1_eq (s : ℝ) (hs : 0 ≤ s) : let z := (2 : ℝ) ^ (s / 3)
    z * V_b table50 1 s = max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) := by
  intro z; have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz; apply le_antisymm
  · refine five_cycle_Vb1_le_of_group table50 10 (by decide) table50_X hs
      (fun i a b l0 hl0 => table50_edge_sep i a b l0 hl0) ?_
    intro l0 hl0_nn hl0 i _uMin_val hi
    let uMin := Finset.univ.inf' (fin_univ_nonempty (by decide : 0 < 10))
      (fun u : Fin 10 => l0 (finProdEquiv 5 10 (i, u)))
    have hmin_le : uMin ≤ 1 / 3 := hi
    obtain ⟨u0, _, hu0_eq⟩ := Finset.exists_mem_eq_inf'
      (fin_univ_nonempty (by decide : 0 < 10)) (fun u : Fin 10 => l0 (finProdEquiv 5 10 (i, u)))
    have hu0_m : l0 (finProdEquiv 5 10 (i, u0)) = uMin := hu0_eq.symm
    have hu0_nn : 0 ≤ uMin := by rw [← hu0_m]; exact hl0_nn _
    let S_er := (Finset.univ : Finset (Fin 10)).erase u0
    have hcard_er : S_er.card = 9 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_fin]
    have hsum_er : ∑ u ∈ S_er, z ^ (1 - 3 * l0 (finProdEquiv 5 10 (i, u))) ≤
        9 * z ^ (-2 + 6 * uMin) := by
      have hterm : ∀ u ∈ S_er, z ^ (1 - 3 * l0 (finProdEquiv 5 10 (i, u))) ≤
          z ^ (-2 + 6 * uMin) := fun u hu => by
        have hsep := table50_mark_sep i u u0 (Finset.mem_erase.mp hu).1 l0 hl0
        rw [hu0_m] at hsep; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
      simpa [Finset.sum_const, hcard_er, nsmul_eq_mul] using Finset.sum_le_sum hterm
    have hgrp : (∑ u : Fin 10, z ^ (1 - 3 * l0 (finProdEquiv 5 10 (i, u)))) / 10 ≤
        (z ^ (1 - 3 * uMin) + 9 * z ^ (-2 + 6 * uMin)) / 10 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0), hu0_m]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hb0 := rpow_curveB0_le hz hu0_nn hmin_le
    have hB0_le : curveB0 z ≤ max 1 (curveB0 z) := le_max_right _ _
    have h1m : 0 ≤ 1 - 3 * uMin := by linarith
    nlinarith
  · -- Lower bounds via explicit 1-letter upper vector families for `table50`
    have hV_half : z ^ (-(1 / 2 : ℝ)) ≤ z * V_b table50 1 s := by
      let lHalf : Fin 1 → Word table50.X (1 : ℕ+).1 → ℝ := fun _ _ => 1 / 2
      have hlHalf : IsUpperVector table50 1 (lHalf 0) := by
        refine (upperVector_duality table50 1 (lHalf 0)).mpr
          ⟨fun _ => by norm_num, fun _ => by norm_num [ch05_pnat_one_val], ?_⟩
        let sHalf : Simplex table50.A table50.hA :=
          ⟨fun _ => 1 / 2, fun _ => by norm_num, by rw [sum_t50_A]; norm_num⟩
        let s13_23 : Simplex table50.A table50.hA :=
          ⟨fun a => if a.1 = 0 then 1 / 3 else 2 / 3,
           fun _ => by split_ifs <;> norm_num,
           by rw [sum_t50_A]; norm_num⟩
        let dec : JDecoder table50 1 := fun q _ =>
          if (q 0).1 < 5 then sHalf else s13_23
        refine ⟨dec, fun w q => ?_⟩
        rw [ch05_fin_sum_pnat_one]
        dsimp [lHalf, dec]
        by_cases hq : (q 0).1 < 5
        · simp only [hq, ↓reduceIte, sHalf]
          rw [sum_t50_A, table50_c_apply, table50_c_apply]
          simp only [hq, ↓reduceDIte]
          have hne : (q 0).1 ≠ ((q 0).1 + 1) % 5 := by omega
          by_cases h1 : ((finProdEquiv 5 10).symm (Fin.cast table50_X (w 0))).1.1 = (q 0).1
          · simp [h1, hne]
          · by_cases h2 : ((finProdEquiv 5 10).symm (Fin.cast table50_X (w 0))).1.1 =
                ((q 0).1 + 1) % 5
            · simp [h2, hne.symm]
            · simp [h1, h2]
        · simp only [hq, ↓reduceIte, s13_23]
          refine le_trans (table50_mark_s13_ub (q 0) (w 0) hq) ?_; split_ifs <;> norm_num
      have hVb := V_b_ge_avg_of_upperVectors table50 1 hs Nat.one_pos lHalf
        (fun _ => hlHalf) ((2 : ℝ) ^ (-s * (1 / 2 : ℝ))) (fun _ => by simp [lHalf])
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      exact le_trans (le_of_eq (z_mul_neg_s_half s).symm) hmul
    have hV_A : curveA z ≤ z * V_b table50 1 s := by
      let lA : Fin 5 → Word table50.X (1 : ℕ+).1 → ℝ := fun k w =>
        let i := ((finProdEquiv 5 10).symm (Fin.cast table50_X (w 0))).1.1
        if i = k.1 ∨ i = (k.1 + 2) % 5 then 1 / 3 else 2 / 3
      have hlA : ∀ k, IsUpperVector table50 1 (lA k) := by
        intro k; refine (upperVector_duality table50 1 (lA k)).mpr
          ⟨fun _ => by dsimp [lA]; split_ifs <;> norm_num,
           fun _ => by dsimp [lA]; split_ifs <;> norm_num [ch05_pnat_one_val], ?_⟩
        let s13 : Simplex table50.A table50.hA :=
          ⟨fun a => if a.1 = 0 then 1 / 3 else 2 / 3,
           fun _ => by split_ifs <;> norm_num,
           by rw [sum_t50_A]; norm_num⟩
        let s23 : Simplex table50.A table50.hA :=
          ⟨fun a => if a.1 = 0 then 2 / 3 else 1 / 3,
           fun _ => by split_ifs <;> norm_num,
           by rw [sum_t50_A]; norm_num⟩
        let dec : JDecoder table50 1 := fun q _ =>
          if (q 0).1 < 5 then
            if ((q 0).1 + 1) % 5 = k.1 ∨ ((q 0).1 + 1) % 5 = (k.1 + 2) % 5 then s23 else s13
          else s13
        refine ⟨dec, fun w q => ?_⟩
        rw [ch05_fin_sum_pnat_one]
        dsimp [lA, dec]
        by_cases hq : (q 0).1 < 5
        · simp only [hq, ↓reduceIte]
          rw [sum_t50_A, table50_c_apply, table50_c_apply]
          simp only [hq, ↓reduceDIte]
          have hne_q : (q 0).1 ≠ ((q 0).1 + 1) % 5 := by omega
          by_cases hj0 : ((finProdEquiv 5 10).symm (Fin.cast table50_X (w 0))).1.1 = (q 0).1
          · by_cases hc : ((q 0).1 + 1) % 5 = k.1 ∨ ((q 0).1 + 1) % 5 = (k.1 + 2) % 5
            · have hnot : ¬ ((q 0).1 = k.1 ∨ (q 0).1 = (k.1 + 2) % 5) := by
                have hk5 := k.2; omega
              simp [hj0, hne_q, hc, s23, hnot]
            · simp [hj0, hne_q, hc, s13]; split_ifs <;> norm_num
          · by_cases hj1 : ((finProdEquiv 5 10).symm (Fin.cast table50_X (w 0))).1.1 =
                ((q 0).1 + 1) % 5
            · by_cases hc : ((q 0).1 + 1) % 5 = k.1 ∨ ((q 0).1 + 1) % 5 = (k.1 + 2) % 5
              · simp [hj1, hne_q.symm, hc, s23]
              · simp [hj1, hne_q.symm, hc, s13]
            · by_cases hc : ((q 0).1 + 1) % 5 = k.1 ∨ ((q 0).1 + 1) % 5 = (k.1 + 2) % 5
              · simp [hj0, hj1, hc, s23]; split_ifs <;> norm_num
              · simp [hj0, hj1, hc, s13]; split_ifs <;> norm_num
        · simp only [hq, ↓reduceIte, s13]
          refine le_trans (table50_mark_s13_ub (q 0) (w 0) hq) ?_; split_ifs <;> norm_num
      have hVb := V_b_ge_avg_of_upperVectors table50 1 hs (by decide) lA hlA
        ((2 * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) + 3 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ))) / 5)
        (fun w => by
          obtain ⟨i, hi⟩ :
              ∃ i : Fin 5, ((finProdEquiv 5 10).symm (Fin.cast table50_X (w 0))).1 = i := ⟨_, rfl⟩
          have hfin : ∑ k : Fin 5, (2 : ℝ) ^ (-s * lA k w) =
              2 * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) + 3 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) := by
            dsimp [lA]; rw [hi]; fin_cases i <;> simp [Fin.sum_univ_five] <;> ring
          rw [hfin]; norm_num)
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      rw [show z * ((2 * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) + 3 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ))) / 5) =
        (2 * (z * (2 : ℝ) ^ (-s * (1 / 3 : ℝ))) +
          3 * (z * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)))) / 5 by ring,
        z_mul_neg_s_13 s, z_mul_neg_s_23 s] at hmul
      refine le_trans (le_of_eq ?_) hmul; dsimp [curveA]; ring
    have hV_B : curveB z ≤ z * V_b table50 1 s := by
      let lB : Fin 50 → Word table50.X (1 : ℕ+).1 → ℝ := fun ku w =>
        let pku := (finProdEquiv 5 10).symm ku
        let iu := (finProdEquiv 5 10).symm (Fin.cast table50_X (w 0))
        if (iu.1.1 = pku.1.1 ∨ iu.1.1 = (pku.1.1 + 2) % 5) ∧ iu.2 = pku.2 then 0 else 1
      have hlB : ∀ ku, IsUpperVector table50 1 (lB ku) := by
        intro ku; refine (upperVector_duality table50 1 (lB ku)).mpr
          ⟨fun _ => by dsimp [lB]; split_ifs <;> norm_num,
           fun _ => by dsimp [lB]; split_ifs <;> norm_num [ch05_pnat_one_val], ?_⟩
        let pku := (finProdEquiv 5 10).symm ku; let k := pku.1.1; let u0 := pku.2
        let s0 : Simplex table50.A table50.hA :=
          diracSimplex table50.hA ⟨0, by have : table50.A = 2 := rfl; omega⟩
        let s1 : Simplex table50.A table50.hA :=
          diracSimplex table50.hA ⟨1, by have : table50.A = 2 := rfl; omega⟩
        let dec : JDecoder table50 1 := fun q _ =>
          if hq : (q 0).1 < 5 then
            if ((q 0).1 + 1) % 5 = k ∨ ((q 0).1 + 1) % 5 = (k + 2) % 5 then s0 else s1
          else
            let km : Fin 13 := ⟨(q 0).1 - 5, by have hq18 : (q 0).1 < 18 := (q 0).2; omega⟩
            let sp := markQSpec km
            let bit : Fin 5 := if sp.1.1.1 = k ∨ sp.1.1.1 = (k + 2) % 5 then sp.1.2
              else match sp.2 with | some p => p.2 | none => 0
            if mark5HasBit u0 bit then s1 else s0
        refine ⟨dec, fun w q => ?_⟩
        · rw [ch05_fin_sum_pnat_one]
          let iu := (finProdEquiv 5 10).symm (Fin.cast table50_X (w 0)); dsimp [lB, dec]
          have hsum_dir : ∀ (a0 : Fin table50.A) (g : Fin table50.A → ℝ),
              (∑ a : Fin table50.A, (diracSimplex table50.hA a0).probs a * g a) = g a0 :=
            fun a0 g => by simp [diracSimplex]
          by_cases hprot : (iu.1.1 = k ∨ iu.1.1 = (k + 2) % 5) ∧ iu.2 = u0
          · have hprot_ite : ((iu.1.1 = k ∨ iu.1.1 = (k + 2) % 5) ∧ iu.2 = u0) = True :=
              eq_true hprot
            dsimp only [iu, k, u0, pku] at hprot_ite
            simp only [hprot_ite, ↓reduceIte]
            by_cases hq : (q 0).1 < 5
            · simp only [hq, ↓reduceDIte]
              have hk5 := pku.1.2
              have hne_pair : ¬ ((q 0).1 = k ∨ (q 0).1 = (k + 2) % 5) ∨
                  ¬ (((q 0).1 + 1) % 5 = k ∨ ((q 0).1 + 1) % 5 = (k + 2) % 5) := by omega
              by_cases h1 : ((q 0).1 + 1) % 5 = k ∨ ((q 0).1 + 1) % 5 = (k + 2) % 5
              · simp only [h1, ↓reduceIte, s0]
                rw [hsum_dir, table50_c_apply]
                have hne_j : iu.1.1 ≠ (q 0).1 := fun h => by
                  rcases hne_pair with hn | hn
                  · exact hn (h ▸ hprot.1)
                  · exact hn h1
                dsimp [iu] at hne_j; simp [hq, hne_j]
              · simp only [h1, ↓reduceIte, s1]
                rw [hsum_dir, table50_c_apply]
                have hne_j1 : iu.1.1 ≠ ((q 0).1 + 1) % 5 := fun h => h1 (h ▸ hprot.1)
                dsimp [iu] at hne_j1; simp [hq, hne_j1]
            · simp only [hq, ↓reduceDIte]; rw [sum_t50_A]
              let km : Fin 13 := ⟨(q 0).1 - 5, by have : (q 0).1 < 18 := (q 0).2; omega⟩
              let sp := markQSpec km
              let bit : Fin 5 := if sp.1.1.1 = k ∨ sp.1.1.1 = (k + 2) % 5 then sp.1.2
                else match sp.2 with | some p => p.2 | none => 0
              have hrow : ∀ a : Fin 2, table50.c (w 0) (q 0) (Fin.cast table50_A.symm a) =
                  table50.c (Fin.cast table50_X.symm (finProdEquiv 5 10 iu))
                    (Fin.cast table50_Q.symm ⟨km.1 + 5, by omega⟩)
                    (Fin.cast table50_A.symm a) := fun a => by
                have hw_eq : w 0 = Fin.cast table50_X.symm (finProdEquiv 5 10 iu) := by
                  ext; simp [iu, (finProdEquiv 5 10).apply_symm_apply]
                have hq_eq : q 0 = Fin.cast table50_Q.symm ⟨km.1 + 5, by omega⟩ := by
                  ext; simp [km]; omega
                rw [hw_eq, hq_eq]
              have hrow0 : table50.c (w 0) (q 0) (Fin.cast table50_A.symm ⟨0, by decide⟩) =
                  if (markQSpec km).1.1 = iu.1 then
                    if mark5HasBit iu.2 (markQSpec km).1.2 then 1 else 0
                  else match (markQSpec km).2 with
                    | some p => if p.1 = iu.1 then
                        if mark5HasBit iu.2 p.2 then 1 else 0 else 0
                    | none => 0 := by
                have h := hrow ⟨0, by decide⟩; rw [table50_mark_row_val] at h; simpa using h
              have hrow1 : table50.c (w 0) (q 0) (Fin.cast table50_A.symm ⟨1, by decide⟩) =
                  if (markQSpec km).1.1 = iu.1 then
                    if mark5HasBit iu.2 (markQSpec km).1.2 then 0 else 1 / 2
                  else match (markQSpec km).2 with
                    | some p => if p.1 = iu.1 then
                        if mark5HasBit iu.2 p.2 then 0 else 1 / 2 else 0
                    | none => 0 := by
                have h := hrow ⟨1, by decide⟩; rw [table50_mark_row_val] at h; simpa using h
              have h0_eq : (⟨0, by rw [table50_A]; decide⟩ : Fin table50.A) =
                  Fin.cast table50_A.symm ⟨0, by decide⟩ := Fin.ext rfl
              have h1_eq : (⟨1, by rw [table50_A]; decide⟩ : Fin table50.A) =
                  Fin.cast table50_A.symm ⟨1, by decide⟩ := Fin.ext rfl
              have h_zero : ∀ b_dec b0 : Fin 5, b_dec = b0 →
                  (if mark5HasBit u0 b_dec then s1 else s0).probs
                      (Fin.cast table50_A.symm ⟨0, by decide⟩) *
                    (Rat.cast (if mark5HasBit iu.2 b0 then (1 : ℚ) else 0) : ℝ) +
                  (if mark5HasBit u0 b_dec then s1 else s0).probs
                      (Fin.cast table50_A.symm ⟨1, by decide⟩) *
                    (Rat.cast (if mark5HasBit iu.2 b0 then (0 : ℚ) else 1 / 2) : ℝ) = 0 := by
                intro b_dec b0 hb0; rw [← hb0, hprot.2]
                by_cases hm : mark5HasBit u0 b_dec = true <;>
                  simp [hm, s0, s1, diracSimplex, Fin.ext_iff]
              rw [h0_eq, h1_eq, hrow0, hrow1]
              by_cases h1 : (markQSpec km).1.1 = iu.1
              · have hsp1 : (markQSpec km).1.1.1 = k ∨
                    (markQSpec km).1.1.1 = (k + 2) % 5 := by
                  rw [h1]; exact hprot.1
                have hbit_eq : bit = (markQSpec km).1.2 := by
                  dsimp [bit, sp]; simp [hsp1]
                dsimp only [bit, sp] at hbit_eq
                simp only [h1, ↓reduceIte]; exact le_of_eq (h_zero _ _ hbit_eq)
              · simp only [h1, ↓reduceIte]
                cases h2 : (markQSpec km).2 with
                | none => simp
                | some p =>
                  by_cases hp : p.1 = iu.1
                  · simp only [hp, ↓reduceIte]
                    have hnot1 : ¬ ((markQSpec km).1.1.1 = k ∨
                        (markQSpec km).1.1.1 = (k + 2) % 5) := by
                      obtain ⟨j, hj1, hj2⟩ := markQSpec_adj_pair km
                      have hp1 : p.1 = ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ := hj2 p h2
                      have hk5 := pku.1.2; have hj5 := j.2
                      have hi_eq : iu.1.1 = (j.1 + 1) % 5 := by
                        rw [← hp]; exact congrArg Fin.val hp1
                      have hsp_eq : (markQSpec km).1.1.1 = j.1 := congrArg Fin.val hj1
                      rw [hsp_eq]; have := hprot.1; rw [hi_eq] at this; omega
                    have hbit_eq : (if (markQSpec km).1.1.1 = k ∨
                        (markQSpec km).1.1.1 = (k + 2) % 5 then (markQSpec km).1.2 else p.2) =
                        p.2 := by simp [hnot1]
                    exact le_of_eq (h_zero _ _ hbit_eq)
                  · simp [hp]
          · have hprot_ite : ((iu.1.1 = k ∨ iu.1.1 = (k + 2) % 5) ∧ iu.2 = u0) = False :=
              eq_false hprot
            dsimp only [iu, k, u0, pku] at hprot_ite
            simp only [hprot_ite, ↓reduceIte]
            calc ∑ a : Fin table50.A, (dec q 0).probs a * (table50.c (w 0) (q 0) a : ℝ)
                ≤ ∑ a : Fin table50.A, (dec q 0).probs a * (1 : ℝ) :=
                  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                    (by exact_mod_cast (table50.h_bounds _ _ a).2)
                    ((dec q 0).nonneg a))
              _ = 1 := by simp only [mul_one]; exact (dec q 0).sum_one
      have hVb := V_b_ge_avg_of_upperVectors table50 1 hs (by decide : 0 < 50) lB hlB
        ((2 * (1 : ℝ) + 48 * (2 : ℝ) ^ (-s)) / 50) (fun w => by
          let iu := (finProdEquiv 5 10).symm (Fin.cast table50_X (w 0))
          have hcard_prot : (Finset.univ.filter (fun ku : Fin 50 =>
              let pku := (finProdEquiv 5 10).symm ku
              (iu.1.1 = pku.1.1 ∨ iu.1.1 = (pku.1.1 + 2) % 5) ∧ iu.2 = pku.2)).card = 2 := by
            let eP := (finProdEquiv 5 10).symm
            have hbi : (Finset.univ.filter (fun ku : Fin 50 =>
                (iu.1.1 = (eP ku).1.1 ∨ iu.1.1 = ((eP ku).1.1 + 2) % 5) ∧
                iu.2 = (eP ku).2)).card =
                (Finset.univ.filter (fun k : Fin 5 =>
                  iu.1.1 = k.1 ∨ iu.1.1 = (k.1 + 2) % 5)).card := by
              refine Finset.card_bij (fun ku _ => (eP ku).1) (fun ku hku => ?_)
                (fun a ha b hb hab => ?_) (fun k hk => ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hku ⊢; exact hku.1
              · have ha' := (Finset.mem_filter.mp ha).2.2
                have hb' := (Finset.mem_filter.mp hb).2.2
                exact eP.injective (Prod.ext hab (ha'.symm.trans hb'))
              · refine ⟨eP.symm (k, iu.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                  exact ⟨by simpa [eP] using hk, by simp [eP]⟩
                · simp [eP]
            rw [hbi, fin5_gap2_filter_card iu.1]
          have hsum_eq : ∑ ku : Fin 50, (2 : ℝ) ^ (-s * lB ku w) =
              2 * (1 : ℝ) + 48 * (2 : ℝ) ^ (-s) := by
            let P_f : Fin 50 → Prop := fun ku => (iu.1.1 = ((finProdEquiv 5 10).symm ku).1.1 ∨
                iu.1.1 = (((finProdEquiv 5 10).symm ku).1.1 + 2) % 5) ∧
              iu.2 = ((finProdEquiv 5 10).symm ku).2
            simpa [lB, P_f] using sum_rpow_two_step P_f s 2 48 hcard_prot (by decide)
          rw [hsum_eq]; norm_num)
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      rw [show z * ((2 * (1 : ℝ) + 48 * (2 : ℝ) ^ (-s)) / 50) =
        (2 * z + 48 * (z * (2 : ℝ) ^ (-s))) / 50 by ring, z_mul_neg_s s] at hmul
      refine le_trans (le_of_eq ?_) hmul; dsimp [curveB]; ring
    exact max_le hV_half (max_le hV_A hV_B)

lemma table50_S2_ge (s : ℝ) (hs : 0 ≤ s) : let z := (2 : ℝ) ^ (s / 3)
    max (curveF z) (curveB z ^ 2) ≤ z ^ 2 * V_b table50 2 s := by
  intro z; have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith); refine max_le ?_ ?_
  · let lF : Fin 5 → Word table50.X (2 : ℕ+).1 → ℝ := fun k w =>
      let i0 := ((finProdEquiv 5 10).symm (Fin.cast table50_X (w 0))).1.1
      let i1 := ((finProdEquiv 5 10).symm (Fin.cast table50_X (w 1))).1.1
      if i1 = (2 * i0 + k.1) % 5 then 2 / 3 else 4 / 3
    have hlF : ∀ k, IsUpperVector table50 2 (lF k) := by
      have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by rw [ch05_pnat_two_val, Nat.cast_two]
      intro k; refine (upperVector_duality table50 2 (lF k)).mpr
        ⟨fun _ => by dsimp [lF]; split_ifs <;> norm_num,
         fun _ => by dsimp [lF]; split_ifs <;> norm_num [h2_eq], ?_⟩
      let s13 : Simplex table50.A table50.hA :=
        ⟨fun a => if a.1 = 0 then 1 / 3 else 2 / 3,
        fun _ => by split_ifs <;> norm_num,
        by rw [sum_t50_A]; norm_num⟩
      let s23 : Simplex table50.A table50.hA :=
        ⟨fun a => if a.1 = 0 then 2 / 3 else 1 / 3,
        fun _ => by split_ifs <;> norm_num,
        by rw [sum_t50_A]; norm_num⟩
      let dec : JDecoder table50 2 := fun q coord =>
        let j0 := (table50_q_supp (Fin.cast table50_Q (q 0))).1.1
        let j1 := (table50_q_supp (Fin.cast table50_Q (q 1))).1.1
        if coord.1 = 0 then
          if (q 0).1 < 5 then
            if (2 * ((j0 + 1) % 5) + k.1) % 5 = j1 ∨
               (2 * ((j0 + 1) % 5) + k.1) % 5 = (j1 + 1) % 5 then s23 else s13
          else s13
        else
          if (q 1).1 < 5 then
            if (j1 + 1) % 5 = (2 * j0 + k.1) % 5 ∨
               (j1 + 1) % 5 = (2 * ((j0 + 1) % 5) + k.1) % 5 then s23 else s13
          else s13
      refine ⟨dec, fun u q => ?_⟩; rw [ch05_fin_sum_pnat_two]
      let iu0 := (finProdEquiv 5 10).symm (Fin.cast table50_X (u 0))
      let iu1 := (finProdEquiv 5 10).symm (Fin.cast table50_X (u 1))
      have hstep0 : ∑ a : Fin table50.A, (dec q 0).probs a * (table50.c (u 0) (q 0) a : ℝ) ≤
          let j0 := (table50_q_supp (Fin.cast table50_Q (q 0))).1.1
          let j1 := (table50_q_supp (Fin.cast table50_Q (q 1))).1.1
          if iu0.1.1 = j0 ∨ iu0.1.1 = (j0 + 1) % 5 then
            if (q 0).1 < 5 then
              if (iu0.1.1 = (j0 + 1) % 5) ↔
                 ((2 * ((j0 + 1) % 5) + k.1) % 5 = j1 ∨
                  (2 * ((j0 + 1) % 5) + k.1) % 5 = (j1 + 1) % 5)
              then (1 / 3 : ℝ) else (2 / 3 : ℝ)
            else 1 / 3
          else 0 := by
        by_cases hq : (q 0).1 < 5
        · dsimp [dec, s13, s23]; simp only [hq, ↓reduceIte]
          have hq_j0 : (table50_q_supp (Fin.cast table50_Q (q 0))).1.1 = (q 0).1 := by
            dsimp [table50_q_supp]; simp [hq]
          rw [hq_j0, sum_t50_A]
          simp only [table50_c_apply, hq, ↓reduceDIte]
          by_cases hc : (2 * (((q 0).1 + 1) % 5) + k.1) % 5 =
              (table50_q_supp (Fin.cast table50_Q (q 1))).1.1 ∨
              (2 * (((q 0).1 + 1) % 5) + k.1) % 5 =
                ((table50_q_supp (Fin.cast table50_Q (q 1))).1.1 + 1) % 5
          · have he := five_cycle_edge_simplex_le iu0.1 ⟨(q 0).1, hq⟩ true
            dsimp only [iu0] at he ⊢; simpa [hc, apply_ite (Rat.cast (K := ℝ))] using he
          · have he := five_cycle_edge_simplex_le iu0.1 ⟨(q 0).1, hq⟩ false
            dsimp only [iu0] at he ⊢; simpa [hc, apply_ite (Rat.cast (K := ℝ))] using he
        · dsimp [dec, s13]; simp only [hq, ↓reduceIte]
          exact table50_mark_s13_ub (q 0) (u 0) hq
      have hstep1 : ∑ a : Fin table50.A, (dec q 1).probs a * (table50.c (u 1) (q 1) a : ℝ) ≤
          let j0 := (table50_q_supp (Fin.cast table50_Q (q 0))).1.1
          let j1 := (table50_q_supp (Fin.cast table50_Q (q 1))).1.1
          if iu1.1.1 = j1 ∨ iu1.1.1 = (j1 + 1) % 5 then
            if (q 1).1 < 5 then
              if (iu1.1.1 = (j1 + 1) % 5) ↔
                 ((j1 + 1) % 5 = (2 * j0 + k.1) % 5 ∨
                  (j1 + 1) % 5 = (2 * ((j0 + 1) % 5) + k.1) % 5)
              then (1 / 3 : ℝ) else (2 / 3 : ℝ)
            else 1 / 3
          else 0 := by
        by_cases hq : (q 1).1 < 5
        · dsimp [dec, s13, s23]; simp only [hq, ↓reduceIte]
          have hq_j1 : (table50_q_supp (Fin.cast table50_Q (q 1))).1.1 = (q 1).1 := by
            dsimp [table50_q_supp]; simp [hq]
          rw [hq_j1, sum_t50_A]
          simp only [table50_c_apply, hq, ↓reduceDIte]
          by_cases hc : ((q 1).1 + 1) % 5 =
              (2 * (table50_q_supp (Fin.cast table50_Q (q 0))).1.1 + k.1) % 5 ∨
              ((q 1).1 + 1) % 5 =
                (2 * (((table50_q_supp (Fin.cast table50_Q (q 0))).1.1 + 1) % 5) + k.1) % 5
          · have he := five_cycle_edge_simplex_le iu1.1 ⟨(q 1).1, hq⟩ true
            dsimp only [iu1] at he ⊢; simpa [hc, apply_ite (Rat.cast (K := ℝ))] using he
          · have he := five_cycle_edge_simplex_le iu1.1 ⟨(q 1).1, hq⟩ false
            dsimp only [iu1] at he ⊢; simpa [hc, apply_ite (Rat.cast (K := ℝ))] using he
        · dsimp [dec, s13]; simp only [hq, ↓reduceIte]
          exact table50_mark_s13_ub (q 1) (u 1) hq
      dsimp [lF]; refine le_trans (add_le_add hstep0 hstep1) ?_
      simpa [iu0, iu1, decide_eq_true_eq] using lF_five_cycle_step_le k
        (table50_q_supp (Fin.cast table50_Q (q 0))).1
        (table50_q_supp (Fin.cast table50_Q (q 1))).1 iu0.1 iu1.1
        (decide ((q 0).1 < 5)) (decide ((q 1).1 < 5))
    have hVb := V_b_ge_avg_of_upperVectors table50 2 hs (by decide : 0 < 5) lF hlF
      (((2 : ℝ) ^ (-s * (2 / 3 : ℝ)) + 4 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ))) / 5) (fun u => by
        obtain ⟨i0, hi0⟩ :
            ∃ i0 : Fin 5, ((finProdEquiv 5 10).symm (Fin.cast table50_X (u 0))).1 = i0 := ⟨_, rfl⟩
        obtain ⟨i1, hi1⟩ :
            ∃ i1 : Fin 5, ((finProdEquiv 5 10).symm (Fin.cast table50_X (u 1))).1 = i1 := ⟨_, rfl⟩
        have hsum : ∑ k : Fin 5, (2 : ℝ) ^ (-s * lF k u) =
            (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) + 4 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ)) := by
          dsimp [lF]; rw [hi0, hi1]; fin_cases i0 <;> fin_cases i1 <;>
            simp [Fin.sum_univ_five] <;> ring
        rw [hsum]; norm_num)
    have hmul := mul_le_mul_of_nonneg_left hVb (sq_nonneg z)
    rw [show z ^ 2 * (((2 : ℝ) ^ (-s * (2 / 3 : ℝ)) + 4 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ))) / 5) =
      (z ^ 2 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) +
        4 * (z ^ 2 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ)))) / 5 by ring,
      z2_mul_neg_s_23 s, z2_mul_neg_s_43 s] at hmul
    refine le_trans (le_of_eq ?_) hmul; dsimp [curveF]; ring
  · have hB := table50_S1_eq s hs; dsimp at hB
    exact curveB_sq_le_Vb2 table50 s hs
      (by rw [hB]; exact le_trans (le_max_right _ _) (le_max_right _ _))
private lemma fracCover_indepHypergraph_cast {X Y : ℕ} (hXY : X = Y)
    (edgeY : Fin Y → Fin Y → Bool) (hirreflY : ∀ i, edgeY i i = false) :
    fracCover (indepHypergraph (fun x y => edgeY (Fin.cast hXY x) (Fin.cast hXY y))
      (fun i => hirreflY (Fin.cast hXY i))) = fracCover (indepHypergraph edgeY hirreflY) := by
  subst hXY; rfl

private lemma fin5_anti_cycle_no_triangle (a b c : Fin 5)
    (hab : ¬ (a.1 = b.1 ∨ (a.1 + 1) % 5 = b.1 ∨ (b.1 + 1) % 5 = a.1))
    (hac : ¬ (a.1 = c.1 ∨ (a.1 + 1) % 5 = c.1 ∨ (c.1 + 1) % 5 = a.1))
    (hbc : ¬ (b.1 = c.1 ∨ (b.1 + 1) % 5 = c.1 ∨ (c.1 + 1) % 5 = b.1)) : False := by
  revert a b c; decide

private def edge50 (x1 x2 : Fin 50) : Bool :=
  let i1 := ((finProdEquiv 5 10).symm x1).1.1; let i2 := ((finProdEquiv 5 10).symm x2).1.1
  decide (x1 ≠ x2 ∧ (i1 = i2 ∨ (i1 + 1) % 5 = i2 ∨ (i2 + 1) % 5 = i1))

private lemma edge50_symm (x1 x2 : Fin 50) : edge50 x1 x2 = edge50 x2 x1 := by
  dsimp [edge50]
  by_cases h1 : x1 ≠ x2 ∧
      let i1 := ((finProdEquiv 5 10).symm x1).1.1
      let i2 := ((finProdEquiv 5 10).symm x2).1.1
      i1 = i2 ∨ (i1 + 1) % 5 = i2 ∨ (i2 + 1) % 5 = i1
  · have h2 : x2 ≠ x1 ∧
        let i2 := ((finProdEquiv 5 10).symm x2).1.1
        let i1 := ((finProdEquiv 5 10).symm x1).1.1
        i2 = i1 ∨ (i2 + 1) % 5 = i1 ∨ (i1 + 1) % 5 = i2 :=
      ⟨h1.1.symm, by
        rcases h1.2 with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩
    simp [h1, h2]
  · have h2 : ¬ (x2 ≠ x1 ∧
        let i2 := ((finProdEquiv 5 10).symm x2).1.1
        let i1 := ((finProdEquiv 5 10).symm x1).1.1
        i2 = i1 ∨ (i2 + 1) % 5 = i1 ∨ (i1 + 1) % 5 = i2) := fun h =>
      h1 ⟨h.1.symm, by
        rcases h.2 with h' | h' | h'
        · exact Or.inl h'.symm
        · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inl h')⟩
    simp [h1, h2]

private lemma edge50_irrefl (x : Fin 50) : edge50 x x = false := by
  simp [edge50]

private lemma table50_fracCover_25_le :
    fracCover (indepHypergraph edge50 edge50_irrefl) ≤ 25 := by
  let H := indepHypergraph edge50 edge50_irrefl
  let zCov : Finset (Fin 50) → ℝ := fun F =>
    if _hF : F.card = 2 ∧ ∃ a b : Fin 50, F = {a, b} ∧ edge50 a b = false then 1 / 20 else 0
  let Sx : Fin 50 → Finset (Fin 50) := fun x =>
    let iu := (finProdEquiv 5 10).symm x
    (Finset.univ : Finset (Fin 50)).filter (fun y => let iy := (finProdEquiv 5 10).symm y
      iy.1.1 = (iu.1.1 + 2) % 5 ∨ iy.1.1 = (iu.1.1 + 3) % 5)
  have hSx_card : ∀ x : Fin 50, (Sx x).card = 20 := fun x => by
    let iu := (finProdEquiv 5 10).symm x; let e2 : { y : Fin 50 // y ∈ Sx x } ≃ (Bool × Fin 10) :=
      { toFun := fun y => let iy := (finProdEquiv 5 10).symm y.1
          (decide (iy.1.1 = (iu.1.1 + 2) % 5), iy.2), invFun := fun p =>
          let i : Fin 5 := if p.1 then ⟨(iu.1.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩
            else ⟨(iu.1.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩
          ⟨finProdEquiv 5 10 (i, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [(finProdEquiv 5 10).symm_apply_apply]
            by_cases hp : p.1 <;> simp [i, iu, hp]⟩⟩
        left_inv := fun y => by
          ext; dsimp; have hy := (Finset.mem_filter.mp y.2).2
          by_cases h2 : ((finProdEquiv 5 10).symm y.1).1.1 = (iu.1.1 + 2) % 5
          · simp only [h2, decide_true, ↓reduceIte]
            have heq : (⟨(iu.1.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩,
                ((finProdEquiv 5 10).symm y.1).2) = (finProdEquiv 5 10).symm y.1 := by
              ext <;> [exact h2.symm; rfl]
            rw [heq, (finProdEquiv 5 10).apply_symm_apply]
          · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h3 : ((finProdEquiv 5 10).symm y.1).1.1 = (iu.1.1 + 3) % 5 :=
              hy.elim (fun h => absurd h h2) id
            have heq : (⟨(iu.1.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩,
                ((finProdEquiv 5 10).symm y.1).2) = (finProdEquiv 5 10).symm y.1 := by
              ext <;> [exact h3.symm; rfl]
            rw [heq, (finProdEquiv 5 10).apply_symm_apply]
        right_inv := fun p => by
          ext
          · dsimp; rw [(finProdEquiv 5 10).symm_apply_apply]
            by_cases hp : p.1
            · simp [hp]
            · simp [hp]; have := iu.1.2; omega
          · dsimp; rw [(finProdEquiv 5 10).symm_apply_apply] }
    simpa [Fintype.card_coe] using Fintype.card_congr e2
  have hxy_edge : ∀ x y : Fin 50, y ∈ Sx x → x ≠ y ∧ edge50 x y = false := fun x y hy => by
    let iu := (finProdEquiv 5 10).symm x; have hy_p := (Finset.mem_filter.mp hy).2
    have hne : x ≠ y := fun h => by subst h; have := iu.1.2; dsimp [iu] at hy_p; omega
    have he : edge50 x y = false := by
      dsimp [edge50]; have := iu.1.2; simp only [decide_eq_false_iff_not, not_and]
      intro _; dsimp [iu] at hy_p; omega
    exact ⟨hne, he⟩
  have hpairs_inj : ∀ x : Fin 50, Set.InjOn (fun y => ({x, y} : Finset (Fin 50))) (Sx x) := by
    intro x y1 hy1 y2 hy2 heq; have hne1 := (hxy_edge x y1 hy1).1
    have hmem : y1 ∈ ({x, y2} : Finset (Fin 50)) := by
      dsimp only at heq; rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.elim (fun h => absurd h.symm hne1) id
  have hsum_pairs : ∀ x : Fin 50,
      ∑ F ∈ (Sx x).image (fun y => ({x, y} : Finset (Fin 50))), zCov F = 1 := by
    intro x
    have hall : ∀ F ∈ (Sx x).image (fun y => ({x, y} : Finset (Fin 50))), zCov F = 1 / 20 := by
      intro F hF; rcases Finset.mem_image.mp hF with ⟨y, hy, rfl⟩
      obtain ⟨hne, he⟩ := hxy_edge x y hy; dsimp [zCov]
      simp [Finset.card_pair hne, show ∃ a b : Fin 50,
        ({x, y} : Finset (Fin 50)) = {a, b} ∧ edge50 a b = false from ⟨x, y, rfl, he⟩]
    rw [Finset.sum_congr rfl hall, Finset.sum_const,
      Finset.card_image_of_injOn (hpairs_inj x), hSx_card x, nsmul_eq_mul]; norm_num
  have hpair_edge : ∀ x y : Fin 50, edge50 x y = false →
      ({x, y} : Finset (Fin 50)) ∈ H.edges := fun x y hab =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | exact edge50_irrefl _ | exact hab | exact (edge50_symm _ _).trans hab⟩
  have hzCov : IsFracCover H zCov := by
    refine ⟨fun F => by dsimp [zCov]; split_ifs <;> norm_num, fun F hF => by
      dsimp [zCov]; split_ifs with h
      · exact absurd (h.2.choose_spec.choose_spec.1 ▸
          hpair_edge _ _ h.2.choose_spec.choose_spec.2) hF
      · rfl, fun x => ?_⟩
    have hpairs_sub : (Sx x).image (fun y => ({x, y} : Finset (Fin 50))) ⊆
        H.edges.filter (fun F => x ∈ F) := fun F hF => by
      rcases Finset.mem_image.mp hF with ⟨y, hy, rfl⟩
      exact Finset.mem_filter.mpr ⟨hpair_edge x y (hxy_edge x y hy).2, by simp⟩
    have hle : ∑ F ∈ (Sx x).image (fun y => ({x, y} : Finset (Fin 50))), zCov F ≤
        ∑ F ∈ H.edges.filter (fun F => x ∈ F), zCov F :=
      Finset.sum_le_sum_of_subset_of_nonneg hpairs_sub fun _ _ _ => by
        dsimp [zCov]; split_ifs <;> norm_num
    rw [Finset.sum_filter] at hle; exact le_trans (le_of_eq (hsum_pairs x).symm) hle
  have htot_eq : ∑ F ∈ H.edges, zCov F = 25 := by
    let G2 := H.edges.filter (fun F => F.card = 2)
    have hsum_G2 : (∑ F ∈ G2, zCov F) * 2 = ∑ x : Fin 50, ∑ F ∈ G2,
        (if x ∈ F then zCov F else 0) := by
      rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun F hF => ?_
      rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
        (Finset.mem_filter.mp hF).2, nsmul_eq_mul, mul_comm]; norm_num
    have hx_sum : ∀ x : Fin 50, ∑ F ∈ G2, (if x ∈ F then zCov F else 0) = 1 := fun x => by
      let iu := (finProdEquiv 5 10).symm x; have hfilt_eq : G2.filter (fun F => x ∈ F) =
          (Sx x).image (fun y => ({x, y} : Finset (Fin 50))) := by
        ext F; simp only [Finset.mem_filter, G2, Finset.mem_image, Sx]; constructor
        · rintro ⟨⟨hF_edge, hF2⟩, hxF⟩
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hF2
          have he_ab := (Finset.mem_filter.mp hF_edge).2
            a (by simp) b (by simp)
          dsimp [edge50] at he_ab; simp only [decide_eq_false_iff_not, not_and] at he_ab
          have h2 := he_ab hab; have hi := iu.1.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxF; rcases hxF with rfl | rfl
          · refine ⟨b, ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            have := ((finProdEquiv 5 10).symm b).1.2; dsimp [iu]; omega
          · refine ⟨a, ⟨Finset.mem_univ _, ?_⟩, (Finset.pair_comm a x).symm⟩
            have := ((finProdEquiv 5 10).symm a).1.2; dsimp [iu]; omega
        · rintro ⟨y, hy, rfl⟩
          have hy' : y ∈ Sx x := Finset.mem_filter.mpr hy
          obtain ⟨hne, he⟩ := hxy_edge x y hy'
          exact ⟨⟨hpair_edge x y he, Finset.card_pair hne⟩, by simp⟩
      rw [← Finset.sum_filter, hfilt_eq, hsum_pairs x]
    have hrest0 : ∑ F ∈ H.edges.filter (fun F => ¬ F.card = 2), zCov F = 0 :=
      Finset.sum_eq_zero fun F hF => by
        have hne2 : F.card ≠ 2 := (Finset.mem_filter.mp hF).2
        dsimp [zCov]; simp [hne2]
    have hG2_eq : ∑ F ∈ G2, zCov F = ∑ F ∈ H.edges, zCov F := by
      rw [← Finset.sum_filter_add_sum_filter_not H.edges (fun F => F.card = 2) zCov,
        hrest0, add_zero]
    simp_rw [hx_sum] at hsum_G2
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsum_G2
    norm_num at hsum_G2; linarith
  exact le_trans (csInf_le (fracCover_set_bddBelow H) ⟨zCov, hzCov, rfl⟩) (le_of_eq htot_eq)

private lemma table50_fracCover_25_ge :
    (25 : ℝ) ≤ fracCover (indepHypergraph edge50 edge50_irrefl) := by
  let H := indepHypergraph edge50 edge50_irrefl
  refine le_csInf (fracCover_set_nonempty H) ?_
  intro v hv
  rcases hv with ⟨z, hz, hv_eq⟩
  rw [hv_eq]
  have hIS_le2 : ∀ F ∈ H.edges, F.card ≤ 2 := fun F hF => by
    have his := (Finset.mem_filter.mp hF).2; by_contra hgt
    obtain ⟨T3, hT3_sub, hT3_card⟩ := Finset.exists_subset_card_eq (Nat.lt_of_not_ge hgt)
    obtain ⟨a, S2, ha_nmem, hT3_eq, hS2_card⟩ := Finset.card_eq_succ.mp hT3_card
    obtain ⟨b, S3, hb_nmem, hS2_eq, hS3_card⟩ := Finset.card_eq_succ.mp hS2_card
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hS3_card
    have haF : a ∈ F := hT3_sub (hT3_eq ▸ Finset.mem_insert_self a S2)
    have hbF : b ∈ F := hT3_sub (hT3_eq ▸ Finset.mem_insert_of_mem
      (hS2_eq ▸ Finset.mem_insert_self b _))
    have hcF : c ∈ F := hT3_sub (hT3_eq ▸ Finset.mem_insert_of_mem
      (hS2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
    have hab : a ≠ b := fun h => ha_nmem (h ▸ hS2_eq ▸ Finset.mem_insert_self b _)
    have hac : a ≠ c := fun h => ha_nmem (h ▸ hS2_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self c))
    have hbc : b ≠ c := fun h => hb_nmem (h ▸ Finset.mem_singleton_self c)
    have e_ab := his a haF b hbF; have e_ac := his a haF c hcF; have e_bc := his b hbF c hcF
    dsimp [edge50] at e_ab e_ac e_bc
    simp only [decide_eq_false_iff_not, not_and] at e_ab e_ac e_bc
    exact fin5_anti_cycle_no_triangle ((finProdEquiv 5 10).symm a).1
      ((finProdEquiv 5 10).symm b).1 ((finProdEquiv 5 10).symm c).1
      (e_ab hab) (e_ac hac) (e_bc hbc)
  have hsum_w : 50 ≤ 2 * ∑ F ∈ H.edges, z F := by
    calc (50 : ℝ) = ∑ _x : Fin 50, (1 : ℝ) := by simp
      _ ≤ ∑ x : Fin 50, ∑ F ∈ H.edges, (if x ∈ F then z F else 0) :=
          Finset.sum_le_sum (fun x _ => hz.2.2 x)
      _ = ∑ F ∈ H.edges, ∑ x : Fin 50, (if x ∈ F then z F else 0) := Finset.sum_comm
      _ = ∑ F ∈ H.edges, (F.card : ℝ) * z F := by
          refine Finset.sum_congr rfl (fun F _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
            Finset.univ_inter, nsmul_eq_mul]
      _ ≤ ∑ F ∈ H.edges, 2 * z F :=
          Finset.sum_le_sum (fun F hF => mul_le_mul_of_nonneg_right
            (by exact_mod_cast hIS_le2 F hF) (hz.1 F))
      _ = 2 * ∑ F ∈ H.edges, z F := (Finset.mul_sum _ _ _).symm
  linarith

private lemma table50OnePrice_hpair (x1 x2 : Fin table50OnePrice.X)
    (h12 : edge50 (Fin.cast table50OnePrice_X x1) (Fin.cast table50OnePrice_X x2) = true) :
    ∃ q : Fin table50OnePrice.Q, ∀ a : Fin table50OnePrice.A,
      (1 : ℝ) ≤ (table50OnePrice.c x1 q a : ℝ) + (table50OnePrice.c x2 q a : ℝ) := by
  let x1' := Fin.cast table50OnePrice_X x1; let x2' := Fin.cast table50OnePrice_X x2
  have h12' : edge50 x1' x2' = true := h12
  have hne := (decide_eq_true_iff.mp h12').1; have hgrp := (decide_eq_true_iff.mp h12').2
  let iu1 := (finProdEquiv 5 10).symm x1'; let iu2 := (finProdEquiv 5 10).symm x2'
  have hgrp' : iu1.1.1 = iu2.1.1 ∨ (iu1.1.1 + 1) % 5 = iu2.1.1 ∨
      (iu2.1.1 + 1) % 5 = iu1.1.1 := hgrp
  have hcyc : ∀ (xa xb : Fin 50) (iua iub : Fin 5 × Fin 10),
      xa = finProdEquiv 5 10 iua → xb = finProdEquiv 5 10 iub →
      iua.1.1 = (iub.1.1 + 1) % 5 → ∃ q' : Fin 18, ∀ a : Fin 2,
      table50OnePrice.c (Fin.cast table50OnePrice_X.symm xa)
        (Fin.cast table50OnePrice_Q.symm q') (Fin.cast table50OnePrice_A.symm a) +
      table50OnePrice.c (Fin.cast table50OnePrice_X.symm xb)
        (Fin.cast table50OnePrice_Q.symm q') (Fin.cast table50OnePrice_A.symm a) = 1 := by
    intro xa xb iua iub hxa hxb hcy; refine ⟨⟨iub.1.1, by omega⟩, fun a => ?_⟩
    rw [table50OnePrice_c_raw, table50OnePrice_c_raw]
    have ha_eq : table50.c (Fin.cast table50_X.symm xa)
        (Fin.cast table50_Q.symm ⟨iub.1.1, by omega⟩) (Fin.cast table50_A.symm a) =
        if a.1 = 1 then 1 else 0 := by
      rw [hxa, table50_c_apply]
      have hx_cast : Fin.cast table50_X (Fin.cast table50_X.symm (finProdEquiv 5 10 iua)) =
          finProdEquiv 5 10 iua := Fin.ext rfl
      dsimp only; rw [hx_cast, (finProdEquiv 5 10).symm_apply_apply]
      have h5 := iub.1.2
      simp [hcy, show (iub.1.1 + 1) % 5 ≠ iub.1.1 by omega]
    have hb_eq : table50.c (Fin.cast table50_X.symm xb)
        (Fin.cast table50_Q.symm ⟨iub.1.1, by omega⟩) (Fin.cast table50_A.symm a) =
        if a.1 = 0 then 1 else 0 := by
      rw [hxb, table50_c_apply]
      have hx_cast : Fin.cast table50_X (Fin.cast table50_X.symm (finProdEquiv 5 10 iub)) =
          finProdEquiv 5 10 iub := Fin.ext rfl
      dsimp only; rw [hx_cast, (finProdEquiv 5 10).symm_apply_apply]
      simp [iub.1.2, show iub.1.1 ≠ (iub.1.1 + 1) % 5 by omega]
    rw [ha_eq, hb_eq]; fin_cases a <;> norm_num
  rcases hgrp' with h | h | h
  · have hu_ne : iu1.2 ≠ iu2.2 := fun hu => hne (by
      have hp : iu1 = iu2 := Prod.ext (Fin.ext h) hu
      exact ((finProdEquiv 5 10).symm).injective hp)
    obtain ⟨b, hb1, hb2⟩ := mark5HasBit_sep iu1.2 iu2.2 hu_ne
    obtain ⟨k, hk⟩ := markQSpec_covers iu1.1 b; let q' : Fin 18 := ⟨k.1 + 5, by omega⟩
    refine ⟨Fin.cast table50OnePrice_Q.symm q', fun a => ?_⟩
    let a2 : Fin 2 := Fin.cast table50OnePrice_A a
    have ha_cast : a = Fin.cast table50OnePrice_A.symm a2 := Fin.ext rfl
    have h_pair : ∀ (x : Fin 50) (iu : Fin 5 × Fin 10), x = finProdEquiv 5 10 iu →
        ∀ (bit : Fin 5) (val : Bool),
        (markQSpec k).1 = (iu.1, bit) ∨ (markQSpec k).2 = some (iu.1, bit) →
        mark5HasBit iu.2 bit = val →
        ∀ a' : Fin 2, table50OnePrice.c (Fin.cast table50OnePrice_X.symm x)
          (Fin.cast table50OnePrice_Q.symm q') (Fin.cast table50OnePrice_A.symm a') =
          if a'.1 = (if val then 0 else 1) then 1 else 0 := by
      intro x iu hx bit val hk_eq hb_val a'; rw [table50OnePrice_c_raw]
      rw [show table50.c (Fin.cast table50_X.symm x) _ _ =
          table50.c (Fin.cast table50_X.symm (finProdEquiv 5 10 iu)) _ _ from by rw [hx],
        table50_mark_row_val]
      rcases hk_eq with hk1 | hk2
      · have hi1 := congrArg Prod.fst hk1; have hb_eq := congrArg Prod.snd hk1
        have h_iu : (iu.1 = iu.1) = True := eq_true rfl
        cases val
        · simp only [hi1, hb_eq, hb_val, h_iu, Bool.false_eq_true, ↓reduceIte]
          fin_cases a' <;> norm_num
        · have h_tt : (true = true) = True := eq_true rfl
          simp only [hi1, hb_eq, hb_val, h_iu, h_tt, ↓reduceIte]
          fin_cases a' <;> norm_num
      · have hne1 : (markQSpec k).1.1 ≠ iu.1 := fun hh =>
          markQSpec_distinct_groups k (iu.1, bit) hk2 (by rw [hh])
        have h_iu : (iu.1 = iu.1) = True := eq_true rfl
        cases val
        · simp only [eq_false hne1, hk2, hb_val, h_iu, Bool.false_eq_true, ↓reduceIte]
          fin_cases a' <;> norm_num
        · have h_tt : (true = true) = True := eq_true rfl
          simp only [eq_false hne1, hk2, hb_val, h_iu, h_tt, ↓reduceIte]
          fin_cases a' <;> norm_num
    have hc1 : ∀ a', table50OnePrice.c (Fin.cast table50OnePrice_X.symm x1')
        (Fin.cast table50OnePrice_Q.symm q') (Fin.cast table50OnePrice_A.symm a') =
        if a'.1 = 0 then 1 else 0 :=
      h_pair x1' iu1 ((finProdEquiv 5 10).apply_symm_apply x1').symm b true hk hb1
    have hc2 : ∀ a', table50OnePrice.c (Fin.cast table50OnePrice_X.symm x2')
        (Fin.cast table50OnePrice_Q.symm q') (Fin.cast table50OnePrice_A.symm a') =
        if a'.1 = 1 then 1 else 0 :=
      h_pair x2' iu2 ((finProdEquiv 5 10).apply_symm_apply x2').symm b false
        (by rw [show iu2.1 = iu1.1 from Fin.ext h.symm]; exact hk) hb2
    have hx1_c : x1 = Fin.cast table50OnePrice_X.symm x1' := Fin.ext rfl
    have hx2_c : x2 = Fin.cast table50OnePrice_X.symm x2' := Fin.ext rfl
    rw [hx1_c, hx2_c, ha_cast, hc1 a2, hc2 a2]
    have ha2 : a2 = 0 ∨ a2 = 1 :=
      if h0 : a2.1 = 0 then Or.inl (Fin.ext h0) else Or.inr (Fin.ext (by have := a2.2; omega))
    rcases ha2 with ha2 | ha2 <;> simp [ha2]
  · obtain ⟨q', hq'⟩ := hcyc x2' x1' iu2 iu1 ((finProdEquiv 5 10).apply_symm_apply x2').symm
      ((finProdEquiv 5 10).apply_symm_apply x1').symm h.symm
    refine ⟨Fin.cast table50OnePrice_Q.symm q', fun a => ?_⟩
    let a2 : Fin 2 := Fin.cast table50OnePrice_A a
    have ha_cast : a = Fin.cast table50OnePrice_A.symm a2 := Fin.ext rfl
    have hx1_c : x1 = Fin.cast table50OnePrice_X.symm x1' := Fin.ext rfl
    have hx2_c : x2 = Fin.cast table50OnePrice_X.symm x2' := Fin.ext rfl
    rw [hx1_c, hx2_c, ha_cast]
    have hq_real := congrArg (Rat.cast : ℚ → ℝ) (hq' a2)
    push_cast at hq_real; linarith
  · obtain ⟨q', hq'⟩ := hcyc x1' x2' iu1 iu2 ((finProdEquiv 5 10).apply_symm_apply x1').symm
      ((finProdEquiv 5 10).apply_symm_apply x2').symm h.symm
    refine ⟨Fin.cast table50OnePrice_Q.symm q', fun a => ?_⟩
    let a2 : Fin 2 := Fin.cast table50OnePrice_A a
    have ha_cast : a = Fin.cast table50OnePrice_A.symm a2 := Fin.ext rfl
    have hx1_c : x1 = Fin.cast table50OnePrice_X.symm x1' := Fin.ext rfl
    have hx2_c : x2 = Fin.cast table50OnePrice_X.symm x2' := Fin.ext rfl
    rw [hx1_c, hx2_c, ha_cast]
    have hq_real := congrArg (Rat.cast : ℚ → ℝ) (hq' a2)
    push_cast at hq_real; linarith

private lemma table50OnePrice_his_zero (S : Finset (Fin table50OnePrice.X))
    (hS : ∀ x1 ∈ S, ∀ x2 ∈ S,
      edge50 (Fin.cast table50OnePrice_X x1) (Fin.cast table50OnePrice_X x2) = false)
    (q : Fin table50OnePrice.Q) :
    ∃ a : Fin table50OnePrice.A,
      (∀ x ∈ S, (table50OnePrice.c x q a : ℝ) = 0) ∧
      ∀ x : Fin table50OnePrice.X, (table50OnePrice.c x q a : ℝ) ≤ 1 := by
  let a0 : Fin table50OnePrice.A := ⟨0, by rw [table50OnePrice_A]; decide⟩
  let a1 : Fin table50OnePrice.A := ⟨1, by rw [table50OnePrice_A]; decide⟩
  have hbin : ∀ x a, table50OnePrice.c x q a = 0 ∨ table50OnePrice.c x q a = 1 := fun x a => by
    rw [table50OnePrice_c_apply]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  by_cases h0 : ∀ x ∈ S, table50OnePrice.c x q a0 = 0
  · exact ⟨a0, fun x hx => by simp [h0 x hx], fun x => by
      exact_mod_cast (table50OnePrice.h_bounds x q a0).2⟩
  · by_cases h1 : ∀ x ∈ S, table50OnePrice.c x q a1 = 0
    · exact ⟨a1, fun x hx => by simp [h1 x hx], fun x => by
        exact_mod_cast (table50OnePrice.h_bounds x q a1).2⟩
    · exfalso
      have hx1_ex : ∃ x1 ∈ S, table50OnePrice.c x1 q a0 ≠ 0 := by
        by_contra hn; exact h0 (fun x hx => by by_contra hnz; exact hn ⟨x, hx, hnz⟩)
      have hx2_ex : ∃ x2 ∈ S, table50OnePrice.c x2 q a1 ≠ 0 := by
        by_contra hn; exact h1 (fun x hx => by by_contra hnz; exact hn ⟨x, hx, hnz⟩)
      obtain ⟨x1, hx1, hnz1⟩ := hx1_ex; obtain ⟨x2, hx2, hnz2⟩ := hx2_ex
      have hc1 : table50OnePrice.c x1 q a0 = 1 :=
        (hbin x1 a0).elim (fun h => absurd h hnz1) id
      have hc2 : table50OnePrice.c x2 q a1 = 1 :=
        (hbin x2 a1).elim (fun h => absurd h hnz2) id
      have hne : x1 ≠ x2 := by
        intro heq; subst heq; obtain ⟨a, ha⟩ := table50OnePrice.h_row_min x1 q
        rcases fin_t50OP_A_cases a with ha_v | ha_v
        · have : a = a0 := Fin.ext ha_v; rw [this] at ha; exact hnz1 ha
        · have : a = a1 := Fin.ext ha_v; rw [this] at ha; exact hnz2 ha
      let x1' := Fin.cast table50OnePrice_X x1; let x2' := Fin.cast table50OnePrice_X x2
      let q18 := Fin.cast table50OnePrice_Q q
      have hx1_c : x1 = Fin.cast table50OnePrice_X.symm x1' := Fin.ext rfl
      have hx2_c : x2 = Fin.cast table50OnePrice_X.symm x2' := Fin.ext rfl
      have hq_c : q = Fin.cast table50OnePrice_Q.symm q18 := Fin.ext rfl
      have ha0_c : a0 = Fin.cast table50OnePrice_A.symm ⟨0, by decide⟩ := Fin.ext rfl
      have ha1_c : a1 = Fin.cast table50OnePrice_A.symm ⟨1, by decide⟩ := Fin.ext rfl
      have h00_x1 : table50.c (Fin.cast table50_X.symm x1') (Fin.cast table50_Q.symm q18)
          (Fin.cast table50_A.symm ⟨0, by decide⟩) ≠ 0 := fun h => by
        rw [hx1_c, hq_c, ha0_c, table50OnePrice_c_raw, h] at hc1; simp at hc1
      have h00_x2 : table50.c (Fin.cast table50_X.symm x2') (Fin.cast table50_Q.symm q18)
          (Fin.cast table50_A.symm ⟨1, by decide⟩) ≠ 0 := fun h => by
        rw [hx2_c, hq_c, ha1_c, table50OnePrice_c_raw, h] at hc2; simp at hc2
      have h_edge : edge50 x1' x2' = true := by
        dsimp [edge50]
        refine decide_eq_true_iff.mpr ⟨fun h => hne (Fin.ext (congrArg Fin.val h)), ?_⟩
        let iu1 := (finProdEquiv 5 10).symm x1'; let iu2 := (finProdEquiv 5 10).symm x2'
        by_cases hq5 : q18.1 < 5
        · rw [table50_c_apply] at h00_x1 h00_x2
          have hx1'' : Fin.cast table50_X (Fin.cast table50_X.symm x1') =
              finProdEquiv 5 10 iu1 :=
            Fin.ext (by simp [iu1, (finProdEquiv 5 10).apply_symm_apply])
          have hx2'' : Fin.cast table50_X (Fin.cast table50_X.symm x2') =
              finProdEquiv 5 10 iu2 :=
            Fin.ext (by simp [iu2, (finProdEquiv 5 10).apply_symm_apply])
          dsimp only at h00_x1 h00_x2
          rw [hx1'', (finProdEquiv 5 10).symm_apply_apply] at h00_x1
          rw [hx2'', (finProdEquiv 5 10).symm_apply_apply] at h00_x2
          simp only [Fin.val_cast, hq5, ↓reduceDIte] at h00_x1 h00_x2
          have h1' : iu1.1.1 = q18.1 := by by_contra hn; simp [hn] at h00_x1
          have h2' : iu2.1.1 = (q18.1 + 1) % 5 := by by_contra hn; simp [hn] at h00_x2
          right; left; rw [h1', h2']
        · let km : Fin 13 := ⟨q18.1 - 5, by omega⟩
          have hq_eq : q18 = ⟨km.1 + 5, by omega⟩ := by ext; dsimp [km]; omega
          have hmk : ∀ (x : Fin 50) (a : Fin 2),
              table50.c (Fin.cast table50_X.symm x) (Fin.cast table50_Q.symm q18)
                (Fin.cast table50_A.symm a) ≠ 0 →
              let iu := (finProdEquiv 5 10).symm x
              iu.1.1 = (markQSpec km).1.1 ∨ iu.1.1 = ((markQSpec km).1.1 + 1) % 5 :=
            fun x a hx0 => by
            let iu := (finProdEquiv 5 10).symm x
            have hx' : x = finProdEquiv 5 10 iu := ((finProdEquiv 5 10).apply_symm_apply x).symm
            rw [hq_eq] at hx0
            have hrow : table50.c (Fin.cast table50_X.symm x)
                (Fin.cast table50_Q.symm ⟨km.1 + 5, by omega⟩) (Fin.cast table50_A.symm a) =
                table50.c (Fin.cast table50_X.symm (finProdEquiv 5 10 iu))
                  (Fin.cast table50_Q.symm ⟨km.1 + 5, by omega⟩)
                  (Fin.cast table50_A.symm a) := by rw [← hx']
            rw [hrow, table50_mark_row_val] at hx0
            obtain ⟨j, hj1, hj2⟩ := markQSpec_adj_pair km
            by_cases hc : (markQSpec km).1.1 = ((finProdEquiv 5 10).symm x).1
            · left; exact congrArg Fin.val hc.symm
            · right; cases h2 : (markQSpec km).2 with
              | none => simp [hc, h2] at hx0
              | some p =>
                by_cases hp : p.1 = ((finProdEquiv 5 10).symm x).1
                · rw [← hp, hj2 p h2, hj1]
                · simp [hc, h2, hp] at hx0
          have hi1 := hmk x1' ⟨0, by decide⟩ h00_x1
          have hi2 := hmk x2' ⟨1, by decide⟩ h00_x2
          rcases hi1 with ha | ha <;> rcases hi2 with hb | hb <;>
            first | (left; rw [ha, hb]; done) | (right; left; rw [ha, hb]; done) |
              (right; right; rw [ha, hb]; done)
      have hfalse := hS x1 hx1 x2 hx2; rw [h_edge] at hfalse; exact Bool.noConfusion hfalse

private lemma table50OnePrice_spec :
    Nonempty (SinglePriceConflictSpec table50OnePrice 1 25) := by
  let edge : Fin table50OnePrice.X → Fin table50OnePrice.X → Bool := fun x1 x2 =>
    edge50 (Fin.cast table50OnePrice_X x1) (Fin.cast table50OnePrice_X x2)
  have hsymm : ∀ x1 x2, edge x1 x2 = edge x2 x1 := fun x1 x2 => edge50_symm _ _
  have hirrefl : ∀ x, edge x x = false := fun x => edge50_irrefl _
  have hfrac_25 : fracCover (indepHypergraph edge50 edge50_irrefl) = 25 :=
    le_antisymm table50_fracCover_25_le table50_fracCover_25_ge
  have hfrac_cast : (25 : ℝ) = fracCover (indepHypergraph edge hirrefl) :=
    ((fracCover_indepHypergraph_cast table50OnePrice_X edge50 edge50_irrefl).trans hfrac_25).symm
  refine ⟨⟨edge, hsymm, hirrefl, hfrac_cast, by norm_num,
    table50OnePrice_hpair, table50OnePrice_his_zero, ?_⟩⟩
  · intro q
    refine ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num,
      by rw [sum_fin_eq_two table50OnePrice_A]; norm_num⟩, fun x => ?_⟩
    obtain ⟨a0, ha0⟩ := table50OnePrice.h_row_min x q
    rw [sum_fin_eq_two table50OnePrice_A]
    have hb0 := (table50OnePrice.h_bounds x q ⟨0, table50OnePrice.hA⟩).2
    have hb1 := (table50OnePrice.h_bounds x q ⟨1, by have : table50OnePrice.A = 2 := rfl; omega⟩).2
    rcases fin_t50OP_A_cases a0 with ha_v | ha_v
    · have ha_eq : a0 = ⟨0, table50OnePrice.hA⟩ := Fin.ext ha_v
      rw [ha_eq] at ha0; rw [ha0]; push_cast
      linarith [show (table50OnePrice.c x q
          ⟨1, by have : table50OnePrice.A = 2 := rfl; omega⟩ : ℝ) ≤ 1 from
        by exact_mod_cast hb1]
    · have ha_eq : a0 = ⟨1, by have : table50OnePrice.A = 2 := rfl; omega⟩ := Fin.ext ha_v
      rw [ha_eq] at ha0; rw [ha0]; push_cast
      linarith [show (table50OnePrice.c x q ⟨0, table50OnePrice.hA⟩ : ℝ) ≤ 1 from
        by exact_mod_cast hb0]

/-- Two-price `50 × 18 × 2` witness theorem (§19.6):
    identical one-letter curve `(19.4)`, separation across `[17/1000, 28/75)`, and 1-price control
    with fractional chromatic number `25` and additive rate `(1/3) * log2 24`. -/
theorem witness_50x18x2_two_prices_core :
    (∀ x q a, table50.c x q a = 0 ∨ table50.c x q a = 1 / 2 ∨ table50.c x q a = 1) ∧
    (∀ s : ℝ, 0 ≤ s → (2 : ℝ) ^ (s / 3) * V_b table50 1 s =
      max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3))))) ∧
    (∀ s : ℝ, 0 ≤ s → V_b table50 1 s = V_b table100 1 s) ∧
    (let h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
     R_J table50 (1 / 3) h13 ≤ R_b table50 2 (1 / 3) / 2 ∧
     R_b table50 2 (1 / 3) / 2 < log2 (185 / 84) ∧ log2 (185 / 84) < R_C table50 (1 / 3) h13) ∧
    (∀ (D : ℚ) (hD_lo : 17 / 1000 ≤ D), D < 28 / 75 →
      let hD0 : 0 ≤ D := by linarith [hD_lo]
      R_J table50 D hD0 ≤ R_b table50 2 D / 2 ∧ R_b table50 2 D / 2 < R_C table50 D hD0) ∧
    (let h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
     R_J table50OnePrice (1 / 3) h13 = R_C table50OnePrice (1 / 3) h13 ∧
     R_C table50OnePrice (1 / 3) h13 = (1 / 3 : ℝ) * log2 24) := by
  have hprices : ∀ x q a, table50.c x q a = 0 ∨ table50.c x q a = 1 / 2 ∨ table50.c x q a = 1 := by
    intro x q a; rw [table50_c_apply]; by_cases hq : q.1 < 5
    · simp only [hq, ↓reduceDIte]; split_ifs <;>
        [exact Or.inr (Or.inr rfl); exact Or.inl rfl]
    · simp only [hq, ↓reduceDIte]; split <;> [exact Or.inl rfl; (split_ifs <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))]
  have hV_eq : ∀ s : ℝ, 0 ≤ s → V_b table50 1 s = V_b table100 1 s := by
    intro s hs; have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (s / 3) := by positivity
    have h1 := table50_S1_eq s hs; have h2 := table100_S1_eq s hs
    dsimp at h1 h2; exact mul_left_cancel₀ hz_pos.ne' (h1.trans h2.symm)
  obtain ⟨h1, h2⟩ := separation_100_50_from_curves table50 table50_S1_eq table50_S2_ge
  obtain ⟨hspec⟩ := table50OnePrice_spec
  have hctrl := theorem_G_exact_formula table50OnePrice 1 zero_lt_one 25 hspec (1 / 3)
    (by norm_num) (by norm_num)
  have hFt : F_t 25 (((1 / 3 : ℚ) : ℝ) / 1) = (1 / 3 : ℝ) * log2 24 := by
    dsimp [F_t]; have h1n : ¬ (((1 / 3 : ℚ) : ℝ) / 1 ≤ 0) := by norm_num
    have h2n : ¬ (((1 / 3 : ℚ) : ℝ) / 1 ≤ 1 / 25) := by norm_num
    have h3p : ((1 / 3 : ℚ) : ℝ) / 1 ≤ 1 / 2 := by norm_num
    simp only [h1n, ↓reduceIte, h2n, h3p]; norm_num
  refine ⟨hprices, table50_S1_eq, hV_eq, h1, h2, hctrl.1, ?_⟩; rw [hctrl.2, hFt]

/-- Restricted minimality (§19.6): polynomial identities `(z-1)(z-11)` and `5 m z^2 (B_{m,p} - A)`,
    minimality of `m = 10` (`p = 1`) and `m = 20` (`p = 2`), and 5 mark bits (`6 < 10`). -/
theorem restricted_minimality_50x18x2_core :
    let curveBmp : ℕ → ℕ → ℝ → ℝ := fun m p z =>
      (2 * (p : ℝ) * z + (5 * (m : ℝ) - 2 * (p : ℝ)) / z ^ 2) / (5 * (m : ℝ))
    (∀ z : ℝ, z ≠ 0 → 25 * z ^ 2 * (curveF z - curveA z ^ 2) = (z - 1) * (z - 11)) ∧
    (∀ (m p : ℕ) (z : ℝ), 0 < m → z ≠ 0 → 5 * (m : ℝ) * z ^ 2 * (curveBmp m p z - curveA z) =
        (z - 1) * (2 * (p : ℝ) * z ^ 2 + (2 * (p : ℝ) - 2 * (m : ℝ)) * z +
          (2 * (p : ℝ) - 5 * (m : ℝ)))) ∧
    (∀ m p : ℕ, 0 < m → (curveBmp m p 11 < curveA 11 ↔ 266 * p < 27 * m)) ∧
    (∀ (m p : ℕ) (z : ℝ), ((p = 1 ∧ 0 < m ∧ m ≤ 9) ∨ (p = 2 ∧ 0 < m ∧ m ≤ 19)) →
      11 ≤ z → curveF z ≤ max (curveA z ^ 2) (curveBmp m p z ^ 2)) ∧
    (∀ 𝒜 : Finset (Finset (Fin 4)), (∀ S ∈ 𝒜, ∀ T ∈ 𝒜, S ≠ T → ¬ S ⊆ T) → 𝒜.card ≤ 6 ∧ 6 < 10) := by
  intro curveBmp; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; dsimp [curveF, curveA]; field [hz]
  · intro m p z hm hz
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    dsimp [curveBmp, curveA]; field [hm_ne, hz]
  · intro m p hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; dsimp [curveBmp, curveA]
    have hdiff : (2 + 3 / 11) / 5 -
        (2 * (p : ℝ) * 11 + (5 * (m : ℝ) - 2 * (p : ℝ)) / 11 ^ 2) / (5 * (m : ℝ)) =
        10 * ((27 : ℝ) * (m : ℝ) - 266 * (p : ℝ)) / (605 * (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    constructor
    · intro hlt
      have hpos : 0 < 10 * ((27 : ℝ) * (m : ℝ) - 266 * (p : ℝ)) / (605 * (m : ℝ)) := by
        linarith [hdiff]
      have hnum : 0 < (27 : ℝ) * (m : ℝ) - 266 * (p : ℝ) := by
        have hmul := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 605 * (m : ℝ))).mp hpos
        linarith
      exact_mod_cast (show ((266 * p : ℕ) : ℝ) < ((27 * m : ℕ) : ℝ) by push_cast; linarith)
    · intro hlt
      have hnum : 0 < (27 : ℝ) * (m : ℝ) - 266 * (p : ℝ) := by
        have : ((266 * p : ℕ) : ℝ) < ((27 * m : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at this; linarith
      have hpos : 0 < 10 * ((27 : ℝ) * (m : ℝ) - 266 * (p : ℝ)) / (605 * (m : ℝ)) :=
        div_pos (by linarith) (by positivity)
      linarith [hdiff]
  · intro m p z hmp hz
    have hm_pos : 0 < m := hmp.elim (fun h => h.2.1) (fun h => h.2.1)
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos; have hz_pos : 0 < z := by linarith
    have hA_le_B11 : curveA 11 ≤ curveBmp m p 11 := by
      have hm27 : 27 * m ≤ 266 * p := by rcases hmp with ⟨rfl, _, hm9⟩ | ⟨rfl, _, hm19⟩ <;> omega
      have h11 : (5 * (m : ℝ) * 11 ^ 2) * (curveBmp m p 11 - curveA 11) =
          10 * (266 * (p : ℝ) - 27 * (m : ℝ)) := by
        dsimp [curveBmp, curveA]; field [hmR.ne']
      have hnn : 0 ≤ 10 * (266 * (p : ℝ) - 27 * (m : ℝ)) := by
        have : ((27 * m : ℕ) : ℝ) ≤ ((266 * p : ℕ) : ℝ) := by exact_mod_cast hm27
        push_cast at this; linarith
      have hmul := h11 ▸ hnn
      have : 0 ≤ curveBmp m p 11 - curveA 11 := (mul_nonneg_iff_of_pos_left (by positivity)).mp hmul
      linarith
    have hB_inc : curveBmp m p 11 ≤ curveBmp m p z := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by rcases hmp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
      have hdiff : curveBmp m p z - curveBmp m p 11 =
          (z - 11) * (2 * (p : ℝ) * 11 ^ 2 * z ^ 2 - (5 * (m : ℝ) - 2 * (p : ℝ)) * (z + 11)) /
            (5 * (m : ℝ) * 11 ^ 2 * z ^ 2) := by
        dsimp [curveBmp]; field [hmR.ne', hz_pos.ne']
      have hnum : 0 ≤ 2 * (p : ℝ) * 11 ^ 2 * z ^ 2 - (5 * (m : ℝ) - 2 * (p : ℝ)) * (z + 11) := by
        have hmp' : (m : ℝ) ≤ 10 * (p : ℝ) := by
          rcases hmp with ⟨rfl, _, hm9⟩ | ⟨rfl, _, hm19⟩ <;> norm_cast <;> omega
        have h1 : 5 * (m : ℝ) - 2 * (p : ℝ) ≤ 48 * (p : ℝ) := by linarith
        have h2 : (5 * (m : ℝ) - 2 * (p : ℝ)) * (z + 11) ≤ 48 * (p : ℝ) * (2 * z) := by
          have : z + 11 ≤ 2 * z := by { linarith }; have hpos_z : 0 ≤ z + 11 := by linarith
          have hp_nn : 0 ≤ 48 * (p : ℝ) := by { positivity }; nlinarith
        have h3 : 48 * (p : ℝ) * (2 * z) ≤ 2 * (p : ℝ) * 11 ^ 2 * z ^ 2 := by
          have : 96 * z ≤ 242 * z ^ 2 := by { nlinarith }; nlinarith
        linarith
      have hpos_d : 0 ≤ (z - 11) * (2 * (p : ℝ) * 11 ^ 2 * z ^ 2 -
          (5 * (m : ℝ) - 2 * (p : ℝ)) * (z + 11)) / (5 * (m : ℝ) * 11 ^ 2 * z ^ 2) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hz) hnum) (by positivity)
      linarith
    have hF_dec : curveF z ≤ curveF 11 := by dsimp [curveF]; gcongr
    have hF11 : curveF 11 = curveA 11 ^ 2 := by dsimp [curveF, curveA]; norm_num
    have hB_nn : 0 ≤ curveBmp m p 11 := by
      have hA11 : 0 ≤ curveA 11 := by { dsimp [curveA]; norm_num }; linarith
    have hBsq : curveA 11 ^ 2 ≤ curveBmp m p z ^ 2 := by
      have := le_trans hA_le_B11 hB_inc; exact pow_le_pow_left₀ (by dsimp [curveA]; norm_num) this 2
    exact le_trans (le_trans hF_dec (le_of_eq hF11)) (le_trans hBsq (le_max_right _ _))
  · intro 𝒜 hanti
    refine ⟨?_, by decide⟩; let G := Equiv.Perm (Fin 4)
    let pref (π : G) (d : ℕ) : Finset (Fin 4) := Finset.univ.filter (fun x => (π.symm x).1 < d)
    have hdisj : ∀ (π : G) (S1 S2 : Finset (Fin 4)), S1 ∈ 𝒜 → S2 ∈ 𝒜 →
        S1 = pref π S1.card → S2 = pref π S2.card → S1 = S2 := fun π S1 S2 h1 h2 hs1 hs2 => by
      have hsub_eq : ∀ {A B : Finset (Fin 4)}, A ∈ 𝒜 → B ∈ 𝒜 → A = pref π A.card →
          B = pref π B.card → A.card ≤ B.card → A = B := fun hA hB hsA hsB hle => by
        by_contra hne
        exact hanti _ hA _ hB hne fun x hx => by
          rw [hsA] at hx; rw [hsB]; exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hle⟩
      rcases le_total S1.card S2.card with hle | hle
      · exact hsub_eq h1 h2 hs1 hs2 hle
      · exact (hsub_eq h2 h1 hs2 hs1 hle).symm
    have hsum_le : ∑ S ∈ 𝒜, (Finset.univ.filter (fun π : G => S = pref π S.card)).card ≤
        Fintype.card G := by
      have hcard_bi : (𝒜.biUnion (fun S =>
          Finset.univ.filter (fun π : G => S = pref π S.card))).card =
          ∑ S ∈ 𝒜, (Finset.univ.filter (fun π : G => S = pref π S.card)).card :=
        Finset.card_biUnion fun S1 h1 S2 h2 hne => Finset.disjoint_left.mpr fun π h1p h2p =>
          hne (hdisj π S1 S2 h1 h2 (Finset.mem_filter.mp h1p).2 (Finset.mem_filter.mp h2p).2)
      rw [← hcard_bi]; exact Finset.card_le_univ _
    have hG_card : Fintype.card G = 24 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
    have hS_lb : ∀ S : Finset (Fin 4),
        4 ≤ (Finset.univ.filter (fun π : G => S = pref π S.card)).card := fun S => by
      let d := S.card; have hd4 : d ≤ 4 := by simpa [d] using Finset.card_le_univ S
      have hcomp_card : (Finset.univ \ S).card = 4 - d := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      let eS : S ≃ Fin d := Fintype.equivFinOfCardEq (by simp [d])
      let eSc : (Finset.univ \ S : Finset (Fin 4)) ≃ Fin (4 - d) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcomp_card])
      have hge_of : ∀ (π : { π : G // S = pref π d }) (x : Fin 4),
          x ∉ S → d ≤ (π.1.symm x).1 := fun π x hx => by
        by_contra hlt
        exact hx (π.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩)
      let eFib : (Equiv.Perm (Fin d) × Equiv.Perm (Fin (4 - d))) ≃
          { π : G // S = pref π d } :=
        { toFun := fun pq => let π_symm : Fin 4 → Fin 4 := fun x =>
              if hx : x ∈ S then ⟨(pq.1 (eS ⟨x, hx⟩)).1, by omega⟩
              else ⟨d + (pq.2 (eSc ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)).1, by omega⟩
            have hinj : Function.Injective π_symm := fun x1 x2 heq => by
              by_cases h1 : x1 ∈ S <;> by_cases h2 : x2 ∈ S <;>
                simp only [π_symm, h1, h2, ↓reduceDIte, Fin.ext_iff] at heq
              · exact Subtype.ext_iff.mp (eS.injective (pq.1.injective (Fin.ext heq)))
              · have := (pq.1 (eS ⟨x1, h1⟩)).2; omega
              · have := (pq.1 (eS ⟨x2, h2⟩)).2; omega
              · have hval : pq.2 (eSc ⟨x1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩) =
                    pq.2 (eSc ⟨x2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩) :=
                  Fin.ext (by omega)
                exact congrArg Subtype.val (eSc.injective (pq.2.injective hval))
            let π0 : G := (Equiv.ofBijective π_symm
              ((Fintype.bijective_iff_injective_and_card π_symm).mpr ⟨hinj, rfl⟩)).symm
            ⟨π0, by
              ext x; simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [show π0.symm x = π_symm x from rfl]; by_cases hx : x ∈ S
              · simp [hx, π_symm, (pq.1 (eS ⟨x, hx⟩)).2]
              · simp only [hx, π_symm, ↓reduceDIte]
                simp only [false_iff, not_lt]; exact Nat.le_add_right _ _⟩
          invFun := fun π =>
            (Equiv.ofBijective (fun i : Fin d => ⟨(π.1.symm (eS.symm i).1).1,
                (Finset.mem_filter.mp (by rw [← π.2]; exact (eS.symm i).2 :
                  (eS.symm i).1 ∈ pref π.1 d)).2⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
                have h1 := Fin.ext_iff.mp hab
                exact eS.symm.injective (Subtype.ext (π.1.symm.injective (Fin.ext h1))),
                rfl⟩), Equiv.ofBijective (fun j : Fin (4 - d) =>
                ⟨(π.1.symm (eSc.symm j).1).1 - d, by
                  have hj := j.2; have := (π.1.symm (eSc.symm j).1).2; omega⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
                have ha := hge_of π _ (Finset.mem_sdiff.mp (eSc.symm a).2).2
                have hb := hge_of π _ (Finset.mem_sdiff.mp (eSc.symm b).2).2
                have := Fin.ext_iff.mp hab
                exact eSc.symm.injective (Subtype.ext (π.1.symm.injective
                  (Fin.ext (by dsimp at this; omega)))), rfl⟩))
          left_inv := fun pq => Prod.ext
            (Equiv.ext fun i => Fin.ext (by
              dsimp; simp only [(eS.symm i).2, ↓reduceDIte]
              change (pq.1 (eS ⟨(eS.symm i).1, (eS.symm i).2⟩)).1 = (pq.1 i).1
              rw [eS.apply_symm_apply i]))
            (Equiv.ext fun i => Fin.ext (by
              have hi : (eSc.symm i).1 ∉ S := (Finset.mem_sdiff.mp (eSc.symm i).2).2
              dsimp; simp only [hi, ↓reduceDIte]
              change d + (pq.2 (eSc ⟨(eSc.symm i).1,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)).1 - d = (pq.2 i).1
              rw [eSc.apply_symm_apply i]; omega))
          right_inv := fun π => by
            refine Subtype.ext (Equiv.symm_bijective.injective (Equiv.ext fun x => ?_))
            dsimp; by_cases hx : x ∈ S
            · simp only [hx, ↓reduceDIte]; rw [Fin.ext_iff]
              change (π.1.symm (eS.symm (eS ⟨x, hx⟩)).1).1 = (π.1.symm x).1
              rw [eS.symm_apply_apply ⟨x, hx⟩]
            · simp only [hx, ↓reduceDIte]; rw [Fin.ext_iff]
              change d + ((π.1.symm (eSc.symm (eSc ⟨x,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)).1).1 - d) = (π.1.symm x).1
              rw [eSc.symm_apply_apply]; dsimp only; have := hge_of π x hx; omega }
      have hcard_eq : (Finset.univ.filter (fun π : G => S = pref π d)).card =
          Nat.factorial d * Nat.factorial (4 - d) := by
        rw [← Fintype.card_subtype (fun π : G => S = pref π d),
          ← Fintype.card_congr eFib, Fintype.card_prod,
          Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
      have hfac : ∀ k : ℕ, k ≤ 4 → 4 ≤ Nat.factorial k * Nat.factorial (4 - k) := by
        intro k hk; interval_cases k <;> decide
      rw [hcard_eq]; exact hfac d hd4
    have h4mul : 4 * 𝒜.card ≤ 24 := by
      calc 4 * 𝒜.card = ∑ _S ∈ 𝒜, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ S ∈ 𝒜, (Finset.univ.filter (fun π : G => S = pref π S.card)).card :=
            Finset.sum_le_sum (fun S _ => hS_lb S)
        _ ≤ Fintype.card G := hsum_le
        _ = 24 := hG_card
    omega
end Witness50x18x2
end UMT2
