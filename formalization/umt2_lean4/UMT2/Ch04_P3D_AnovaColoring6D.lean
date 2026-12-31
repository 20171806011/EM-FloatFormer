/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch04_P0_Coding
public import UMT2.Ch04_P2_GridAndPermTest
public import UMT2.Ch04_P3A_InfoAndDomination
public import UMT2.Ch04_P3C_Soundness6AB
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
# UMT-2 Chapter 4 Part 3D: ANOVA Coloring & Soundness Module 6D
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

section AnovaColoring6D

/-! ### Soundness Module 6D: Dimension-Free ANOVA Coloring Lemma (§5.1, `C_d = 10^5 q^2`) -/

noncomputable def vecInnerQ {q d : ℕ}
    (u v : (Fin d → Fin q) → Fin q → ℝ) : ℝ :=
  (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * v x y

noncomputable def vecNormSqQ {q d : ℕ}
    (u : (Fin d → Fin q) → Fin q → ℝ) : ℝ :=
  vecInnerQ u u

noncomputable def avgCoordOp {q d : ℕ} (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) : (Fin d → Fin q) → Fin q → ℝ :=
  fun x y => (1 / (q : ℝ)) * ∑ a : Fin q, φ (Function.update x i a) y

noncomputable def diffCoordOp {q d : ℕ} (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) : (Fin d → Fin q) → Fin q → ℝ :=
  fun x y => φ x y - avgCoordOp i φ x y

noncomputable def offDiagCoordOp {q d : ℕ} (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) : (Fin d → Fin q) → Fin q → ℝ :=
  fun x y => (1 / ((q : ℝ) - 1)) * ∑ a ∈ Finset.univ.erase (x i), φ (Function.update x i a) y

noncomputable def applyCoordList {q d : ℕ}
    (op : Fin d → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ) :
    List (Fin d) → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ
  | [], φ => φ
  | i :: l, φ => op i (applyCoordList op l φ)

noncomputable def anovaComp {q d : ℕ} (S : Finset (Fin d))
    (φ : (Fin d → Fin q) → Fin q → ℝ) : (Fin d → Fin q) → Fin q → ℝ :=
  applyCoordList (fun i => if i ∈ S then diffCoordOp i else avgCoordOp i) (List.finRange d) φ

private lemma vecInnerQ_add_left {q d : ℕ} (u₁ u₂ v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (fun x y => u₁ x y + u₂ x y) v = vecInnerQ u₁ v + vecInnerQ u₂ v := by
  unfold vecInnerQ
  have h1 : ∑ x : Fin d → Fin q, ∑ y : Fin q, (u₁ x y + u₂ x y) * v x y =
      (∑ x : Fin d → Fin q, ∑ y : Fin q, u₁ x y * v x y) +
      ∑ x : Fin d → Fin q, ∑ y : Fin q, u₂ x y * v x y := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [h1, mul_add]

private lemma vecInnerQ_add_right {q d : ℕ} (u v₁ v₂ : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ u (fun x y => v₁ x y + v₂ x y) = vecInnerQ u v₁ + vecInnerQ u v₂ := by
  unfold vecInnerQ
  have h1 : ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * (v₁ x y + v₂ x y) =
      (∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * v₁ x y) +
      ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * v₂ x y := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, mul_add]

private lemma vecInnerQ_smul_left {q d : ℕ} (c : ℝ) (u v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (fun x y => c * u x y) v = c * vecInnerQ u v := by
  unfold vecInnerQ
  have h1 : ∑ x : Fin d → Fin q, ∑ y : Fin q, (c * u x y) * v x y =
      c * ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * v x y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring))
  rw [h1]; ring

lemma vecInnerQ_smul_right {q d : ℕ} (c : ℝ) (u v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ u (fun x y => c * v x y) = c * vecInnerQ u v := by
  unfold vecInnerQ
  have h1 : ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * (c * v x y) =
      c * ∑ x : Fin d → Fin q, ∑ y : Fin q, u x y * v x y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring))
  rw [h1]; ring

private lemma vecInnerQ_symm {q d : ℕ} (u v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ u v = vecInnerQ v u := by
  unfold vecInnerQ
  congr 1
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => mul_comm _ _))

lemma vecNormSqQ_nonneg {q d : ℕ} (u : (Fin d → Fin q) → Fin q → ℝ) :
    0 ≤ vecNormSqQ u := by
  unfold vecNormSqQ vecInnerQ
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)))

def updateInvEquiv {q d : ℕ} (i : Fin d) :
    (Fin d → Fin q) × Fin q ≃ (Fin d → Fin q) × Fin q where
  toFun xa := (Function.update xa.1 i xa.2, xa.1 i)
  invFun yb := (Function.update yb.1 i yb.2, yb.1 i)
  left_inv xa := by
    ext j
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · simp
  right_inv yb := by
    ext j
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · simp

private lemma sum_update_equiv {q d : ℕ} (i : Fin d) (f : (Fin d → Fin q) → ℝ) :
    (∑ x : Fin d → Fin q, ∑ a : Fin q, f (Function.update x i a)) =
      (q : ℝ) * ∑ x : Fin d → Fin q, f x := by
  have h0 : (∑ x : Fin d → Fin q, ∑ a : Fin q, f (Function.update x i a)) =
      ∑ xa : (Fin d → Fin q) × Fin q, f (Function.update xa.1 i xa.2) :=
    (Fintype.sum_prod_type (fun xa : (Fin d → Fin q) × Fin q =>
      f (Function.update xa.1 i xa.2))).symm
  rw [h0]
  have h1 := Fintype.sum_equiv (updateInvEquiv (q := q) (d := d) i)
    (fun xa => f (Function.update xa.1 i xa.2)) (fun yb => f yb.1) (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

private lemma avgCoordOp_comm {q d : ℕ} (i j : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    avgCoordOp i (avgCoordOp j φ) = avgCoordOp j (avgCoordOp i φ) := by
  ext x y
  unfold avgCoordOp
  by_cases hij : i = j
  · subst hij; rfl
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
    rw [Function.update_comm (Ne.symm hij)]

private lemma avgCoordOp_idem {q d : ℕ} (hq : 0 < q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    avgCoordOp i (avgCoordOp i φ) = avgCoordOp i φ := by
  ext x y
  unfold avgCoordOp
  have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hpt : ∀ a : Fin q,
      (1 / (q : ℝ)) * ∑ b : Fin q, φ (Function.update (Function.update x i a) i b) y =
      (1 / (q : ℝ)) * ∑ b : Fin q, φ (Function.update x i b) y := fun a => by
    congr 1; refine Finset.sum_congr rfl (fun b _ => ?_); rw [Function.update_idem]
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field [hqR]

private lemma avgCoordOp_selfAdj {q d : ℕ} (i : Fin d)
    (u v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (avgCoordOp i u) v = vecInnerQ u (avgCoordOp i v) := by
  unfold vecInnerQ avgCoordOp
  congr 1
  have hl : (∑ x : Fin d → Fin q, ∑ y : Fin q,
      ((1 / (q : ℝ)) * ∑ a : Fin q, u (Function.update x i a) y) * v x y) =
      (1 / (q : ℝ)) * ∑ y : Fin q, ∑ xa : (Fin d → Fin q) × Fin q,
        u (Function.update xa.1 i xa.2) y * v xa.1 y := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ => by ring))
  have hr : (∑ x : Fin d → Fin q, ∑ y : Fin q,
      u x y * ((1 / (q : ℝ)) * ∑ a : Fin q, v (Function.update x i a) y)) =
      (1 / (q : ℝ)) * ∑ y : Fin q, ∑ xa : (Fin d → Fin q) × Fin q,
        u xa.1 y * v (Function.update xa.1 i xa.2) y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ => by ring))
  rw [hl, hr]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Fintype.sum_equiv (updateInvEquiv (q := q) (d := d) i) _ _ (fun xa => ?_)
  dsimp [updateInvEquiv]
  have h1 : Function.update (Function.update xa.1 i xa.2) i (xa.1 i) = xa.1 := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [h1, mul_comm]

private lemma diffCoordOp_comm_avg {q d : ℕ} (i j : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (avgCoordOp j φ) = avgCoordOp j (diffCoordOp i φ) := by
  ext x y
  unfold diffCoordOp avgCoordOp
  simp_rw [Finset.sum_sub_distrib, mul_sub]
  have hc := congrFun (congrFun (avgCoordOp_comm i j φ) x) y
  unfold avgCoordOp at hc
  rw [hc]

private lemma diffCoordOp_comm {q d : ℕ} (i j : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (diffCoordOp j φ) = diffCoordOp j (diffCoordOp i φ) := by
  ext x y
  unfold diffCoordOp
  have h1 : avgCoordOp i (fun x' y' => φ x' y' - avgCoordOp j φ x' y') x y =
      avgCoordOp i φ x y - avgCoordOp i (avgCoordOp j φ) x y := by
    unfold avgCoordOp
    simp_rw [Finset.sum_sub_distrib, mul_sub]
  have h2 : avgCoordOp j (fun x' y' => φ x' y' - avgCoordOp i φ x' y') x y =
      avgCoordOp j φ x y - avgCoordOp j (avgCoordOp i φ) x y := by
    unfold avgCoordOp
    simp_rw [Finset.sum_sub_distrib, mul_sub]
  rw [h1, h2, avgCoordOp_comm i j φ]
  ring

private lemma diffCoordOp_selfAdj {q d : ℕ} (i : Fin d)
    (u v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (diffCoordOp i u) v = vecInnerQ u (diffCoordOp i v) := by
  have heq1 : diffCoordOp i u = fun x y => u x y + (-1 : ℝ) * avgCoordOp i u x y := by
    ext x y; unfold diffCoordOp; ring
  have heq2 : diffCoordOp i v = fun x y => v x y + (-1 : ℝ) * avgCoordOp i v x y := by
    ext x y; unfold diffCoordOp; ring
  rw [heq1, heq2, vecInnerQ_add_left, vecInnerQ_add_right, vecInnerQ_smul_left,
    vecInnerQ_smul_right, avgCoordOp_selfAdj]

private lemma avgCoordOp_diffCoordOp {q d : ℕ} (hq : 0 < q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    avgCoordOp i (diffCoordOp i φ) = fun _ _ => 0 := by
  ext x y
  have h1 : avgCoordOp i (diffCoordOp i φ) x y =
      avgCoordOp i φ x y - avgCoordOp i (avgCoordOp i φ) x y := by
    unfold diffCoordOp avgCoordOp
    simp_rw [Finset.sum_sub_distrib, mul_sub]
  rw [h1, avgCoordOp_idem hq i φ, sub_self]

private lemma diffCoordOp_avgCoordOp {q d : ℕ} (hq : 0 < q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (avgCoordOp i φ) = fun _ _ => 0 := by
  rw [diffCoordOp_comm_avg, avgCoordOp_diffCoordOp hq i φ]

private lemma diffCoordOp_idem {q d : ℕ} (hq : 0 < q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (diffCoordOp i φ) = diffCoordOp i φ := by
  ext x y
  unfold diffCoordOp
  have h0 := congrFun (congrFun (avgCoordOp_diffCoordOp hq i φ) x) y
  unfold diffCoordOp at h0
  rw [h0, sub_zero]

private lemma offDiagCoordOp_eq {q d : ℕ} (hq : 2 ≤ q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    let lam : ℝ := 1 / ((q : ℝ) - 1)
    offDiagCoordOp i φ = fun x y => avgCoordOp i φ x y - lam * diffCoordOp i φ x y := by
  intro lam
  ext x y
  unfold offDiagCoordOp diffCoordOp avgCoordOp
  have hsplit := Finset.add_sum_erase Finset.univ (fun a : Fin q => φ (Function.update x i a) y)
    (Finset.mem_univ (x i))
  have hself : Function.update x i (x i) = x := by
    funext j
    by_cases hj : j = i
    · rw [hj, Function.update_self]
    · exact Function.update_of_ne hj (x i) x
  rw [hself] at hsplit
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqm1 : (q : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    linarith
  have hsum_er : ∑ a ∈ Finset.univ.erase (x i), φ (Function.update x i a) y =
      (∑ a : Fin q, φ (Function.update x i a) y) - φ x y := by linarith
  rw [hsum_er]
  dsimp [lam]
  field_simp [hq0, hqm1]; ring

private lemma offDiagCoordOp_avg {q d : ℕ} (hq : 2 ≤ q) (i j : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (avgCoordOp j φ) = avgCoordOp j (offDiagCoordOp i φ) := by
  rw [offDiagCoordOp_eq hq i, offDiagCoordOp_eq hq i]
  ext x y
  have h1 : avgCoordOp j (fun x' y' => avgCoordOp i φ x' y' -
      (1 / ((q : ℝ) - 1)) * diffCoordOp i φ x' y') x y =
      avgCoordOp j (avgCoordOp i φ) x y -
      (1 / ((q : ℝ) - 1)) * avgCoordOp j (diffCoordOp i φ) x y := by
    unfold avgCoordOp
    simp_rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
    ring
  rw [h1, avgCoordOp_comm i j φ, diffCoordOp_comm_avg i j φ]

private lemma offDiagCoordOp_diff {q d : ℕ} (hq : 2 ≤ q) (i j : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (diffCoordOp j φ) = diffCoordOp j (offDiagCoordOp i φ) := by
  rw [offDiagCoordOp_eq hq i, offDiagCoordOp_eq hq i]
  ext x y
  have h1 : diffCoordOp j (fun x' y' => avgCoordOp i φ x' y' -
      (1 / ((q : ℝ) - 1)) * diffCoordOp i φ x' y') x y =
      diffCoordOp j (avgCoordOp i φ) x y -
      (1 / ((q : ℝ) - 1)) * diffCoordOp j (diffCoordOp i φ) x y := by
    unfold diffCoordOp avgCoordOp
    simp_rw [sub_eq_add_neg, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [h1, diffCoordOp_comm_avg j i φ, diffCoordOp_comm i j φ]

private lemma offDiagCoordOp_avg_self {q d : ℕ} (hq : 2 ≤ q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (avgCoordOp i φ) = avgCoordOp i φ := by
  rw [offDiagCoordOp_eq hq i, avgCoordOp_idem (by omega) i φ, diffCoordOp_avgCoordOp (by omega) i φ]
  ext x y; simp

private lemma offDiagCoordOp_diff_self {q d : ℕ} (hq : 2 ≤ q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (diffCoordOp i φ) =
      fun x y => -(1 / ((q : ℝ) - 1)) * diffCoordOp i φ x y := by
  rw [offDiagCoordOp_eq hq i, avgCoordOp_diffCoordOp (by omega) i φ,
    diffCoordOp_idem (by omega) i φ]
  ext x y; simp

private lemma applyCoordList_add {q d : ℕ}
    (op : Fin d → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ)
    (hop_add : ∀ i φ₁ φ₂, op i (fun x y => φ₁ x y + φ₂ x y) =
      fun x y => op i φ₁ x y + op i φ₂ x y) :
    ∀ (l : List (Fin d)) (φ₁ φ₂ : (Fin d → Fin q) → Fin q → ℝ),
      applyCoordList op l (fun x y => φ₁ x y + φ₂ x y) =
        fun x y => applyCoordList op l φ₁ x y + applyCoordList op l φ₂ x y
  | [], _, _ => rfl
  | i :: l, φ₁, φ₂ => by
      dsimp only [applyCoordList]
      rw [applyCoordList_add op hop_add l φ₁ φ₂, hop_add i]

private lemma applyCoordList_smul {q d : ℕ}
    (op : Fin d → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ)
    (hop_smul : ∀ i (c : ℝ) φ, op i (fun x y => c * φ x y) = fun x y => c * op i φ x y) :
    ∀ (l : List (Fin d)) (c : ℝ) (φ : (Fin d → Fin q) → Fin q → ℝ),
      applyCoordList op l (fun x y => c * φ x y) =
        fun x y => c * applyCoordList op l φ x y
  | [], _, _ => rfl
  | i :: l, c, φ => by
      dsimp only [applyCoordList]
      rw [applyCoordList_smul op hop_smul l c φ, hop_smul i]

lemma applyCoordList_sum {q d : ℕ}
    (op : Fin d → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ)
    (hop_add : ∀ i φ₁ φ₂, op i (fun x y => φ₁ x y + φ₂ x y) =
      fun x y => op i φ₁ x y + op i φ₂ x y)
    (hop_zero : ∀ i, op i (fun _ _ => 0) = fun _ _ => 0)
    {ι : Type*} (s : Finset ι) (l : List (Fin d))
    (φs : ι → (Fin d → Fin q) → Fin q → ℝ) :
    applyCoordList op l (fun x y => ∑ a ∈ s, φs a x y) =
      fun x y => ∑ a ∈ s, applyCoordList op l (φs a) x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      clear φs
      induction l with
      | nil => rfl
      | cons i l ih => dsimp [applyCoordList]; rw [ih, hop_zero]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [applyCoordList_add op hop_add l (φs a) (fun x y => ∑ b ∈ s, φs b x y), ih]

private lemma avgCoordOp_add {q d : ℕ} (i : Fin d) (φ₁ φ₂ : (Fin d → Fin q) → Fin q → ℝ) :
    avgCoordOp i (fun x y => φ₁ x y + φ₂ x y) =
      fun x y => avgCoordOp i φ₁ x y + avgCoordOp i φ₂ x y := by
  ext x y; unfold avgCoordOp; simp_rw [Finset.sum_add_distrib, mul_add]

private lemma avgCoordOp_smul {q d : ℕ} (i : Fin d) (c : ℝ) (φ : (Fin d → Fin q) → Fin q → ℝ) :
    avgCoordOp i (fun x y => c * φ x y) = fun x y => c * avgCoordOp i φ x y := by
  ext x y; unfold avgCoordOp; simp_rw [← Finset.mul_sum]; ring

private lemma avgCoordOp_zero {q d : ℕ} (i : Fin d) :
    avgCoordOp (q := q) (d := d) i (fun _ _ => 0) = fun _ _ => 0 := by
  ext x y; unfold avgCoordOp; simp

private lemma diffCoordOp_add {q d : ℕ} (i : Fin d) (φ₁ φ₂ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (fun x y => φ₁ x y + φ₂ x y) =
      fun x y => diffCoordOp i φ₁ x y + diffCoordOp i φ₂ x y := by
  ext x y; unfold diffCoordOp
  rw [congrFun (congrFun (avgCoordOp_add i φ₁ φ₂) x) y]
  ring

private lemma diffCoordOp_smul {q d : ℕ} (i : Fin d) (c : ℝ) (φ : (Fin d → Fin q) → Fin q → ℝ) :
    diffCoordOp i (fun x y => c * φ x y) = fun x y => c * diffCoordOp i φ x y := by
  ext x y; unfold diffCoordOp
  rw [congrFun (congrFun (avgCoordOp_smul i c φ) x) y]
  ring

private lemma diffCoordOp_zero {q d : ℕ} (i : Fin d) :
    diffCoordOp (q := q) (d := d) i (fun _ _ => 0) = fun _ _ => 0 := by
  ext x y; unfold diffCoordOp; rw [avgCoordOp_zero]; simp

lemma offDiagCoordOp_add {q d : ℕ} (i : Fin d) (φ₁ φ₂ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (fun x y => φ₁ x y + φ₂ x y) =
      fun x y => offDiagCoordOp i φ₁ x y + offDiagCoordOp i φ₂ x y := by
  ext x y; unfold offDiagCoordOp; simp_rw [Finset.sum_add_distrib, mul_add]

private lemma offDiagCoordOp_smul {q d : ℕ} (i : Fin d) (c : ℝ)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    offDiagCoordOp i (fun x y => c * φ x y) = fun x y => c * offDiagCoordOp i φ x y := by
  ext x y; unfold offDiagCoordOp; simp_rw [← Finset.mul_sum]; ring

lemma offDiagCoordOp_zero {q d : ℕ} (i : Fin d) :
    offDiagCoordOp (q := q) (d := d) i (fun _ _ => 0) = fun _ _ => 0 := by
  ext x y; unfold offDiagCoordOp; simp

private lemma applyCoordList_comm_single {q d : ℕ}
    (op : Fin d → ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ)
    (sop : ((Fin d → Fin q) → Fin q → ℝ) → (Fin d → Fin q) → Fin q → ℝ)
    (hcomm : ∀ j φ, op j (sop φ) = sop (op j φ)) :
    ∀ (l : List (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
      applyCoordList op l (sop φ) = sop (applyCoordList op l φ)
  | [], _ => rfl
  | j :: l, φ => by
      dsimp only [applyCoordList]
      rw [applyCoordList_comm_single op sop hcomm l φ, hcomm j]

private lemma anova_sum_subsets {q d : ℕ} :
    ∀ (l : List (Fin d)) (_ : l.Nodup) (φ : (Fin d → Fin q) → Fin q → ℝ) (x : Fin d → Fin q)
      (y : Fin q),
      ∑ S ∈ l.toFinset.powerset,
        applyCoordList (fun i => if i ∈ S then diffCoordOp i else avgCoordOp i) l φ x y = φ x y
  | [], _, _, _, _ => by simp [applyCoordList]
  | i :: l, hl, φ, x, y => by
      have hi_not : i ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have hi_fin : i ∉ l.toFinset := by simpa using hi_not
      have htoF : (i :: l).toFinset = insert i l.toFinset := by simp
      rw [htoF, Finset.powerset_insert]
      have hdisj : Disjoint l.toFinset.powerset (Finset.image (insert i) l.toFinset.powerset) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        have h1 : i ∈ insert i T := Finset.mem_insert_self i T
        have h2 : i ∉ l.toFinset := hi_fin
        exact h2 (Finset.mem_powerset.mp hS1 h1)
      rw [Finset.sum_union hdisj]
      have h1 : ∑ S ∈ l.toFinset.powerset,
          applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j)
            (i :: l) φ x y =
          avgCoordOp i (fun x' y' => ∑ S ∈ l.toFinset.powerset,
            applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j)
              l φ x' y') x y := by
        have hpt : ∀ S ∈ l.toFinset.powerset,
            applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) (i :: l) φ x y =
            avgCoordOp i (applyCoordList
              (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ) x y := by
          intro S hS
          have hnotS : i ∉ S := fun h => hi_fin (Finset.mem_powerset.mp hS h)
          simp [applyCoordList, hnotS]
        rw [Finset.sum_congr rfl hpt]
        have heq := congrFun (congrFun (applyCoordList_sum (fun _ => avgCoordOp i)
          (fun _ => avgCoordOp_add i) (fun _ => avgCoordOp_zero i) l.toFinset.powerset [i]
          (fun S => applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ))
          x) y
        exact heq.symm
      have h2 : ∑ S ∈ Finset.image (insert i) l.toFinset.powerset,
          applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j)
            (i :: l) φ x y =
          diffCoordOp i (fun x' y' => ∑ S ∈ l.toFinset.powerset,
            applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j)
              l φ x' y') x y := by
        rw [Finset.sum_image (fun S1 hS1 S2 hS2 heq => by
          have h1n : i ∉ S1 := fun h => hi_fin (Finset.mem_powerset.mp hS1 h)
          have h2n : i ∉ S2 := fun h => hi_fin (Finset.mem_powerset.mp hS2 h)
          ext a
          have ha := Finset.ext_iff.mp heq a
          by_cases hai : a = i
          · subst hai; tauto
          · simpa [hai] using ha)]
        have hpt : ∀ S ∈ l.toFinset.powerset,
            applyCoordList (fun j => if j ∈ insert i S then diffCoordOp j else avgCoordOp j)
              (i :: l) φ x y =
            diffCoordOp i (applyCoordList
              (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ) x y := by
          intro S hS
          have hsame : applyCoordList
              (fun j => if j ∈ insert i S then diffCoordOp j else avgCoordOp j) l φ =
              applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ := by
            have hin : ∀ (l0 : List (Fin d)), (∀ j ∈ l0, j ≠ i) →
                applyCoordList
                  (fun j => if j ∈ insert i S then diffCoordOp j else avgCoordOp j) l0 φ =
                applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l0 φ := by
              intro l0 hl0
              induction l0 with
              | nil => rfl
              | cons k l0' ih0 =>
                  dsimp only [applyCoordList]
                  have hne : k ≠ i := hl0 k (List.mem_cons_self)
                  rw [ih0 (fun j hj => hl0 j (List.mem_cons_of_mem _ hj))]
                  simp [hne]
            exact hin l (fun j hj heq => hi_not (heq ▸ hj))
          dsimp only [applyCoordList]
          simp only [Finset.mem_insert_self, ↓reduceIte]
          rw [hsame]
        rw [Finset.sum_congr rfl hpt]
        have heq := congrFun (congrFun (applyCoordList_sum (fun _ => diffCoordOp i)
          (fun _ => diffCoordOp_add i) (fun _ => diffCoordOp_zero i) l.toFinset.powerset [i]
          (fun S => applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ))
          x) y
        exact heq.symm
      have hih : ∀ x' y', (∑ S ∈ l.toFinset.powerset,
          applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ x' y') =
          φ x' y' := fun x' y' => anova_sum_subsets l hl' φ x' y'
      have hih_fun : (fun x' y' => ∑ S ∈ l.toFinset.powerset,
          applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j)
            l φ x' y') = φ := by
        ext x' y'; exact hih x' y'
      rw [h1, h2, hih_fun]
      unfold diffCoordOp
      ring

lemma anova_sum_all {q d : ℕ} (φ : (Fin d → Fin q) → Fin q → ℝ) (x : Fin d → Fin q)
    (y : Fin q) :
    ∑ S : Finset (Fin d), anovaComp S φ x y = φ x y := by
  have hpow : (Finset.univ : Finset (Finset (Fin d))) = (List.finRange d).toFinset.powerset := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_powerset, true_iff]
    intro i _
    exact List.mem_toFinset.mpr (List.mem_finRange i)
  rw [Finset.sum_congr hpow (fun _ _ => rfl)]
  exact anova_sum_subsets (List.finRange d) (List.nodup_finRange d) φ x y

private lemma anova_mixed_orthog {q d : ℕ} (hq : 0 < q) :
    ∀ (l : List (Fin d)) (S₁ S₂ : Finset (Fin d)) (φ ψ : (Fin d → Fin q) → Fin q → ℝ),
      (∃ i ∈ l, (i ∈ S₁ ↔ i ∉ S₂)) →
      vecInnerQ
        (applyCoordList (fun j => if j ∈ S₁ then diffCoordOp j else avgCoordOp j) l φ)
        (applyCoordList (fun j => if j ∈ S₂ then diffCoordOp j else avgCoordOp j) l ψ) = 0
  | [], _, _, _, _, ⟨i, hi, _⟩ => by simp at hi
  | j :: l, S₁, S₂, φ, ψ, ⟨i, hi, hdiff⟩ => by
      dsimp only [applyCoordList]
      have hcomm1_S2 : ∀ (k : Fin d) (ψ0 : (Fin d → Fin q) → Fin q → ℝ),
          (if k ∈ S₂ then diffCoordOp k else avgCoordOp k) (avgCoordOp j ψ0) =
          avgCoordOp j ((if k ∈ S₂ then diffCoordOp k else avgCoordOp k) ψ0) := fun k ψ0 => by
        split_ifs
        · exact diffCoordOp_comm_avg k j ψ0
        · exact avgCoordOp_comm k j ψ0
      have hcomm2_S2 : ∀ (k : Fin d) (ψ0 : (Fin d → Fin q) → Fin q → ℝ),
          (if k ∈ S₂ then diffCoordOp k else avgCoordOp k) (diffCoordOp j ψ0) =
          diffCoordOp j ((if k ∈ S₂ then diffCoordOp k else avgCoordOp k) ψ0) := fun k ψ0 => by
        split_ifs
        · exact diffCoordOp_comm k j ψ0
        · exact (diffCoordOp_comm_avg j k ψ0).symm
      by_cases hj_diff : j ∈ S₁ ↔ j ∉ S₂
      · by_cases hj1 : j ∈ S₁
        · have hj2 : j ∉ S₂ := hj_diff.mp hj1
          simp only [hj1, ↓reduceIte, hj2]
          rw [diffCoordOp_selfAdj j, diffCoordOp_avgCoordOp hq j]
          unfold vecInnerQ; simp
        · have hj2 : j ∈ S₂ := of_not_not (fun h => hj1 (hj_diff.mpr h))
          simp only [hj1, ↓reduceIte, hj2]
          rw [avgCoordOp_selfAdj j, avgCoordOp_diffCoordOp hq j]
          unfold vecInnerQ; simp
      · have hj_ne : i ≠ j := fun heq => hj_diff (heq ▸ hdiff)
        have hi' : i ∈ l := (List.mem_cons.mp hi).resolve_left hj_ne
        have hsame : j ∈ S₁ ↔ j ∈ S₂ := by tauto
        by_cases hj1 : j ∈ S₁
        · have hj2 : j ∈ S₂ := hsame.mp hj1
          simp only [hj1, ↓reduceIte, hj2]
          rw [diffCoordOp_selfAdj j, diffCoordOp_idem hq j,
            ← applyCoordList_comm_single _ (diffCoordOp j) hcomm2_S2 l]
          exact anova_mixed_orthog hq l S₁ S₂ φ (diffCoordOp j ψ) ⟨i, hi', hdiff⟩
        · have hj2 : j ∉ S₂ := fun h => hj1 (hsame.mpr h)
          simp only [hj1, ↓reduceIte, hj2]
          rw [avgCoordOp_selfAdj j, avgCoordOp_idem hq j,
            ← applyCoordList_comm_single _ (avgCoordOp j) hcomm1_S2 l]
          exact anova_mixed_orthog hq l S₁ S₂ φ (avgCoordOp j ψ) ⟨i, hi', hdiff⟩

lemma anovaComp_orthog {q d : ℕ} (hq : 0 < q) {S₁ S₂ : Finset (Fin d)} (hne : S₁ ≠ S₂)
    (φ ψ : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (anovaComp S₁ φ) (anovaComp S₂ ψ) = 0 := by
  have hex : ∃ i : Fin d, (i ∈ S₁ ↔ i ∉ S₂) := by
    by_contra hnone
    apply hne
    ext i
    have hnone' := not_exists.mp hnone i
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all
  obtain ⟨i, hi⟩ := hex
  exact anova_mixed_orthog hq (List.finRange d) S₁ S₂ φ ψ ⟨i, List.mem_finRange i, hi⟩

lemma vecInnerQ_sum_left {q d : ℕ} {ι : Type*} (s : Finset ι)
    (us : ι → (Fin d → Fin q) → Fin q → ℝ) (v : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ (fun x y => ∑ a ∈ s, us a x y) v = ∑ a ∈ s, vecInnerQ (us a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold vecInnerQ; simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [vecInnerQ_add_left, ih]

lemma vecInnerQ_sum_right {q d : ℕ} {ι : Type*} (s : Finset ι)
    (u : (Fin d → Fin q) → Fin q → ℝ) (vs : ι → (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ u (fun x y => ∑ b ∈ s, vs b x y) = ∑ b ∈ s, vecInnerQ u (vs b) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold vecInnerQ; simp
  | @insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      rw [vecInnerQ_add_right, ih]

private lemma vecNormSqQ_sum_orthog {q d : ℕ} {ι : Type*} (s : Finset ι)
    (u : ι → (Fin d → Fin q) → Fin q → ℝ)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → vecInnerQ (u a) (u b) = 0) :
    vecNormSqQ (fun x y => ∑ a ∈ s, u a x y) = ∑ a ∈ s, vecNormSqQ (u a) := by
  classical
  unfold vecNormSqQ
  rw [vecInnerQ_sum_left]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [vecInnerQ_sum_right, Finset.sum_eq_single a]
  · intro b hb hne; exact horth a ha b hb hne.symm
  · intro hk; exact (hk ha).elim

lemma vecNormSqQ_anova_decomp {q d : ℕ} (hq : 0 < q)
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    vecNormSqQ φ = ∑ S : Finset (Fin d), vecNormSqQ (anovaComp S φ) := by
  have heq : φ = fun x y => ∑ S : Finset (Fin d), anovaComp S φ x y := by
    ext x y; exact (anova_sum_all φ x y).symm
  conv_lhs => rw [heq]
  exact vecNormSqQ_sum_orthog Finset.univ (fun S => anovaComp S φ)
    (fun S₁ _ S₂ _ hne => anovaComp_orthog hq hne φ φ)

private lemma offDiagCoordList_mixed {q d : ℕ} (hq : 2 ≤ q) :
    ∀ (l : List (Fin d)) (S : Finset (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
      applyCoordList offDiagCoordOp l
        (applyCoordList (fun i => if i ∈ S then diffCoordOp i else avgCoordOp i) l φ) =
      fun x y => (-(1 / ((q : ℝ) - 1))) ^ (l.filter (fun i => decide (i ∈ S))).length *
        applyCoordList (fun i => if i ∈ S then diffCoordOp i else avgCoordOp i) l φ x y
  | [], _, _ => by simp [applyCoordList]
  | j :: l, S, φ => by
      let lam : ℝ := 1 / ((q : ℝ) - 1)
      let rest := applyCoordList (fun i => if i ∈ S then diffCoordOp i else avgCoordOp i) l φ
      have hcomm : ∀ k ψ0,
          offDiagCoordOp k ((if j ∈ S then diffCoordOp j else avgCoordOp j) ψ0) =
          (if j ∈ S then diffCoordOp j else avgCoordOp j) (offDiagCoordOp k ψ0) := fun k ψ0 => by
        split_ifs
        · exact offDiagCoordOp_diff hq k j ψ0
        · exact offDiagCoordOp_avg hq k j ψ0
      dsimp only [applyCoordList]
      rw [applyCoordList_comm_single offDiagCoordOp
        (if j ∈ S then diffCoordOp j else avgCoordOp j) hcomm l rest]
      rw [offDiagCoordList_mixed hq l S φ]
      have hsmul1 : (if j ∈ S then diffCoordOp j else avgCoordOp j)
          (fun x y => (-lam) ^ (l.filter (fun i => decide (i ∈ S))).length * rest x y) =
          fun x y => (-lam) ^ (l.filter (fun i => decide (i ∈ S))).length *
            (if j ∈ S then diffCoordOp j else avgCoordOp j) rest x y := by
        split_ifs
        · exact diffCoordOp_smul j _ rest
        · exact avgCoordOp_smul j _ rest
      rw [hsmul1, offDiagCoordOp_smul]
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, List.filter_cons, decide_true, List.length_cons, pow_succ]
        rw [offDiagCoordOp_diff_self hq j rest]
        ext x y; dsimp [lam]; ring
      · simp only [hj, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true]
        rw [offDiagCoordOp_avg_self hq j rest]

lemma offDiagCoordOp_anovaComp {q d : ℕ} (hq : 2 ≤ q) (S : Finset (Fin d))
    (φ : (Fin d → Fin q) → Fin q → ℝ) :
    applyCoordList offDiagCoordOp (List.finRange d) (anovaComp S φ) =
      fun x y => (-(1 / ((q : ℝ) - 1))) ^ S.card * anovaComp S φ x y := by
  have hlen : ((List.finRange d).filter (fun i => decide (i ∈ S))).length = S.card := by
    have hnodup : ((List.finRange d).filter (fun i => decide (i ∈ S))).Nodup :=
      (List.nodup_finRange d).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
  have h1 := offDiagCoordList_mixed hq (List.finRange d) S φ
  rw [hlen] at h1
  exact h1

private lemma offDiagList_kernel {q d : ℕ} (hq : 2 ≤ q) :
    ∀ (l : List (Fin d)) (hl : l.Nodup) (ψ : (Fin d → Fin q) → Fin q → ℝ)
      (x : Fin d → Fin q) (y : Fin q),
      applyCoordList offDiagCoordOp l ψ x y =
        ∑ x' : Fin d → Fin q,
          (if ∀ j : Fin d, j ∉ l → x' j = x j then
            ∏ j ∈ l.toFinset, (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1)) else 0) *
          ψ x' y
  | [], _, ψ, x, y => by
      dsimp [applyCoordList]
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hne
        have hnot : ¬ ∀ j : Fin d, j ∉ ([] : List (Fin d)) → x' j = x j :=
          fun h => hne (funext fun j => h j (fun hm => nomatch hm))
        simp only [eq_false hnot, ↓reduceIte, zero_mul]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  | i :: l, hl, ψ, x, y => by
      have hi_not : i ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have hi_fin : i ∉ l.toFinset := by simpa using hi_not
      dsimp only [applyCoordList]
      unfold offDiagCoordOp
      have hih : ∀ a : Fin q,
          applyCoordList offDiagCoordOp l ψ (Function.update x i a) y =
          ∑ x' : Fin d → Fin q,
            (if ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j then
              ∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
                else (1 : ℝ) / ((q : ℝ) - 1)) else 0) * ψ x' y :=
        fun a => offDiagList_kernel hq l hl' ψ (Function.update x i a) y
      rw [Finset.mul_sum]
      have hih_mul : ∀ a : Fin q,
          (1 / ((q : ℝ) - 1)) * applyCoordList offDiagCoordOp l ψ (Function.update x i a) y =
          ∑ x' : Fin d → Fin q, (1 / ((q : ℝ) - 1)) *
            ((if ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j then
              ∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
                else (1 : ℝ) / ((q : ℝ) - 1)) else 0) * ψ x' y) :=
        fun a => by rw [hih a, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun a _ => hih_mul a), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      have hprod_eq : ∀ a : Fin q,
          (∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
            else (1 : ℝ) / ((q : ℝ) - 1))) =
          ∏ j ∈ l.toFinset, (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1)) := fun a => by
        refine Finset.prod_congr rfl (fun j hj => ?_)
        have hne : j ≠ i := fun heq => hi_fin (heq ▸ hj)
        simp [hne]
      by_cases hcond : ∀ j : Fin d, j ∉ i :: l → x' j = x j
      · have htoF : (i :: l).toFinset = insert i l.toFinset := by simp
        by_cases hxi : x' i = x i
        · have h0 : ∑ a ∈ Finset.univ.erase (x i), (1 / ((q : ℝ) - 1)) *
              ((if ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j then
                ∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
                  else (1 : ℝ) / ((q : ℝ) - 1)) else 0) * ψ x' y) = 0 := by
            refine Finset.sum_eq_zero (fun a ha => ?_)
            have hne_a : a ≠ x i := (Finset.mem_erase.mp ha).1
            have hnot : ¬ ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j := by
              intro h
              have hxi' := h i hi_not
              simp only [hxi, Function.update_self] at hxi'
              exact hne_a hxi'.symm
            simp [hnot]
          rw [h0, htoF, Finset.prod_insert hi_fin]
          simp [hcond, hxi]
        · have hsingle : ∑ a ∈ Finset.univ.erase (x i), (1 / ((q : ℝ) - 1)) *
              ((if ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j then
                ∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
                  else (1 : ℝ) / ((q : ℝ) - 1)) else 0) * ψ x' y) =
              (1 / ((q : ℝ) - 1)) * ((∏ j ∈ l.toFinset,
                (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1))) * ψ x' y) := by
            rw [Finset.sum_eq_single (x' i)]
            · have hall : ∀ j : Fin d, j ∉ l → x' j = Function.update x i (x' i) j :=
                fun j hj => by
                  by_cases hji : j = i
                  · subst hji; simp
                  · simp [hji, hcond j (by simp [hji, hj])]
              simp [hall, hprod_eq]
            · intro a ha hne_a
              have hnot : ¬ ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j := by
                intro h
                have hxi' := h i hi_not
                simp only [Function.update_self] at hxi'
                exact hne_a hxi'.symm
              simp [hnot]
            · intro hk
              exfalso; apply hk
              exact Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩
          rw [hsingle, htoF, Finset.prod_insert hi_fin]
          simp only [hcond, ↓reduceIte, hxi]
          ring
      · have h0 : ∑ a ∈ Finset.univ.erase (x i), (1 / ((q : ℝ) - 1)) *
            ((if ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j then
              ∏ j ∈ l.toFinset, (if x' j = Function.update x i a j then 0
                else (1 : ℝ) / ((q : ℝ) - 1)) else 0) * ψ x' y) = 0 := by
          refine Finset.sum_eq_zero (fun a ha => ?_)
          have hnot : ¬ ∀ j : Fin d, j ∉ l → x' j = Function.update x i a j := by
            intro h
            apply hcond
            intro j hj
            have hjl : j ∉ l := fun h1 => hj (List.mem_cons_of_mem _ h1)
            have hji : j ≠ i := fun h1 => hj (h1 ▸ List.mem_cons_self)
            have := h j hjl
            simpa [hji] using this
          simp [hnot]
        rw [h0]
        simp [hcond]

lemma vecInnerQ_offDiag_eq {q d : ℕ} (hq : 2 ≤ q)
    (φ ψ : (Fin d → Fin q) → Fin q → ℝ) :
    vecInnerQ φ (applyCoordList offDiagCoordOp (List.finRange d) ψ) =
      ∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q,
        (q : ℝ) ^ (-(d : ℤ)) *
          (∏ j : Fin d, (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1))) *
          ∑ y : Fin q, φ x y * ψ x' y := by
  unfold vecInnerQ
  have hk : ∀ x y, applyCoordList offDiagCoordOp (List.finRange d) ψ x y =
      ∑ x' : Fin d → Fin q,
        (∏ j : Fin d, (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1))) * ψ x' y := by
    intro x y
    have h1 := offDiagList_kernel hq (List.finRange d) (List.nodup_finRange d) ψ x y
    have hall : ∀ x' : Fin d → Fin q, (∀ j : Fin d, j ∉ List.finRange d → x' j = x j) :=
      fun _ j hj => (hj (List.mem_finRange j)).elim
    have htoF : (List.finRange d).toFinset = Finset.univ := by
      rw [List.toFinset_finRange]
    simpa [hall, htoF] using h1
  simp_rw [hk, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  refine Finset.sum_congr rfl (fun y _ => by ring)

private lemma avgCoordList_sum_one_and_const {q d : ℕ} (hq : 0 < q) :
    ∀ (l : List (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
      (∀ x, ∑ y : Fin q, φ x y = 1) →
      (∀ x, ∑ y : Fin q, applyCoordList avgCoordOp l φ x y = 1) ∧
      (∀ i ∈ l, ∀ x a y,
        applyCoordList avgCoordOp l φ (Function.update x i a) y =
          applyCoordList avgCoordOp l φ x y)
  | [], φ, h1 => ⟨h1, fun _ hi => by simp at hi⟩
  | j :: l, φ, h1 => by
      obtain ⟨ih_sum, ih_const⟩ := avgCoordList_sum_one_and_const hq l φ h1
      have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
      have hsum : ∀ x, ∑ y : Fin q, applyCoordList avgCoordOp (j :: l) φ x y = 1 := by
        intro x
        dsimp only [applyCoordList, avgCoordOp]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hpt : ∀ a : Fin q,
            ∑ y : Fin q, applyCoordList avgCoordOp l φ (Function.update x j a) y = 1 :=
          fun a => ih_sum _
        rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        field [hqR]
      have hconst : ∀ i ∈ j :: l, ∀ x a y,
          applyCoordList avgCoordOp (j :: l) φ (Function.update x i a) y =
            applyCoordList avgCoordOp (j :: l) φ x y := by
        intro i hi x a y
        rcases List.mem_cons.mp hi with rfl | hil
        · dsimp only [applyCoordList, avgCoordOp]
          congr 1; refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Function.update_idem]
        · dsimp only [applyCoordList]
          unfold avgCoordOp
          congr 1; refine Finset.sum_congr rfl (fun b _ => ?_)
          by_cases hij : i = j
          · subst hij; rw [Function.update_idem]
          · rw [Function.update_comm hij]
            exact ih_const i hil (Function.update x j b) a y
      exact ⟨hsum, hconst⟩

private lemma eta_ge_mu_and_e0 {q d : ℕ} (hq : 32 ≤ q) {Ξ : Type*} [Fintype Ξ]
    (ξLaw : Ξ → ℝ) (hξ : IsProbDist ξLaw)
    (f : (Fin d → Fin q) → Ξ → Fin q) :
    let Y : (Fin d → Fin q) → Ξ → Fin q → ℝ := fun x s y => if f x s = y then 1 else 0
    let Ybar : (Fin d → Fin q) → Fin q → ℝ := fun x y => ∑ s : Ξ, ξLaw s * Y x s y
    let μ : (Fin d → Fin q) → Fin q → ℝ := anovaComp ∅ Ybar
    let g_coord : Fin d → (Fin d → Fin q) → Fin q → ℝ := fun i => anovaComp {i} Ybar
    let L : (Fin d → Fin q) → Fin q → ℝ := fun x y => μ x y + ∑ i : Fin d, g_coord i x y
    let e_seed : ℝ := 1 - vecNormSqQ Ybar
    let res : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card),
      vecNormSqQ (anovaComp S Ybar)
    let e_0 : ℝ := res + e_seed
    let lam : ℝ := 1 / ((q : ℝ) - 1)
    let Uq : (Fin d → Fin q) → Fin q → ℝ := fun _ _ => 1 / (q : ℝ)
    let η : ℝ := ∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s1 : Ξ, ∑ s2 : Ξ,
      (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i = x i then 0 else lam) *
        ξLaw s1 * ξLaw s2 * (if f x s1 = f x' s2 then (1 : ℝ) else 0)
    0 ≤ e_seed ∧ 0 ≤ res ∧ 0 ≤ e_0 ∧
    (∀ x y, 0 ≤ μ x y) ∧
    (∀ x, ∑ y : Fin q, μ x y = 1) ∧
    (∀ x₁ x₂ y, μ x₁ y = μ x₂ y) ∧
    (1 + lam) * vecNormSqQ (fun x y => μ x y - Uq x y) + (lam - lam ^ 3) * e_0 ≤ η ∧
    e_0 ≤ 2 * (q : ℝ) * η := by
  intro Y Ybar μ g_coord L e_seed res e_0 lam Uq η
  have hq0 : 0 < q := by omega
  have hq2 : 2 ≤ q := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlam_pos : 0 < lam := by
    dsimp [lam]; exact one_div_pos.mpr (by linarith)
  have hlam_lt1 : lam < 1 := by
    dsimp [lam]; rw [div_lt_one (by linarith)]
    have h2q : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
    linarith
  have he_seed_eq : e_seed = (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ s : Ξ,
      ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 := by
    have hY1 : ∀ x s, ∑ y : Fin q, Y x s y ^ 2 = 1 := fun x s => by
      dsimp [Y]
      rw [Finset.sum_eq_single (f x s)]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hsum_y : ∀ x : Fin d → Fin q, ∑ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
        1 - ∑ y : Fin q, Ybar x y ^ 2 := by
      intro x
      have hpt : ∀ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
          ξLaw s * 1 - 2 * ∑ y : Fin q, (ξLaw s * Y x s y) * Ybar x y +
            ξLaw s * ∑ y : Fin q, Ybar x y ^ 2 := by
        intro s
        have h1 : ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
            ∑ y : Fin q, Y x s y ^ 2 - 2 * ∑ y : Fin q, Y x s y * Ybar x y +
              ∑ y : Fin q, Ybar x y ^ 2 := by
          have hqpt : ∀ y, (Y x s y - Ybar x y) ^ 2 =
              Y x s y ^ 2 - 2 * (Y x s y * Ybar x y) + Ybar x y ^ 2 := fun y => by ring
          simp_rw [hqpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h2 : ξLaw s * ∑ y : Fin q, Y x s y * Ybar x y =
            ∑ y : Fin q, (ξLaw s * Y x s y) * Ybar x y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun y _ => by ring)
        rw [h1, hY1 x s, mul_add, mul_sub, mul_one, ← mul_assoc, mul_comm (ξLaw s) 2,
          mul_assoc, h2]
      rw [Finset.sum_congr rfl (fun s _ => hpt s), Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ s : Ξ, ξLaw s * (1 : ℝ) = 1 := by rw [← Finset.sum_mul, hξ.2, one_mul]
      have h2 : ∑ s : Ξ, 2 * ∑ y : Fin q, (ξLaw s * Y x s y) * Ybar x y =
          2 * ∑ y : Fin q, Ybar x y ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← Finset.sum_mul]
        change Ybar x y * Ybar x y = Ybar x y ^ 2
        ring
      have h3 : ∑ s : Ξ, ξLaw s * ∑ y : Fin q, Ybar x y ^ 2 = ∑ y : Fin q, Ybar x y ^ 2 := by
        rw [← Finset.sum_mul, hξ.2, one_mul]
      rw [h1, h2, h3]; ring
    simp_rw [hsum_y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
      push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
    unfold e_seed vecNormSqQ vecInnerQ
    simp_rw [← sq]
    rw [mul_sub, hq_pow]
  have he_seed_nn : 0 ≤ e_seed := by
    rw [he_seed_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun s _ =>
      mul_nonneg (hξ.1 s) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))))
  have hres_nn : 0 ≤ res := Finset.sum_nonneg (fun _ _ => vecNormSqQ_nonneg _)
  have he0_nn : 0 ≤ e_0 := add_nonneg hres_nn he_seed_nn
  have hμ_eq_avg : μ = applyCoordList avgCoordOp (List.finRange d) Ybar := by
    dsimp [μ, anovaComp]; simp only [Finset.notMem_empty, ↓reduceIte]
  have hμ_nn : ∀ x y, 0 ≤ μ x y := by
    rw [hμ_eq_avg]
    have havg_nn : ∀ (l : List (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
        (∀ x' y', 0 ≤ φ x' y') → ∀ x' y', 0 ≤ applyCoordList avgCoordOp l φ x' y' := by
      intro l
      induction l with
      | nil => intro φ h x' y'; exact h x' y'
      | cons j l ih =>
          intro φ h x' y'
          dsimp [applyCoordList, avgCoordOp]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun a _ => ih φ h _ y'))
    exact havg_nn (List.finRange d) Ybar (fun x y => Finset.sum_nonneg (fun s _ =>
      mul_nonneg (hξ.1 s) (by dsimp [Y]; split_ifs <;> norm_num)))
  have hYbar_sum : ∀ x, ∑ y : Fin q, Ybar x y = 1 := fun x => by
    dsimp [Ybar, Y]
    rw [Finset.sum_comm]
    have hpt : ∀ s : Ξ, ∑ y : Fin q, ξLaw s * (if f x s = y then (1 : ℝ) else 0) = ξLaw s := by
      intro s
      rw [Finset.sum_eq_single (f x s)]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl (fun s _ => hpt s), hξ.2]
  have hμ_props := avgCoordList_sum_one_and_const hq0 (List.finRange d) Ybar hYbar_sum
  have hμ_sum1 : ∀ x, ∑ y : Fin q, μ x y = 1 := fun x => by
    rw [hμ_eq_avg]; exact hμ_props.1 x
  have hμ_const : ∀ x₁ x₂ y, μ x₁ y = μ x₂ y := by
    have hstep : ∀ (k : ℕ) (hk : k ≤ d) (x₁ x₂ : Fin d → Fin q)
        (hagree : ∀ j : Fin d, k ≤ j.1 → x₁ j = x₂ j) (y : Fin q),
        μ x₁ y = μ x₂ y := by
      intro k
      induction k with
      | zero =>
          intro _ x₁ x₂ hagree y
          have hx : x₁ = x₂ := funext (fun j => hagree j (Nat.zero_le _))
          rw [hx]
      | succ k ih =>
          intro hk x₁ x₂ hagree y
          let j0 : Fin d := ⟨k, by omega⟩
          let x_mid := Function.update x₁ j0 (x₂ j0)
          have h1 : μ x₁ y = μ x_mid y := by
            rw [hμ_eq_avg]
            exact (hμ_props.2 j0 (List.mem_finRange j0) x₁ (x₂ j0) y).symm
          have h2 : μ x_mid y = μ x₂ y := by
            refine ih (by omega) x_mid x₂ (fun j hj => ?_) y
            by_cases hjj : j = j0
            · subst hjj; simp [x_mid]
            · have hgt : k + 1 ≤ j.1 := by
                have hne : j.1 ≠ k := fun h => hjj (Fin.ext h)
                omega
              simp [x_mid, hjj, hagree j hgt]
          exact h1.trans h2
    exact fun x₁ x₂ y => hstep d le_rfl x₁ x₂ (fun j hj => by exfalso; exact (not_lt.mpr hj) j.2) y
  have hη_eq : η = vecInnerQ Ybar (applyCoordList offDiagCoordOp (List.finRange d) Ybar) := by
    rw [vecInnerQ_offDiag_eq hq2 Ybar Ybar]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
    have hprod_y : (∑ y : Fin q, Ybar x y * Ybar x' y) =
        ∑ s1 : Ξ, ∑ s2 : Ξ, ξLaw s1 * ξLaw s2 * (if f x s1 = f x' s2 then (1 : ℝ) else 0) := by
      have hpt : ∀ s1 s2 : Ξ, ξLaw s1 * ξLaw s2 * (if f x s1 = f x' s2 then (1 : ℝ) else 0) =
          ∑ y : Fin q, (ξLaw s1 * Y x s1 y) * (ξLaw s2 * Y x' s2 y) := by
        intro s1 s2
        dsimp [Y]
        by_cases heq : f x s1 = f x' s2
        · simp only [heq, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (f x' s2)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        · simp only [heq, ↓reduceIte, mul_zero]
          symm
          refine Finset.sum_eq_zero (fun y _ => ?_)
          by_cases h1 : f x s1 = y
          · have h2 : f x' s2 ≠ y := fun hh => heq (h1.trans hh.symm)
            simp [h1, h2]
          · simp [h1]
      rw [Finset.sum_comm]
      have hswap : (∑ s2 : Ξ, ∑ s1 : Ξ, ξLaw s1 * ξLaw s2 *
          (if f x s1 = f x' s2 then (1 : ℝ) else 0)) =
          ∑ y : Fin q, (∑ s1 : Ξ, ξLaw s1 * Y x s1 y) * (∑ s2 : Ξ, ξLaw s2 * Y x' s2 y) := by
        calc
          (∑ s2 : Ξ, ∑ s1 : Ξ, ξLaw s1 * ξLaw s2 *
              (if f x s1 = f x' s2 then (1 : ℝ) else 0))
            = ∑ s2 : Ξ, ∑ s1 : Ξ, ∑ y : Fin q,
                (ξLaw s1 * Y x s1 y) * (ξLaw s2 * Y x' s2 y) :=
              Finset.sum_congr rfl (fun s2 _ => Finset.sum_congr rfl (fun s1 _ => hpt s1 s2))
          _ = ∑ s2 : Ξ, ∑ y : Fin q, ∑ s1 : Ξ,
                (ξLaw s1 * Y x s1 y) * (ξLaw s2 * Y x' s2 y) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ y : Fin q, ∑ s2 : Ξ, ∑ s1 : Ξ,
                (ξLaw s1 * Y x s1 y) * (ξLaw s2 * Y x' s2 y) := Finset.sum_comm
          _ = ∑ y : Fin q, ∑ s1 : Ξ, ∑ s2 : Ξ,
                (ξLaw s1 * Y x s1 y) * (ξLaw s2 * Y x' s2 y) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ y : Fin q, (∑ s1 : Ξ, ξLaw s1 * Y x s1 y) *
                (∑ s2 : Ξ, ξLaw s2 * Y x' s2 y) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hswap]
    rw [hprod_y, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s1 _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun s2 _ => by ring))
  have hT_sum : applyCoordList offDiagCoordOp (List.finRange d) Ybar =
      fun x y => ∑ S : Finset (Fin d), (-lam) ^ S.card * anovaComp S Ybar x y := by
    have hsumY : Ybar = fun x y => ∑ S : Finset (Fin d), anovaComp S Ybar x y := by
      ext x y; exact (anova_sum_all Ybar x y).symm
    nth_rw 1 [hsumY]
    rw [applyCoordList_sum offDiagCoordOp offDiagCoordOp_add
      offDiagCoordOp_zero Finset.univ (List.finRange d)]
    ext x y
    refine Finset.sum_congr rfl (fun S _ => ?_)
    exact congrFun (congrFun (offDiagCoordOp_anovaComp hq2 S Ybar) x) y
  have hη_anova : η = ∑ S : Finset (Fin d), (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) := by
    rw [hη_eq, hT_sum]
    have hsumY : Ybar = fun x y => ∑ S : Finset (Fin d), anovaComp S Ybar x y := by
      ext x y; exact (anova_sum_all Ybar x y).symm
    nth_rw 1 [hsumY]
    rw [vecInnerQ_sum_left Finset.univ (fun S => anovaComp S Ybar)]
    refine Finset.sum_congr rfl (fun S₁ _ => ?_)
    rw [vecInnerQ_sum_right Finset.univ (anovaComp S₁ Ybar)
      (fun S₂ x y => (-lam) ^ S₂.card * anovaComp S₂ Ybar x y)]
    rw [Finset.sum_eq_single S₁]
    · rw [vecInnerQ_smul_right]; rfl
    · intro S₂ _ hne
      rw [vecInnerQ_smul_right, anovaComp_orthog hq0 hne.symm Ybar Ybar, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  -- Split `Finset.univ : Finset (Finset (Fin d))` into `|S| = 0`, `|S| = 1`, `|S| ≥ 2`
  have hsplit_norm : vecNormSqQ Ybar = vecNormSqQ μ +
      (∑ i : Fin d, vecNormSqQ (g_coord i)) + res := by
    rw [vecNormSqQ_anova_decomp hq0 Ybar]
    let S0 : Finset (Finset (Fin d)) := {∅}
    let S1 : Finset (Finset (Fin d)) := Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
    let S2 : Finset (Finset (Fin d)) := Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card)
    have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = S0 ∪ (S1 ∪ S2) := by
      ext S
      simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : S.card = 0
      · left; exact Finset.card_eq_zero.mp h0
      · by_cases h1 : S.card = 1
        · right; left
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          exact ⟨i, hi.symm⟩
        · right; right; omega
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]
      intro S hS0 hS12
      rw [Finset.mem_singleton.mp hS0] at hS12
      simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hS12
      rcases hS12 with ⟨i, hi⟩ | hcard
      · exact Finset.singleton_ne_empty i hi
      · simp at hcard
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS1 with ⟨i, _, rfl⟩
      have hc := (Finset.mem_filter.mp hS2).2
      simp at hc
    rw [hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
    have hs0 : ∑ S ∈ S0, vecNormSqQ (anovaComp S Ybar) = vecNormSqQ μ := by simp [S0, μ]
    have hs1 : ∑ S ∈ S1, vecNormSqQ (anovaComp S Ybar) = ∑ i : Fin d, vecNormSqQ (g_coord i) := by
      dsimp [S1]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h)]
    rw [hs0, hs1, add_assoc]
  have hsplit_eta : η = vecNormSqQ μ - lam * (∑ i : Fin d, vecNormSqQ (g_coord i)) +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card),
        (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) := by
    rw [hη_anova]
    let S0 : Finset (Finset (Fin d)) := {∅}
    let S1 : Finset (Finset (Fin d)) := Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
    let S2 : Finset (Finset (Fin d)) := Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card)
    have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = S0 ∪ (S1 ∪ S2) := by
      ext S
      simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : S.card = 0
      · left; exact Finset.card_eq_zero.mp h0
      · by_cases h1 : S.card = 1
        · right; left
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          exact ⟨i, hi.symm⟩
        · right; right; omega
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]
      intro S hS0 hS12
      rw [Finset.mem_singleton.mp hS0] at hS12
      simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hS12
      rcases hS12 with ⟨i, hi⟩ | hcard
      · exact Finset.singleton_ne_empty i hi
      · simp at hcard
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS1 with ⟨i, _, rfl⟩
      have hc := (Finset.mem_filter.mp hS2).2
      simp at hc
    rw [hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
    have hs0 : ∑ S ∈ S0, (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) = vecNormSqQ μ := by
      simp [S0, μ]
    have hs1 : ∑ S ∈ S1, (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) =
        -lam * ∑ i : Fin d, vecNormSqQ (g_coord i) := by
      dsimp [S1]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by rw [Finset.card_singleton, pow_one])
    rw [hs0, hs1]; ring
  have hμ_norm : vecNormSqQ μ = 1 / (q : ℝ) + vecNormSqQ (fun x y => μ x y - Uq x y) := by
    have horth : vecInnerQ Uq (fun x y => μ x y - Uq x y) = 0 := by
      unfold vecInnerQ
      have hpt : ∀ x : Fin d → Fin q, ∑ y : Fin q, Uq x y * (μ x y - Uq x y) = 0 := fun x => by
        dsimp [Uq]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ_sum1 x, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        field [hq_posR.ne']
      simp_rw [hpt, Finset.sum_const_zero, mul_zero]
    have hUq_norm : vecNormSqQ Uq = 1 / (q : ℝ) := by
      unfold vecNormSqQ vecInnerQ Uq
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
        push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
      calc
        (q : ℝ) ^ (-(d : ℤ)) * (((q ^ d : ℕ) : ℝ) * ((q : ℝ) * (1 / (q : ℝ) * (1 / (q : ℝ))))) =
            ((q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ)) *
              ((q : ℝ) * (1 / (q : ℝ) * (1 / (q : ℝ)))) := by ring
        _ = 1 * (1 / (q : ℝ)) := by rw [hq_pow]; field [hq_posR.ne']
        _ = 1 / (q : ℝ) := one_mul _
    have hsplit_mu : μ = fun x y => Uq x y + (μ x y - Uq x y) := by ext x y; ring
    unfold vecNormSqQ at hUq_norm ⊢
    conv_lhs => rw [hsplit_mu]
    rw [vecInnerQ_add_left, vecInnerQ_add_right, vecInnerQ_add_right, horth,
      vecInnerQ_symm (fun x y => μ x y - Uq x y) Uq, horth, hUq_norm]
    ring
  have hres_pow : -lam ^ 3 * res ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card),
      (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun S hS => ?_)
    have hc2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
    refine mul_le_mul_of_nonneg_right ?_ (vecNormSqQ_nonneg _)
    by_cases heven : Even S.card
    · have h0 : 0 ≤ (-lam) ^ S.card := heven.pow_nonneg _
      have hneg : -lam ^ 3 ≤ 0 := neg_nonpos.mpr (by positivity)
      linarith
    · have hodd : Odd S.card := Nat.not_even_iff_odd.mp heven
      have hc3 : 3 ≤ S.card := by
        have : S.card ≠ 2 := fun h => heven (h ▸ ⟨1, rfl⟩)
        omega
      rw [hodd.neg_pow]
      have hpow : lam ^ S.card ≤ lam ^ 3 := pow_le_pow_of_le_one hlam_pos.le hlam_lt1.le hc3
      linarith
  have hmain_eta :
      (1 + lam) * vecNormSqQ (fun x y => μ x y - Uq x y) + (lam - lam ^ 3) * e_0 ≤ η := by
    have hW_eq : ∑ i : Fin d, vecNormSqQ (g_coord i) =
        1 - 1 / (q : ℝ) - vecNormSqQ (fun x y => μ x y - Uq x y) - e_0 := by
      unfold e_0 e_seed at *
      linarith [hsplit_norm, hμ_norm]
    have hid : 1 / (q : ℝ) - lam * (1 - 1 / (q : ℝ)) = 0 := by
      dsimp [lam]
      have hqm1 : (q : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
        linarith
      field [hq_posR.ne', hqm1]
    have hlam3_seed : 0 ≤ lam ^ 3 * e_seed := mul_nonneg (pow_nonneg hlam_pos.le 3) he_seed_nn
    have he0_def : e_0 = res + e_seed := rfl
    rw [hsplit_eta]
    linarith [hμ_norm, hW_eq, hres_pow, hid, hlam3_seed, he0_def]
  have he0_eta : e_0 ≤ 2 * (q : ℝ) * η := by
    have hq_ge : (32 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlam_diff : 1 / (2 * (q : ℝ)) ≤ lam - lam ^ 3 := by
      dsimp [lam]
      have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      rw [div_le_iff₀ (by positivity)]
      have hmul : (1 / ((q : ℝ) - 1) - (1 / ((q : ℝ) - 1)) ^ 3) * (2 * (q : ℝ)) =
          (2 * (q : ℝ) * ((q : ℝ) ^ 2 - 2 * (q : ℝ))) / ((q : ℝ) - 1) ^ 3 := by
        field [hqm1.ne']
      have hpoly : ((q : ℝ) - 1) ^ 3 ≤ 2 * (q : ℝ) * ((q : ℝ) ^ 2 - 2 * (q : ℝ)) := by
        have h1 : (0 : ℝ) ≤ ((q : ℝ) - 2) * (q : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have h2 : (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 3) + 1 :=
          add_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_one
        have hid_p : 2 * (q : ℝ) * ((q : ℝ) ^ 2 - 2 * (q : ℝ)) - ((q : ℝ) - 1) ^ 3 =
            ((q : ℝ) - 2) * (q : ℝ) ^ 2 + ((q : ℝ) * ((q : ℝ) - 3) + 1) := by ring
        linarith
      have hdiv : 1 ≤ (2 * (q : ℝ) * ((q : ℝ) ^ 2 - 2 * (q : ℝ))) / ((q : ℝ) - 1) ^ 3 :=
        (one_le_div (pow_pos hqm1 3)).mpr hpoly
      linarith [hmul, hdiv]
    have hmu_nn : 0 ≤ (1 + lam) * vecNormSqQ (fun x y => μ x y - Uq x y) :=
      mul_nonneg (by linarith) (vecNormSqQ_nonneg _)
    have hstep1 : e_0 / (2 * (q : ℝ)) ≤ η := by
      have hm := mul_le_mul_of_nonneg_right hlam_diff he0_nn
      have heq_div : e_0 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) * e_0 := by ring
      linarith
    rw [div_le_iff₀ (by positivity)] at hstep1
    linarith
  exact ⟨he_seed_nn, hres_nn, he0_nn, hμ_nn, hμ_sum1, hμ_const, hmain_eta, he0_eta⟩

lemma anovaComp_const_outside {q d : ℕ} (hq : 0 < q) :
    ∀ (l : List (Fin d)) (S : Finset (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ)
      (i : Fin d) (hi_l : i ∈ l) (hi_S : i ∉ S) (x : Fin d → Fin q) (a : Fin q) (y : Fin q),
      applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ
        (Function.update x i a) y =
      applyCoordList (fun j => if j ∈ S then diffCoordOp j else avgCoordOp j) l φ x y
  | [], _, _, i, hi, _, _, _, _ => by simp at hi
  | j :: l, S, φ, i, hi_l, hi_S, x, a, y => by
      rcases List.mem_cons.mp hi_l with rfl | hil
      · dsimp only [applyCoordList]
        simp only [hi_S, ↓reduceIte]
        unfold avgCoordOp
        congr 1; refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Function.update_idem]
      · dsimp only [applyCoordList]
        have hih : ∀ x' y',
            applyCoordList (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k) l φ
              (Function.update x' i a) y' =
            applyCoordList (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k) l φ x' y' :=
          fun x' y' => anovaComp_const_outside hq l S φ i hil hi_S x' a y'
        have havg_upd : ∀ x' y',
            avgCoordOp j (applyCoordList (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k)
              l φ) (Function.update x' i a) y' =
            avgCoordOp j (applyCoordList (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k)
              l φ) x' y' := by
          intro x' y'
          unfold avgCoordOp
          congr 1; refine Finset.sum_congr rfl (fun b _ => ?_)
          by_cases hij : i = j
          · subst hij; rw [Function.update_idem]
          · rw [Function.update_comm hij]; exact hih _ y'
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceIte]
          change applyCoordList (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k) l φ
            (Function.update x i a) y - avgCoordOp j (applyCoordList
              (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k) l φ)
              (Function.update x i a) y =
            applyCoordList (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k) l φ x y -
              avgCoordOp j (applyCoordList
                (fun k => if k ∈ S then diffCoordOp k else avgCoordOp k) l φ) x y
          rw [hih x y, havg_upd x y]
        · simp only [hj, ↓reduceIte]
          exact havg_upd x y

private lemma g_coord_depends_only_on_i {q d : ℕ} (hq : 0 < q) (i : Fin d)
    (φ : (Fin d → Fin q) → Fin q → ℝ) {x₁ x₂ : Fin d → Fin q} (hagree : x₁ i = x₂ i)
    (y : Fin q) :
    anovaComp {i} φ x₁ y = anovaComp {i} φ x₂ y := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ d) (z₁ z₂ : Fin d → Fin q)
      (hz : z₁ i = z₂ i) (hrest : ∀ j : Fin d, k ≤ j.1 → z₁ j = z₂ j),
      anovaComp {i} φ z₁ y = anovaComp {i} φ z₂ y := by
    intro k
    induction k with
    | zero =>
        intro _ z₁ z₂ _ hrest
        have hz : z₁ = z₂ := funext (fun j => hrest j (Nat.zero_le _))
        rw [hz]
    | succ k ih =>
        intro hk z₁ z₂ hz hrest
        let j0 : Fin d := ⟨k, by omega⟩
        by_cases hj : j0 = i
        · refine ih (by omega) z₁ z₂ hz (fun j hjk => ?_)
          by_cases hjj : j = j0
          · rw [hjj, hj, hz]
          · have hgt : k + 1 ≤ j.1 := by have hne : j.1 ≠ k := fun h => hjj (Fin.ext h); omega
            exact hrest j hgt
        · let z_mid := Function.update z₁ j0 (z₂ j0)
          have h1 : anovaComp {i} φ z₁ y = anovaComp {i} φ z_mid y := by
            unfold anovaComp
            have hnot : j0 ∉ ({i} : Finset (Fin d)) := by simp [hj]
            exact (anovaComp_const_outside hq (List.finRange d) {i} φ j0
              (List.mem_finRange j0) hnot z₁ (z₂ j0) y).symm
          have h2 : anovaComp {i} φ z_mid y = anovaComp {i} φ z₂ y := by
            refine ih (by omega) z_mid z₂ ?_ (fun j hjk => ?_)
            · simp [z_mid, Ne.symm hj, hz]
            · by_cases hjj : j = j0
              · subst hjj; simp [z_mid]
              · have hgt : k + 1 ≤ j.1 := by have hne : j.1 ≠ k := fun h => hjj (Fin.ext h); omega
                simp [z_mid, hjj, hrest j hgt]
          exact h1.trans h2
  exact hstep d le_rfl x₁ x₂ hagree (fun j hj => by exfalso; exact (not_lt.mpr hj) j.2)

private lemma coord_proj_eq_anova_sum {q d : ℕ} (hq : 0 < q) :
    ∀ (l : List (Fin d)) (_ : l.Nodup) (S : Finset (Fin d))
      (φ : (Fin d → Fin q) → Fin q → ℝ) (x : Fin d → Fin q) (y : Fin q),
      ∑ T ∈ (l.toFinset ∩ S).powerset,
        applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ x y =
      applyCoordList (fun j => if j ∈ S then id else avgCoordOp j) l φ x y
  | [], _, _, _, _, _ => by simp [applyCoordList]
  | i :: l, hl, S, φ, x, y => by
      have hi_not : i ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have hi_fin : i ∉ l.toFinset := by simpa using hi_not
      by_cases hiS : i ∈ S
      · have htoF : (i :: l).toFinset ∩ S = insert i (l.toFinset ∩ S) := by
          ext k; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hkl, hkS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hkl, hkS⟩
          · rintro (rfl | ⟨hkl, hkS⟩)
            · exact ⟨Or.inl rfl, hiS⟩
            · exact ⟨Or.inr hkl, hkS⟩
        have hi_inter : i ∉ l.toFinset ∩ S := fun h => hi_fin (Finset.mem_inter.mp h).1
        rw [htoF, Finset.powerset_insert]
        have hdisj : Disjoint (l.toFinset ∩ S).powerset
            (Finset.image (insert i) (l.toFinset ∩ S).powerset) := by
          rw [Finset.disjoint_left]
          intro T hT1 hT2
          rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
          exact hi_inter (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self i U))
        rw [Finset.sum_union hdisj]
        have h1 : ∑ T ∈ (l.toFinset ∩ S).powerset,
            applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
              (i :: l) φ x y =
            avgCoordOp i (fun x' y' => ∑ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
                l φ x' y') x y := by
          have hpt : ∀ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
                (i :: l) φ x y =
              avgCoordOp i (applyCoordList
                (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ) x y := by
            intro T hT
            have hnotT : i ∉ T := fun h => hi_inter (Finset.mem_powerset.mp hT h)
            simp [applyCoordList, hnotT]
          rw [Finset.sum_congr rfl hpt]
          exact (congrFun (congrFun (applyCoordList_sum (fun _ => avgCoordOp i)
            (fun _ => avgCoordOp_add i) (fun _ => avgCoordOp_zero i) (l.toFinset ∩ S).powerset [i]
            (fun T => applyCoordList
              (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ)) x) y).symm
        have h2 : ∑ T ∈ Finset.image (insert i) (l.toFinset ∩ S).powerset,
            applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
              (i :: l) φ x y =
            diffCoordOp i (fun x' y' => ∑ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
                l φ x' y') x y := by
          rw [Finset.sum_image (fun T1 hT1 T2 hT2 heq => by
            have h1n : i ∉ T1 := fun h => hi_inter (Finset.mem_powerset.mp hT1 h)
            have h2n : i ∉ T2 := fun h => hi_inter (Finset.mem_powerset.mp hT2 h)
            ext a
            have ha := Finset.ext_iff.mp heq a
            by_cases hai : a = i
            · subst hai; tauto
            · simpa [hai] using ha)]
          have hpt : ∀ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ insert i T then diffCoordOp j else avgCoordOp j)
                (i :: l) φ x y =
              diffCoordOp i (applyCoordList
                (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ) x y := by
            intro T _
            have hsame : applyCoordList
                (fun j => if j ∈ insert i T then diffCoordOp j else avgCoordOp j) l φ =
                applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ := by
              have hin : ∀ (l0 : List (Fin d)), (∀ j ∈ l0, j ≠ i) →
                  applyCoordList
                    (fun j => if j ∈ insert i T then diffCoordOp j else avgCoordOp j) l0 φ =
                  applyCoordList
                    (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l0 φ := by
                intro l0 hl0
                induction l0 with
                | nil => rfl
                | cons k l0' ih0 =>
                    dsimp only [applyCoordList]
                    have hne : k ≠ i := hl0 k List.mem_cons_self
                    rw [ih0 (fun j hj => hl0 j (List.mem_cons_of_mem _ hj))]
                    simp [hne]
              exact hin l (fun j hj heq => hi_not (heq ▸ hj))
            dsimp only [applyCoordList]
            simp only [Finset.mem_insert_self, ↓reduceIte]
            rw [hsame]
          rw [Finset.sum_congr rfl hpt]
          exact (congrFun (congrFun (applyCoordList_sum (fun _ => diffCoordOp i)
            (fun _ => diffCoordOp_add i) (fun _ => diffCoordOp_zero i)
            (l.toFinset ∩ S).powerset [i]
            (fun T => applyCoordList
              (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ)) x) y).symm
        have hih : (fun x' y' => ∑ T ∈ (l.toFinset ∩ S).powerset,
            applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
              l φ x' y') =
            applyCoordList (fun j => if j ∈ S then id else avgCoordOp j) l φ := by
          ext x' y'; exact coord_proj_eq_anova_sum hq l hl' S φ x' y'
        rw [h1, h2, hih]
        dsimp only [applyCoordList]
        simp only [hiS, ↓reduceIte, id_eq]
        unfold diffCoordOp
        ring
      · have htoF : (i :: l).toFinset ∩ S = l.toFinset ∩ S := by
          ext k
          simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hkl, hkS⟩
            · exact (hiS hkS).elim
            · exact ⟨hkl, hkS⟩
          · rintro ⟨hkl, hkS⟩
            exact ⟨Or.inr hkl, hkS⟩
        rw [htoF]
        have h1 : ∑ T ∈ (l.toFinset ∩ S).powerset,
            applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
              (i :: l) φ x y =
            avgCoordOp i (fun x' y' => ∑ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
                l φ x' y') x y := by
          have hpt' : ∀ T ∈ (l.toFinset ∩ S).powerset,
              applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
                (i :: l) φ x y =
              avgCoordOp i (applyCoordList
                (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ) x y := by
            intro T hT
            have hnotT : i ∉ T := fun h =>
              hiS (Finset.mem_inter.mp (Finset.mem_powerset.mp hT h)).2
            simp [applyCoordList, hnotT]
          rw [Finset.sum_congr rfl hpt']
          exact (congrFun (congrFun (applyCoordList_sum (fun _ => avgCoordOp i)
            (fun _ => avgCoordOp_add i) (fun _ => avgCoordOp_zero i) (l.toFinset ∩ S).powerset [i]
            (fun T => applyCoordList
              (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j) l φ)) x) y).symm
        have hih : (fun x' y' => ∑ T ∈ (l.toFinset ∩ S).powerset,
            applyCoordList (fun j => if j ∈ T then diffCoordOp j else avgCoordOp j)
              l φ x' y') =
            applyCoordList (fun j => if j ∈ S then id else avgCoordOp j) l φ := by
          ext x' y'; exact coord_proj_eq_anova_sum hq l hl' S φ x' y'
        rw [h1, hih]
        dsimp only [applyCoordList]
        simp only [hiS, ↓reduceIte]

private lemma sum_merge_eq_avgComplList {q d : ℕ} (hq : 0 < q) :
    ∀ (l : List (Fin d)) (_ : l.Nodup) (S : Finset (Fin d))
      (φ : (Fin d → Fin q) → Fin q → ℝ) (x x' : Fin d → Fin q) (y : Fin q),
      (∑ z : Fin d → Fin q,
        φ (fun j => if j ∈ l ∧ j ∈ S then z j else x j) y) =
      (q : ℝ) ^ d *
        applyCoordList (fun j => if j ∈ S then avgCoordOp j else id) l φ x y
  | [], _, S, φ, x, _, y => by
      have hconst : ∀ z : Fin d → Fin q,
          φ (fun j => if j ∈ ([] : List (Fin d)) ∧ j ∈ S then z j else x j) y = φ x y := by
        intro z; congr 1; ext j
        have hnot : ¬ (j ∈ ([] : List (Fin d)) ∧ j ∈ S) := fun ⟨h, _⟩ => nomatch h
        simp only [eq_false hnot, ↓reduceIte]
      rw [Finset.sum_congr rfl (fun z _ => hconst z), Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      simp [applyCoordList]
  | i :: l, hl, S, φ, x, x', y => by
      have hi_not : i ∉ l := (List.nodup_cons.mp hl).1
      have hl' : l.Nodup := (List.nodup_cons.mp hl).2
      have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      by_cases hiS : i ∈ S
      · have hupd := sum_update_equiv (q := q) (d := d) i
          (fun z => φ (fun j => if j ∈ i :: l ∧ j ∈ S then z j else x j) y)
        have hpt_upd : ∀ z : Fin d → Fin q, ∀ a : Fin q,
            φ (fun j => if j ∈ i :: l ∧ j ∈ S then (Function.update z i a) j else x j) y =
            φ (fun j => if j ∈ l ∧ j ∈ S then z j else (Function.update x i a) j) y := by
          intro z a
          congr 1; ext j
          by_cases hj : j = i
          · subst hj; simp [hiS, hi_not]
          · simp [hj]
        have hsum_a : (∑ z : Fin d → Fin q, ∑ a : Fin q,
            φ (fun j => if j ∈ i :: l ∧ j ∈ S then (Function.update z i a) j else x j) y) =
            (q : ℝ) * ((q : ℝ) ^ d *
              applyCoordList (fun j => if j ∈ S then avgCoordOp j else id) (i :: l) φ x y) := by
          rw [Finset.sum_comm]
          have hinner : ∀ a : Fin q, (∑ z : Fin d → Fin q,
              φ (fun j => if j ∈ i :: l ∧ j ∈ S then (Function.update z i a) j else x j) y) =
              (q : ℝ) ^ d *
                applyCoordList (fun j => if j ∈ S then avgCoordOp j else id) l φ
                  (Function.update x i a) y := fun a => by
            rw [Finset.sum_congr rfl (fun z _ => hpt_upd z a)]
            exact sum_merge_eq_avgComplList hq l hl' S φ (Function.update x i a) x' y
          rw [Finset.sum_congr rfl (fun a _ => hinner a), ← Finset.mul_sum]
          dsimp only [applyCoordList]
          simp only [hiS, ↓reduceIte]
          unfold avgCoordOp
          field [hqR_pos.ne']
        have hmul_eq : (q : ℝ) * ∑ z : Fin d → Fin q,
            φ (fun j => if j ∈ i :: l ∧ j ∈ S then z j else x j) y =
            (q : ℝ) * ((q : ℝ) ^ d *
              applyCoordList (fun j => if j ∈ S then avgCoordOp j else id) (i :: l) φ x y) := by
          rw [← hsum_a]
          exact hupd.symm
        exact mul_left_cancel₀ hqR_pos.ne' hmul_eq
      · have hsame : ∀ z : Fin d → Fin q,
            φ (fun j => if j ∈ i :: l ∧ j ∈ S then z j else x j) y =
            φ (fun j => if j ∈ l ∧ j ∈ S then z j else x j) y := fun z => by
          congr 1; ext j
          by_cases hj : j = i
          · subst hj; simp only [hiS, and_false, ↓reduceIte]
          · simp [hj]
        rw [Finset.sum_congr rfl (fun z _ => hsame z),
          sum_merge_eq_avgComplList hq l hl' S φ x x' y]
        dsimp only [applyCoordList]
        simp [hiS]

def splitCoordEquiv (q : ℕ) {d : ℕ} (S : Finset (Fin d)) :
    (Fin d → Fin q) ≃ ((i : { i : Fin d // i ∈ S }) → Fin q) ×
      ((j : { j : Fin d // j ∉ S }) → Fin q) where
  toFun x := (fun i => x i.1, fun j => x j.1)
  invFun ab i := if h : i ∈ S then ab.1 ⟨i, h⟩ else ab.2 ⟨i, h⟩
  left_inv x := by ext i; by_cases h : i ∈ S <;> simp [h]
  right_inv ab := by
    ext i
    · simp [i.2]
    · simp [i.2]

private lemma rect_arith_bound {WS WT e0 : ℝ} (htot : WS + WT ≤ 1) (he0 : 0 ≤ e0)
    (hprod : (WS - 64 * e0) * (WT - 64 * e0) ≤ 144 * e0) :
    WS * WT ≤ 272 * e0 := by
  have hmul : 64 * e0 * (WS + WT) ≤ 64 * e0 * 1 :=
    mul_le_mul_of_nonneg_left htot (by linarith)
  have hsq : 0 ≤ (64 * e0) ^ 2 := sq_nonneg _
  have hid : WS * WT =
      (WS - 64 * e0) * (WT - 64 * e0) + 64 * e0 * (WS + WT) - (64 * e0) ^ 2 := by ring
  linarith

private lemma rect_corner_err {q d : ℕ} (hq0 : 0 < q) {Ξ : Type*} [Fintype Ξ]
    (ξLaw : Ξ → ℝ) (hξ : IsProbDist ξLaw)
    (Y : (Fin d → Fin q) → Ξ → Fin q → ℝ)
    (L : (Fin d → Fin q) → Fin q → ℝ) (e_0 : ℝ)
    (wFull : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ) → ℝ)
    (hw : ∀ p, wFull p = (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ξLaw p.2.1 * ξLaw p.2.2.1 *
      ξLaw p.2.2.2.1 * ξLaw p.2.2.2.2)
    (hYL_err : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ s : Ξ,
      ξLaw s * ∑ y : Fin q, (Y x s y - L x y) ^ 2 = e_0)
    (zfn : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q))
    (sfn : (Ξ × Ξ × Ξ × Ξ) → Ξ)
    (hz_bij : ∃ (eZ : ((Fin d → Fin q) × (Fin d → Fin q)) ≃
      ((Fin d → Fin q) × (Fin d → Fin q))), ∀ xx, zfn xx = (eZ xx).1)
    (hs_bij : ∃ (eS : (Ξ × Ξ × Ξ × Ξ) ≃ (Ξ × Ξ × Ξ × Ξ)),
      (∀ ss, sfn ss = (eS ss).1) ∧
      (∀ ss, ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2 =
        ξLaw (eS ss).1 * ξLaw (eS ss).2.1 * ξLaw (eS ss).2.2.1 * ξLaw (eS ss).2.2.2)) :
    ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * ∑ y : Fin q, (Y (zfn p.1) (sfn p.2) y - L (zfn p.1) y) ^ 2 = e_0 := by
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  rcases hz_bij with ⟨eZ, hz_bij⟩
  rcases hs_bij with ⟨eS, hs_bij, hs_law⟩
  have hreord : (∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * ∑ y : Fin q, (Y (zfn p.1) (sfn p.2) y - L (zfn p.1) y) ^ 2) =
      ∑ xx : (Fin d → Fin q) × (Fin d → Fin q),
        ∑ ss : Ξ × Ξ × Ξ × Ξ,
          ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
            (ξLaw (eS ss).1 * ξLaw (eS ss).2.1 * ξLaw (eS ss).2.2.1 * ξLaw (eS ss).2.2.2)) *
          ∑ y : Fin q, (Y (eZ xx).1 (eS ss).1 y - L (eZ xx).1 y) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun xx _ => Finset.sum_congr rfl (fun ss _ => ?_))
    rw [hw (xx, ss), hz_bij xx, hs_bij ss, ← hs_law ss]
    ring
  rw [hreord, Fintype.sum_equiv eZ _ (fun xx => ∑ ss : Ξ × Ξ × Ξ × Ξ,
      ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2)) *
      ∑ y : Fin q, (Y xx.1 ss.1 y - L xx.1 y) ^ 2) (fun _ => by
        refine Fintype.sum_equiv eS _ _ (fun _ => rfl))]
  rw [Fintype.sum_prod_type]
  have hx2 : ∀ x1 : Fin d → Fin q, (∑ _x2 : Fin d → Fin q, ∑ ss : Ξ × Ξ × Ξ × Ξ,
      ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2)) *
      ∑ y : Fin q, (Y x1 ss.1 y - L x1 y) ^ 2) =
      ((q ^ d : ℕ) : ℝ) * ∑ ss : Ξ × Ξ × Ξ × Ξ,
        ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
          (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2)) *
        ∑ y : Fin q, (Y x1 ss.1 y - L x1 y) ^ 2 := by
    intro x1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hx2, ← Finset.mul_sum]
  have hss_sum : ∀ x1 : Fin d → Fin q, (∑ ss : Ξ × Ξ × Ξ × Ξ,
      ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2)) *
      ∑ y : Fin q, (Y x1 ss.1 y - L x1 y) ^ 2) =
      (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        ∑ s1 : Ξ, ξLaw s1 * ∑ y : Fin q, (Y x1 s1 y - L x1 y) ^ 2 := by
    intro x1
    simp_rw [Fintype.sum_prod_type]
    have hpt : ∀ s1 s2 s3 s4 : Ξ, ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4)) * ∑ y : Fin q, (Y x1 s1 y - L x1 y) ^ 2 =
        ((q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (ξLaw s1 * ∑ y : Fin q, (Y x1 s1 y - L x1 y) ^ 2)) *
          (ξLaw s2 * (ξLaw s3 * ξLaw s4)) := fun _ _ _ _ => by ring
    simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one]
  simp_rw [hss_sum]
  have hq_pow : ((q ^ d : ℕ) : ℝ) * (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) = (q : ℝ) ^ (-(d : ℤ)) := by
    push_cast; rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
    field [(pow_pos hq_posR d).ne']
  rw [← Finset.mul_sum, ← mul_assoc, hq_pow]
  exact hYL_err

private lemma rect_edge_err_bound {q d : ℕ} {Ξ : Type*} [Fintype Ξ]
    (Y : (Fin d → Fin q) → Ξ → Fin q → ℝ)
    (L : (Fin d → Fin q) → Fin q → ℝ) (e_0 : ℝ)
    (wFull : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ) → ℝ)
    (hw_nn : ∀ p, 0 ≤ wFull p)
    (z1 z2 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q))
    (s1 s2 : (Ξ × Ξ × Ξ × Ξ) → Ξ)
    (hc1 : ∑ p, wFull p * ∑ y : Fin q, (Y (z1 p.1) (s1 p.2) y - L (z1 p.1) y) ^ 2 = e_0)
    (hc2 : ∑ p, wFull p * ∑ y : Fin q, (Y (z2 p.1) (s2 p.2) y - L (z2 p.1) y) ^ 2 = e_0) :
    ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if 1 / 16 ≤ ∑ y : Fin q, ((L (z1 p.1) y - L (z2 p.1) y) -
        (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y)) ^ 2 then (1 : ℝ) else 0) ≤
      64 * e_0 := by
  have hpt : ∀ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      (if 1 / 16 ≤ ∑ y : Fin q, ((L (z1 p.1) y - L (z2 p.1) y) -
        (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y)) ^ 2 then (1 : ℝ) else 0) ≤
      32 * ((∑ y, (Y (z1 p.1) (s1 p.2) y - L (z1 p.1) y) ^ 2) +
        ∑ y, (Y (z2 p.1) (s2 p.2) y - L (z2 p.1) y) ^ 2) := by
    intro p
    by_cases hbig : 1 / 16 ≤ ∑ y : Fin q, ((L (z1 p.1) y - L (z2 p.1) y) -
        (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y)) ^ 2
    · simp only [hbig, ↓reduceIte]
      have hsq : ∑ y : Fin q, ((L (z1 p.1) y - L (z2 p.1) y) -
          (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y)) ^ 2 ≤
          2 * ((∑ y, (Y (z1 p.1) (s1 p.2) y - L (z1 p.1) y) ^ 2) +
            ∑ y, (Y (z2 p.1) (s2 p.2) y - L (z2 p.1) y) ^ 2) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun y _ => ?_)
        nlinarith [sq_nonneg ((Y (z1 p.1) (s1 p.2) y - L (z1 p.1) y) +
          (Y (z2 p.1) (s2 p.2) y - L (z2 p.1) y))]
      linarith
    · simp only [hbig, ↓reduceIte]
      exact mul_nonneg (by norm_num) (add_nonneg
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpt p) (hw_nn p))
  have hpt32 : ∀ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (32 * ((∑ y, (Y (z1 p.1) (s1 p.2) y - L (z1 p.1) y) ^ 2) +
        ∑ y, (Y (z2 p.1) (s2 p.2) y - L (z2 p.1) y) ^ 2)) =
      32 * ((wFull p * ∑ y, (Y (z1 p.1) (s1 p.2) y - L (z1 p.1) y) ^ 2) +
        wFull p * ∑ y, (Y (z2 p.1) (s2 p.2) y - L (z2 p.1) y) ^ 2) :=
    fun _ => by ring
  have hrhs : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (32 * ((∑ y, (Y (z1 p.1) (s1 p.2) y - L (z1 p.1) y) ^ 2) +
        ∑ y, (Y (z2 p.1) (s2 p.2) y - L (z2 p.1) y) ^ 2)) = 64 * e_0 := by
    rw [Finset.sum_congr rfl (fun p _ => hpt32 p), ← Finset.mul_sum,
      Finset.sum_add_distrib, hc1, hc2]
    ring
  linarith [hsum, hrhs]

private lemma rect_edge_line_bound {q d : ℕ} {Ξ : Type*} [Fintype Ξ]
    (ξLaw : Ξ → ℝ) (hξ : IsProbDist ξLaw) (f : (Fin d → Fin q) → Ξ → Fin q)
    (Y : (Fin d → Fin q) → Ξ → Fin q → ℝ)
    (hY : ∀ x s y, Y x s y = if f x s = y then 1 else 0)
    (L : (Fin d → Fin q) → Fin q → ℝ) (e_0 W_side : ℝ)
    (wFull : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ) → ℝ)
    (hw : ∀ p, wFull p = (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ξLaw p.2.1 * ξLaw p.2.2.1 *
      ξLaw p.2.2.2.1 * ξLaw p.2.2.2.2)
    (hw_nn : ∀ p, 0 ≤ wFull p)
    (z1 z2 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q))
    (s1 s2 : (Ξ × Ξ × Ξ × Ξ) → Ξ)
    (hedge_dis : W_side ≤ ∑ p, wFull p *
      (if f (z1 p.1) (s1 p.2) ≠ f (z2 p.1) (s2 p.2) then (1 : ℝ) else 0))
    (herr_edge : ∑ p, wFull p * (if 1 / 16 ≤ ∑ y : Fin q, ((L (z1 p.1) y - L (z2 p.1) y) -
      (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y)) ^ 2 then (1 : ℝ) else 0) ≤
      64 * e_0) :
    W_side - 64 * e_0 ≤ ∑ xx : (Fin d → Fin q) × (Fin d → Fin q),
      (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        (if 1 / 4 < ∑ y : Fin q, (L (z1 xx) y - L (z2 xx) y) ^ 2 then (1 : ℝ) else 0) := by
  have hpL_full : (∑ xx : (Fin d → Fin q) × (Fin d → Fin q), (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
      (if 1 / 4 < ∑ y : Fin q, (L (z1 xx) y - L (z2 xx) y) ^ 2 then (1 : ℝ) else 0)) =
      ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ), wFull p *
        (if 1 / 4 < ∑ y : Fin q, (L (z1 p.1) y - L (z2 p.1) y) ^ 2 then (1 : ℝ) else 0) := by
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun xx _ => ?_)
    have hss : (∑ ss : Ξ × Ξ × Ξ × Ξ, wFull (xx, ss) *
        (if 1 / 4 < ∑ y : Fin q, (L (z1 xx) y - L (z2 xx) y) ^ 2 then (1 : ℝ) else 0)) =
        (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
          (if 1 / 4 < ∑ y : Fin q, (L (z1 xx) y - L (z2 xx) y) ^ 2 then (1 : ℝ) else 0) := by
      rw [← Finset.sum_mul]
      simp_rw [Fintype.sum_prod_type]
      have h1 : ∑ s1 : Ξ, ∑ s2 : Ξ, ∑ s3 : Ξ, ∑ s4 : Ξ, wFull (xx, (s1, s2, s3, s4)) =
          (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) := by
        have hpt : ∀ s1 s2 s3 s4 : Ξ, wFull (xx, (s1, s2, s3, s4)) =
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (ξLaw s1 * (ξLaw s2 * (ξLaw s3 * ξLaw s4))) :=
          fun s1 s2 s3 s4 => by rw [hw]; ring
        simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one]
      rw [h1]
    exact hss.symm
  have hpt : ∀ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      (if f (z1 p.1) (s1 p.2) ≠ f (z2 p.1) (s2 p.2) then (1 : ℝ) else 0) ≤
      (if 1 / 4 < ∑ y : Fin q, (L (z1 p.1) y - L (z2 p.1) y) ^ 2 then (1 : ℝ) else 0) +
      (if 1 / 16 ≤ ∑ y : Fin q, ((L (z1 p.1) y - L (z2 p.1) y) -
        (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y)) ^ 2 then (1 : ℝ) else 0) := by
    intro p
    by_cases hne : f (z1 p.1) (s1 p.2) ≠ f (z2 p.1) (s2 p.2)
    · simp only [eq_true hne, ↓reduceIte]
      by_cases hbig : 1 / 16 ≤ ∑ y : Fin q, ((L (z1 p.1) y - L (z2 p.1) y) -
          (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y)) ^ 2
      · simp only [hbig, ↓reduceIte]
        have hnn : 0 ≤ (if 1 / 4 < ∑ y, (L (z1 p.1) y - L (z2 p.1) y) ^ 2 then
            (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · have hsm : ∑ y, ((L (z1 p.1) y - L (z2 p.1) y) -
            (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y)) ^ 2 < 1 / 16 := lt_of_not_ge hbig
        have hY2 : ∑ y : Fin q, (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y) ^ 2 = 2 := by
          have hpt_y : ∀ y : Fin q, (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y) ^ 2 =
              (if y = f (z1 p.1) (s1 p.2) then (1 : ℝ) else 0) +
              (if y = f (z2 p.1) (s2 p.2) then (1 : ℝ) else 0) := by
            intro y
            rw [hY, hY]
            by_cases h1 : f (z1 p.1) (s1 p.2) = y <;> by_cases h2 : f (z2 p.1) (s2 p.2) = y
            · exfalso; exact hne (h1.trans h2.symm)
            · simp only [h1, h2, Ne.symm h2, ↓reduceIte, sub_zero, one_pow, add_zero]
            · simp only [h1, h2, Ne.symm h1, ↓reduceIte, zero_sub, neg_sq, one_pow, zero_add]
            · simp only [h1, h2, Ne.symm h1, Ne.symm h2, ↓reduceIte]
              norm_num
          rw [Finset.sum_congr rfl (fun y _ => hpt_y y), Finset.sum_add_distrib]
          simp
        have hL_gt : 1 / 4 < ∑ y : Fin q, (L (z1 p.1) y - L (z2 p.1) y) ^ 2 := by
          have h2sq : ∑ y : Fin q, (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y) ^ 2 ≤
              2 * (∑ y, (L (z1 p.1) y - L (z2 p.1) y) ^ 2) +
              2 * ∑ y, ((L (z1 p.1) y - L (z2 p.1) y) -
                (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y)) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum (fun y _ => ?_)
            nlinarith [sq_nonneg (2 * (L (z1 p.1) y - L (z2 p.1) y) -
              (Y (z1 p.1) (s1 p.2) y - Y (z2 p.1) (s2 p.2) y))]
          linarith
        simp only [eq_true hL_gt, eq_false hbig, ↓reduceIte, add_zero, le_refl]
    · simp only [eq_false hne, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hpt p) (hw_nn p))
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  linarith [hpL_full, hedge_dis, herr_edge]

private lemma rect_indep_L {q d : ℕ} (hq0 : 0 < q) (S : Finset (Fin d))
    (μ : (Fin d → Fin q) → Fin q → ℝ)
    (hμ_const : ∀ x₁ x₂ y, μ x₁ y = μ x₂ y)
    (g_coord : Fin d → (Fin d → Fin q) → Fin q → ℝ)
    (hg_dep : ∀ i x₁ x₂, x₁ i = x₂ i → ∀ y, g_coord i x₁ y = g_coord i x₂ y) :
    let merge : Finset (Fin d) → (Fin d → Fin q) → (Fin d → Fin q) → (Fin d → Fin q) :=
      fun U A B i => if i ∈ U then A i else B i
    let L : (Fin d → Fin q) → Fin q → ℝ := fun x y => μ x y + ∑ i : Fin d, g_coord i x y
    let z00 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) := fun xx => xx.1
    let z10 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) :=
      fun xx => merge S xx.2 xx.1
    let z01 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) :=
      fun xx => merge S xx.1 xx.2
    let pL_S : ℝ := ∑ xx : (Fin d → Fin q) × (Fin d → Fin q),
      (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0)
    let pL_T : ℝ := ∑ xx : (Fin d → Fin q) × (Fin d → Fin q),
      (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)
    pL_S * pL_T =
      ∑ xx : (Fin d → Fin q) × (Fin d → Fin q), (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        ((if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
         (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)) := by
  intro merge L z00 z10 z01 pL_S pL_T
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  let eSC := splitCoordEquiv q S
  let ePair : (Fin d → Fin q) × (Fin d → Fin q) ≃
      (((i : {i // i ∈ S}) → Fin q) × ((i : {i // i ∈ S}) → Fin q)) ×
      (((j : {j // j ∉ S}) → Fin q) × ((j : {j // j ∉ S}) → Fin q)) :=
    (Equiv.prodCongr eSC eSC).trans
      { toFun := fun abcd => ((abcd.1.1, abcd.2.1), (abcd.1.2, abcd.2.2))
        invFun := fun acbd => ((acbd.1.1, acbd.2.1), (acbd.1.2, acbd.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hdepS : ∀ x1 x2 x1' x2' : Fin d → Fin q,
      (∀ i ∈ S, x1 i = x1' i ∧ x2 i = x2' i) →
      (∑ y : Fin q, (L (z00 (x1, x2)) y - L (z10 (x1, x2)) y) ^ 2) =
      ∑ y : Fin q, (L (z00 (x1', x2')) y - L (z10 (x1', x2')) y) ^ 2 := by
    intro x1 x2 x1' x2' hag
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hdiff_eq : L (z00 (x1, x2)) y - L (z10 (x1, x2)) y =
        ∑ i ∈ S, (g_coord i x1 y - g_coord i x2 y) := by
      dsimp [L, z00, z10]
      rw [hμ_const x1 (merge S x2 x1) y]
      have heq1 : (∑ i : Fin d, g_coord i x1 y) - ∑ i : Fin d, g_coord i (merge S x2 x1) y =
          ∑ i : Fin d, (g_coord i x1 y - g_coord i (merge S x2 x1) y) :=
        (Finset.sum_sub_distrib _ _).symm
      have hpt : ∀ i : Fin d, g_coord i x1 y - g_coord i (merge S x2 x1) y =
          if i ∈ S then g_coord i x1 y - g_coord i x2 y else 0 := by
        intro i; by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          rw [hg_dep i (merge S x2 x1) x2 (by dsimp [merge]; simp only [hi, ↓reduceIte]) y]
        · simp only [hi, ↓reduceIte]
          rw [hg_dep i (merge S x2 x1) x1 (by dsimp [merge]; simp only [hi, ↓reduceIte]) y,
            sub_self]
      rw [show μ x1 y + (∑ i : Fin d, g_coord i x1 y) -
          (μ x1 y + ∑ i : Fin d, g_coord i (merge S x2 x1) y) =
          (∑ i : Fin d, g_coord i x1 y) - ∑ i : Fin d, g_coord i (merge S x2 x1) y from by ring,
        heq1, Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_ite_mem, Finset.univ_inter]
    have hdiff_eq' : L (z00 (x1', x2')) y - L (z10 (x1', x2')) y =
        ∑ i ∈ S, (g_coord i x1' y - g_coord i x2' y) := by
      dsimp [L, z00, z10]
      rw [hμ_const x1' (merge S x2' x1') y]
      have heq1 : (∑ i : Fin d, g_coord i x1' y) - ∑ i : Fin d, g_coord i (merge S x2' x1') y =
          ∑ i : Fin d, (g_coord i x1' y - g_coord i (merge S x2' x1') y) :=
        (Finset.sum_sub_distrib _ _).symm
      have hpt : ∀ i : Fin d, g_coord i x1' y - g_coord i (merge S x2' x1') y =
          if i ∈ S then g_coord i x1' y - g_coord i x2' y else 0 := by
        intro i; by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          rw [hg_dep i (merge S x2' x1') x2' (by dsimp [merge]; simp only [hi, ↓reduceIte]) y]
        · simp only [hi, ↓reduceIte]
          rw [hg_dep i (merge S x2' x1') x1' (by dsimp [merge]; simp only [hi, ↓reduceIte]) y,
            sub_self]
      rw [show μ x1' y + (∑ i : Fin d, g_coord i x1' y) -
          (μ x1' y + ∑ i : Fin d, g_coord i (merge S x2' x1') y) =
          (∑ i : Fin d, g_coord i x1' y) -
            ∑ i : Fin d, g_coord i (merge S x2' x1') y from by ring,
        heq1, Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_ite_mem, Finset.univ_inter]
    rw [hdiff_eq, hdiff_eq']
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hg_dep i x1 x1' (hag i hi).1 y, hg_dep i x2 x2' (hag i hi).2 y]
  have hdepT : ∀ x1 x2 x1' x2' : Fin d → Fin q,
      (∀ j ∉ S, x1 j = x1' j ∧ x2 j = x2' j) →
      (∑ y : Fin q, (L (z00 (x1, x2)) y - L (z01 (x1, x2)) y) ^ 2) =
      ∑ y : Fin q, (L (z00 (x1', x2')) y - L (z01 (x1', x2')) y) ^ 2 := by
    intro x1 x2 x1' x2' hag
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hdiff_eq : L (z00 (x1, x2)) y - L (z01 (x1, x2)) y =
        ∑ j ∈ Sᶜ, (g_coord j x1 y - g_coord j x2 y) := by
      dsimp [L, z00, z01]
      rw [hμ_const x1 (merge S x1 x2) y]
      have heq1 : (∑ i : Fin d, g_coord i x1 y) - ∑ i : Fin d, g_coord i (merge S x1 x2) y =
          ∑ i : Fin d, (g_coord i x1 y - g_coord i (merge S x1 x2) y) :=
        (Finset.sum_sub_distrib _ _).symm
      have hpt : ∀ i : Fin d, g_coord i x1 y - g_coord i (merge S x1 x2) y =
          if i ∈ Sᶜ then g_coord i x1 y - g_coord i x2 y else 0 := by
        intro i; by_cases hi : i ∈ S
        · have hnc : i ∉ Sᶜ := Finset.notMem_compl.mpr hi
          simp only [hnc, ↓reduceIte]
          rw [hg_dep i (merge S x1 x2) x1 (by dsimp [merge]; simp only [hi, ↓reduceIte]) y,
            sub_self]
        · have hc : i ∈ Sᶜ := Finset.mem_compl.mpr hi
          simp only [hc, ↓reduceIte]
          rw [hg_dep i (merge S x1 x2) x2 (by dsimp [merge]; simp only [hi, ↓reduceIte]) y]
      rw [show μ x1 y + (∑ i : Fin d, g_coord i x1 y) -
          (μ x1 y + ∑ i : Fin d, g_coord i (merge S x1 x2) y) =
          (∑ i : Fin d, g_coord i x1 y) - ∑ i : Fin d, g_coord i (merge S x1 x2) y from by ring,
        heq1, Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_ite_mem, Finset.univ_inter]
    have hdiff_eq' : L (z00 (x1', x2')) y - L (z01 (x1', x2')) y =
        ∑ j ∈ Sᶜ, (g_coord j x1' y - g_coord j x2' y) := by
      dsimp [L, z00, z01]
      rw [hμ_const x1' (merge S x1' x2') y]
      have heq1 : (∑ i : Fin d, g_coord i x1' y) - ∑ i : Fin d, g_coord i (merge S x1' x2') y =
          ∑ i : Fin d, (g_coord i x1' y - g_coord i (merge S x1' x2') y) :=
        (Finset.sum_sub_distrib _ _).symm
      have hpt : ∀ i : Fin d, g_coord i x1' y - g_coord i (merge S x1' x2') y =
          if i ∈ Sᶜ then g_coord i x1' y - g_coord i x2' y else 0 := by
        intro i; by_cases hi : i ∈ S
        · have hnc : i ∉ Sᶜ := Finset.notMem_compl.mpr hi
          simp only [hnc, ↓reduceIte]
          rw [hg_dep i (merge S x1' x2') x1' (by dsimp [merge]; simp only [hi, ↓reduceIte]) y,
            sub_self]
        · have hc : i ∈ Sᶜ := Finset.mem_compl.mpr hi
          simp only [hc, ↓reduceIte]
          rw [hg_dep i (merge S x1' x2') x2' (by dsimp [merge]; simp only [hi, ↓reduceIte]) y]
      rw [show μ x1' y + (∑ i : Fin d, g_coord i x1' y) -
          (μ x1' y + ∑ i : Fin d, g_coord i (merge S x1' x2') y) =
          (∑ i : Fin d, g_coord i x1' y) -
            ∑ i : Fin d, g_coord i (merge S x1' x2') y from by ring,
        heq1, Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_ite_mem, Finset.univ_inter]
    rw [hdiff_eq, hdiff_eq']
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_compl.mp hj
    rw [hg_dep j x1 x1' (hag j hj').1 y, hg_dep j x2 x2' (hag j hj').2 y]
  let fS : (((i : {i // i ∈ S}) → Fin q) × ((i : {i // i ∈ S}) → Fin q)) → ℝ := fun a12 =>
    let xx := ePair.symm (a12, (fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩))
    if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then 1 else 0
  let fT : (((j : {j // j ∉ S}) → Fin q) × ((j : {j // j ∉ S}) → Fin q)) → ℝ := fun b12 =>
    let xx := ePair.symm ((fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩), b12)
    if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then 1 else 0
  have hfS_eq : ∀ xx, (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then
      (1 : ℝ) else 0) = fS (ePair xx).1 := fun xx => by
    dsimp [fS]
    have h1 := hdepS xx.1 xx.2 (ePair.symm ((ePair xx).1,
      (fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩))).1
      (ePair.symm ((ePair xx).1, (fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩))).2
      (fun i hi => by simp [ePair, eSC, splitCoordEquiv, hi])
    rw [h1]
  have hfT_eq : ∀ xx, (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then
      (1 : ℝ) else 0) = fT (ePair xx).2 := fun xx => by
    dsimp [fT]
    have h1 := hdepT xx.1 xx.2 (ePair.symm ((fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩),
      (ePair xx).2)).1
      (ePair.symm ((fun _ => ⟨0, hq0⟩, fun _ => ⟨0, hq0⟩), (ePair xx).2)).2
      (fun j hj => by simp [ePair, eSC, splitCoordEquiv, hj])
    rw [h1]
  have hcard_S : (Fintype.card (((i : {i // i ∈ S}) → Fin q) ×
      ((i : {i // i ∈ S}) → Fin q)) : ℝ) = (q : ℝ) ^ (2 * S.card) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have hcs : Fintype.card {i : Fin d // i ∈ S} = S.card := Fintype.card_coe S
    rw [hcs]
    push_cast; rw [← pow_add, two_mul]
  have hcard_T : (Fintype.card (((j : {j // j ∉ S}) → Fin q) ×
      ((j : {j // j ∉ S}) → Fin q)) : ℝ) = (q : ℝ) ^ (2 * (Sᶜ).card) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    have hcc : Fintype.card {j : Fin d // j ∉ S} = (Sᶜ).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun j => (Finset.mem_compl).symm))
    rw [hcc, ← pow_add, two_mul]
  have hpow_ST : (q : ℝ) ^ (2 * S.card) * (q : ℝ) ^ (2 * (Sᶜ).card) = ((q ^ d : ℕ) : ℝ) ^ 2 := by
    rw [← pow_add, ← mul_add, Finset.card_add_card_compl, Fintype.card_fin]
    push_cast; rw [mul_comm 2 d, pow_mul]
  have hpS_fact : pL_S = (∑ a12, fS a12) / (q : ℝ) ^ (2 * S.card) := by
    dsimp [pL_S]
    simp_rw [hfS_eq]
    rw [← Finset.mul_sum, ← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type]
    simp_rw [ePair.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hcard_T]
    have hq_inv : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) = 1 / ((q ^ d : ℕ) : ℝ) ^ 2 := by
      push_cast; rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
      field [(pow_pos hq_posR d).ne']
    rw [hq_inv, ← hpow_ST]
    field [(pow_pos hq_posR (2 * S.card)).ne', (pow_pos hq_posR (2 * (Sᶜ).card)).ne']
  have hpT_fact : pL_T = (∑ b12, fT b12) / (q : ℝ) ^ (2 * (Sᶜ).card) := by
    dsimp [pL_T]
    simp_rw [hfT_eq]
    rw [← Finset.mul_sum, ← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [ePair.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hcard_S]
    have hq_inv : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) = 1 / ((q ^ d : ℕ) : ℝ) ^ 2 := by
      push_cast; rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
      field [(pow_pos hq_posR d).ne']
    rw [hq_inv, ← hpow_ST]
    field [(pow_pos hq_posR (2 * S.card)).ne', (pow_pos hq_posR (2 * (Sᶜ).card)).ne']
  have hboth_fact : (∑ xx, (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
      ((if 1 / 4 < ∑ y, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
       (if 1 / 4 < ∑ y, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0))) =
      ((∑ a12, fS a12) * (∑ b12, fT b12)) / ((q ^ d : ℕ) : ℝ) ^ 2 := by
    simp_rw [hfS_eq, hfT_eq]
    rw [← Finset.mul_sum, ← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type]
    simp_rw [ePair.apply_symm_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    have hq_inv : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) = 1 / ((q ^ d : ℕ) : ℝ) ^ 2 := by
      push_cast; rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
      field [(pow_pos hq_posR d).ne']
    rw [hq_inv]; ring
  rw [hpS_fact, hpT_fact, hboth_fact, ← hpow_ST]
  ring

private lemma rect_WS_WT_le_272 {q d : ℕ} (hq : 32 ≤ q) {Ξ : Type*} [Fintype Ξ]
    (ξLaw : Ξ → ℝ) (hξ : IsProbDist ξLaw) (f : (Fin d → Fin q) → Ξ → Fin q)
    (S : Finset (Fin d)) :
    let Y : (Fin d → Fin q) → Ξ → Fin q → ℝ := fun x s y => if f x s = y then 1 else 0
    let Ybar : (Fin d → Fin q) → Fin q → ℝ := fun x y => ∑ s : Ξ, ξLaw s * Y x s y
    let g_coord : Fin d → (Fin d → Fin q) → Fin q → ℝ := fun i => anovaComp {i} Ybar
    let e_seed : ℝ := 1 - vecNormSqQ Ybar
    let res : ℝ := ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card),
      vecNormSqQ (anovaComp U Ybar)
    let e_0 : ℝ := res + e_seed
    let W_S : ℝ := ∑ i ∈ S, vecNormSqQ (g_coord i)
    let W_T : ℝ := ∑ i ∈ Sᶜ, vecNormSqQ (g_coord i)
    W_S * W_T ≤ 272 * e_0 := by
  intro Y Ybar g_coord e_seed res e_0 W_S W_T
  have hq0 : 0 < q := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  have hη_props := eta_ge_mu_and_e0 hq ξLaw hξ f
  dsimp only at hη_props
  have he_seed_nn : 0 ≤ e_seed := hη_props.1
  have he0_nn : 0 ≤ e_0 := hη_props.2.2.1
  have hW_S_nn : 0 ≤ W_S := Finset.sum_nonneg (fun _ _ => vecNormSqQ_nonneg _)
  have hW_T_nn : 0 ≤ W_T := Finset.sum_nonneg (fun _ _ => vecNormSqQ_nonneg _)
  have hW_tot_le1 : W_S + W_T ≤ 1 := by
    have hsplit_norm : vecNormSqQ Ybar = vecNormSqQ (anovaComp ∅ Ybar) +
        (∑ i : Fin d, vecNormSqQ (g_coord i)) + res := by
      rw [vecNormSqQ_anova_decomp hq0 Ybar]
      let U0 : Finset (Finset (Fin d)) := {∅}
      let U1 : Finset (Finset (Fin d)) :=
        Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
      let U2 : Finset (Finset (Fin d)) := Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card)
      have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = U0 ∪ (U1 ∪ U2) := by
        ext U
        simp only [U0, U1, U2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_filter, true_and, true_iff]
        by_cases h0 : U.card = 0
        · left; exact Finset.card_eq_zero.mp h0
        · by_cases h1 : U.card = 1
          · right; left; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; exact ⟨i, hi.symm⟩
          · right; right; omega
      have hd0 : Disjoint U0 (U1 ∪ U2) := by
        rw [Finset.disjoint_left]; intro U h0 h12
        rw [Finset.mem_singleton.mp h0] at h12
        simp only [U1, U2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at h12
        rcases h12 with ⟨i, hi⟩ | hc
        · exact Finset.singleton_ne_empty i hi
        · rw [Finset.card_empty] at hc; omega
      have hd12 : Disjoint U1 U2 := by
        rw [Finset.disjoint_left]; intro U h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        have hc := (Finset.mem_filter.mp h2).2
        rw [Finset.card_singleton] at hc; omega
      rw [hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
      have hs0 : ∑ U ∈ U0, vecNormSqQ (anovaComp U Ybar) = vecNormSqQ (anovaComp ∅ Ybar) := by
        simp [U0]
      have hs1 : ∑ U ∈ U1, vecNormSqQ (anovaComp U Ybar) = ∑ i : Fin d, vecNormSqQ (g_coord i) := by
        dsimp [U1]; rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h)]
      rw [hs0, hs1, add_assoc]
    have hST_eq : W_S + W_T = ∑ i : Fin d, vecNormSqQ (g_coord i) :=
      Finset.sum_add_sum_compl S (fun i => vecNormSqQ (g_coord i))
    have h1 : vecNormSqQ Ybar ≤ 1 := by unfold e_seed at he_seed_nn; linarith
    linarith [vecNormSqQ_nonneg (anovaComp ∅ Ybar), hη_props.2.1]
  have hW_S_le1 : W_S ≤ 1 := by linarith
  have hW_T_le1 : W_T ≤ 1 := by linarith
  -- Rectangle corners on `(Fin d → Fin q) × (Fin d → Fin q)`
  let merge : Finset (Fin d) → (Fin d → Fin q) → (Fin d → Fin q) → (Fin d → Fin q) :=
    fun U A B i => if i ∈ U then A i else B i
  let μ : (Fin d → Fin q) → Fin q → ℝ := anovaComp ∅ Ybar
  let L : (Fin d → Fin q) → Fin q → ℝ := fun x y => μ x y + ∑ i : Fin d, g_coord i x y
  have hL_norm : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ y : Fin q,
      (L x y - Ybar x y) ^ 2 = res := by
    have hsub_eq : (fun x y => Ybar x y - L x y) = fun x y =>
        ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card), anovaComp U Ybar x y := by
      ext x y
      have htot := anova_sum_all Ybar x y
      let U0 : Finset (Finset (Fin d)) := {∅}
      let U1 : Finset (Finset (Fin d)) :=
        Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
      let U2 : Finset (Finset (Fin d)) := Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card)
      have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = U0 ∪ (U1 ∪ U2) := by
        ext U
        simp only [U0, U1, U2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_filter, true_and, true_iff]
        by_cases h0 : U.card = 0
        · left; exact Finset.card_eq_zero.mp h0
        · by_cases h1 : U.card = 1
          · right; left; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; exact ⟨i, hi.symm⟩
          · right; right; omega
      have hd0 : Disjoint U0 (U1 ∪ U2) := by
        rw [Finset.disjoint_left]; intro U h0 h12
        rw [Finset.mem_singleton.mp h0] at h12
        simp only [U1, U2, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at h12
        rcases h12 with ⟨i, hi⟩ | hc
        · exact Finset.singleton_ne_empty i hi
        · rw [Finset.card_empty] at hc; omega
      have hd12 : Disjoint U1 U2 := by
        rw [Finset.disjoint_left]; intro U h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        have hc := (Finset.mem_filter.mp h2).2
        rw [Finset.card_singleton] at hc; omega
      rw [← htot, hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
      have hs0 : ∑ U ∈ U0, anovaComp U Ybar x y = μ x y := by simp [U0, μ]
      have hs1 : ∑ U ∈ U1, anovaComp U Ybar x y = ∑ i : Fin d, g_coord i x y := by
        dsimp [U1]; rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h)]
      rw [hs0, hs1]; dsimp [L, U2]; ring
    have hnorm : vecNormSqQ (fun x y => L x y - Ybar x y) = res := by
      have heq_n : vecNormSqQ (fun x y => L x y - Ybar x y) =
          vecNormSqQ (fun x y => Ybar x y - L x y) := by
        unfold vecNormSqQ vecInnerQ
        congr 1; refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
      rw [heq_n, hsub_eq]
      exact vecNormSqQ_sum_orthog _ (fun U => anovaComp U Ybar)
        (fun U₁ _ U₂ _ hne => anovaComp_orthog hq0 hne Ybar Ybar)
    unfold vecNormSqQ vecInnerQ at hnorm
    simpa [sq] using hnorm
  have hYL_err : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ s : Ξ,
      ξLaw s * ∑ y : Fin q, (Y x s y - L x y) ^ 2 = e_0 := by
    have hsum_y : ∀ x : Fin d → Fin q, ∑ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - L x y) ^ 2 =
        (∑ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2) +
        ∑ y : Fin q, (L x y - Ybar x y) ^ 2 := by
      intro x
      have hpt : ∀ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - L x y) ^ 2 =
          ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 +
          2 * ∑ y : Fin q, (ξLaw s * (Y x s y - Ybar x y)) * (Ybar x y - L x y) +
          ξLaw s * ∑ y : Fin q, (Ybar x y - L x y) ^ 2 := by
        intro s
        have hin : ∀ y : Fin q, (Y x s y - L x y) ^ 2 =
            (Y x s y - Ybar x y) ^ 2 + 2 * ((Y x s y - Ybar x y) * (Ybar x y - L x y)) +
              (Ybar x y - L x y) ^ 2 := fun y => by ring
        have hsum1 : ∑ y : Fin q, (Y x s y - L x y) ^ 2 =
            (∑ y : Fin q, (Y x s y - Ybar x y) ^ 2) +
            2 * (∑ y : Fin q, (Y x s y - Ybar x y) * (Ybar x y - L x y)) +
            ∑ y : Fin q, (Ybar x y - L x y) ^ 2 := by
          simp_rw [hin, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hmid : ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) * (Ybar x y - L x y) =
            ∑ y : Fin q, (ξLaw s * (Y x s y - Ybar x y)) * (Ybar x y - L x y) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun y _ => by ring)
        rw [hsum1, mul_add, mul_add, ← mul_assoc, mul_comm (ξLaw s) 2, mul_assoc, hmid]
      rw [Finset.sum_congr rfl (fun s _ => hpt s), Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h0 :
          ∑ s : Ξ, 2 * ∑ y : Fin q, (ξLaw s * (Y x s y - Ybar x y)) * (Ybar x y - L x y) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hin :
            ∀ y : Fin q, ∑ s : Ξ, (ξLaw s * (Y x s y - Ybar x y)) * (Ybar x y - L x y) = 0 := by
          intro y
          rw [← Finset.sum_mul]
          have hbar0 : ∑ s : Ξ, ξLaw s * (Y x s y - Ybar x y) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hξ.2, one_mul]
            change Ybar x y - Ybar x y = 0; ring
          rw [hbar0, zero_mul]
        rw [Finset.sum_congr rfl (fun y _ => hin y), Finset.sum_const_zero, mul_zero]
      have hL2 : ∑ s : Ξ, ξLaw s * ∑ y : Fin q, (Ybar x y - L x y) ^ 2 =
          ∑ y : Fin q, (L x y - Ybar x y) ^ 2 := by
        rw [← Finset.sum_mul, hξ.2, one_mul]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      rw [h0, add_zero, hL2]
    simp_rw [hsum_y, Finset.sum_add_distrib, mul_add]
    have he_seed_eq : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, ∑ s : Ξ,
        ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 = e_seed := by
      -- Prove directly via `1 - vecNormSqQ Ybar`
      have hY1 : ∀ x s, ∑ y : Fin q, Y x s y ^ 2 = 1 := fun x s => by
        dsimp [Y]; rw [Finset.sum_eq_single (f x s)]; · simp
        · intro y _ hne; simp [Ne.symm hne]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hyx : ∀ x : Fin d → Fin q, ∑ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
          1 - ∑ y : Fin q, Ybar x y ^ 2 := by
        intro x
        have hpt : ∀ s : Ξ, ξLaw s * ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
            ξLaw s * 1 - 2 * ∑ y : Fin q, (ξLaw s * Y x s y) * Ybar x y +
              ξLaw s * ∑ y : Fin q, Ybar x y ^ 2 := by
          intro s
          have h1 : ∑ y : Fin q, (Y x s y - Ybar x y) ^ 2 =
              ∑ y : Fin q, Y x s y ^ 2 - 2 * ∑ y : Fin q, Y x s y * Ybar x y +
                ∑ y : Fin q, Ybar x y ^ 2 := by
            have hqpt : ∀ y, (Y x s y - Ybar x y) ^ 2 =
                Y x s y ^ 2 - 2 * (Y x s y * Ybar x y) + Ybar x y ^ 2 := fun y => by ring
            simp_rw [hqpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h2 : ξLaw s * ∑ y : Fin q, Y x s y * Ybar x y =
              ∑ y : Fin q, (ξLaw s * Y x s y) * Ybar x y := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun y _ => by ring)
          rw [h1, hY1 x s, mul_add, mul_sub, mul_one, ← mul_assoc, mul_comm (ξLaw s) 2,
            mul_assoc, h2]
        rw [Finset.sum_congr rfl (fun s _ => hpt s), Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : ∑ s : Ξ, ξLaw s * (1 : ℝ) = 1 := by rw [← Finset.sum_mul, hξ.2, one_mul]
        have h2 : ∑ s : Ξ, 2 * ∑ y : Fin q, (ξLaw s * Y x s y) * Ybar x y =
            2 * ∑ y : Fin q, Ybar x y ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [← Finset.sum_mul]
          change Ybar x y * Ybar x y = Ybar x y ^ 2
          ring
        have h3 : ∑ s : Ξ, ξLaw s * ∑ y : Fin q, Ybar x y ^ 2 = ∑ y : Fin q, Ybar x y ^ 2 := by
          rw [← Finset.sum_mul, hξ.2, one_mul]
        rw [h1, h2, h3]; ring
      simp_rw [hyx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
        push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
      unfold e_seed vecNormSqQ vecInnerQ
      simp_rw [← sq]
      rw [mul_sub, hq_pow]
    rw [he_seed_eq, hL_norm]
    dsimp [e_0]; ring
  -- Measure helper on `Ω := (Fin d → Fin q) × (Fin d → Fin q) × Ξ × Ξ × Ξ × Ξ`
  let wFull : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ) → ℝ := fun p =>
    (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ξLaw p.2.1 * ξLaw p.2.2.1 *
      ξLaw p.2.2.2.1 * ξLaw p.2.2.2.2
  have hwFull_prob : IsProbDist wFull := by
    refine ⟨fun p => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (hξ.1 _)) (hξ.1 _)) (hξ.1 _)) (hξ.1 _), ?_⟩
    dsimp [wFull]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hξ.2, mul_one]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    have hq_pow : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (((q ^ d : ℕ) : ℝ) * ((q ^ d : ℕ) : ℝ)) = 1 := by
      push_cast; rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
      field [(pow_pos hq_posR d).ne']
    calc
      ((q ^ d : ℕ) : ℝ) * (((q ^ d : ℕ) : ℝ) * (q : ℝ) ^ (-(d : ℤ) - (d : ℤ))) =
          (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (((q ^ d : ℕ) : ℝ) * ((q ^ d : ℕ) : ℝ)) := by ring
      _ = 1 := hq_pow
  -- Corner points for `p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ)`
  let z00 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) := fun xx => xx.1
  let z10 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) := fun xx => merge S xx.2 xx.1
  let z01 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) := fun xx => merge S xx.1 xx.2
  let z11 : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q) := fun xx => xx.2
  have hL_alt0 : ∀ xx y, L (z00 xx) y - L (z10 xx) y - L (z01 xx) y + L (z11 xx) y = 0 := by
    intro xx y
    dsimp [L]
    have hμ0 : μ (z00 xx) y = μ (z10 xx) y ∧ μ (z01 xx) y = μ (z11 xx) y :=
      ⟨hη_props.2.2.2.2.2.1 _ _ y, hη_props.2.2.2.2.2.1 _ _ y⟩
    have hg_pt : ∀ i : Fin d,
        g_coord i (z00 xx) y - g_coord i (z10 xx) y -
          g_coord i (z01 xx) y + g_coord i (z11 xx) y = 0 := by
      intro i
      by_cases hi : i ∈ S
      · have h1 : g_coord i (z00 xx) y = g_coord i (z01 xx) y :=
          g_coord_depends_only_on_i hq0 i Ybar (by simp [z00, z01, merge, hi]) y
        have h2 : g_coord i (z10 xx) y = g_coord i (z11 xx) y :=
          g_coord_depends_only_on_i hq0 i Ybar (by simp [z10, z11, merge, hi]) y
        linarith
      · have h1 : g_coord i (z00 xx) y = g_coord i (z10 xx) y :=
          g_coord_depends_only_on_i hq0 i Ybar (by simp [z00, z10, merge, hi]) y
        have h2 : g_coord i (z01 xx) y = g_coord i (z11 xx) y :=
          g_coord_depends_only_on_i hq0 i Ybar (by simp [z01, z11, merge, hi]) y
        linarith
    have hsum_0 : (∑ i : Fin d, g_coord i (z00 xx) y) - (∑ i : Fin d, g_coord i (z10 xx) y) -
        (∑ i : Fin d, g_coord i (z01 xx) y) + ∑ i : Fin d, g_coord i (z11 xx) y = 0 := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun i _ => hg_pt i)
    linarith [hμ0.1, hμ0.2]
  -- Each marginal corner `(z, s)` has expected `∑ y, (Y z s y - L z y)^2 = e_0`
  have hcorner_err : ∀ (zfn : ((Fin d → Fin q) × (Fin d → Fin q)) → (Fin d → Fin q))
      (sfn : (Ξ × Ξ × Ξ × Ξ) → Ξ)
      (hz_bij : ∃ (eZ : ((Fin d → Fin q) × (Fin d → Fin q)) ≃
        ((Fin d → Fin q) × (Fin d → Fin q))), ∀ xx, zfn xx = (eZ xx).1)
      (hs_bij : ∃ (eS : (Ξ × Ξ × Ξ × Ξ) ≃ (Ξ × Ξ × Ξ × Ξ)),
        (∀ ss, sfn ss = (eS ss).1) ∧
        (∀ ss, ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2 =
          ξLaw (eS ss).1 * ξLaw (eS ss).2.1 * ξLaw (eS ss).2.2.1 * ξLaw (eS ss).2.2.2)),
      ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * ∑ y : Fin q, (Y (zfn p.1) (sfn p.2) y - L (zfn p.1) y) ^ 2 = e_0 :=
    fun zfn sfn hz_bij hs_bij =>
      rect_corner_err hq0 ξLaw hξ Y L e_0 wFull (fun _ => rfl) hYL_err zfn sfn hz_bij hs_bij
  -- Construct the explicit corner bijections
  have hc00 : ∑ p, wFull p * ∑ y : Fin q, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2 = e_0 :=
    hcorner_err z00 (fun ss => ss.1) ⟨Equiv.refl _, fun _ => rfl⟩
      ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩
  have heZ10 : ∃ (eZ : ((Fin d → Fin q) × (Fin d → Fin q)) ≃
      ((Fin d → Fin q) × (Fin d → Fin q))), ∀ xx, z10 xx = (eZ xx).1 := by
    refine ⟨{ toFun := fun xx => (merge S xx.2 xx.1, merge S xx.1 xx.2)
              invFun := fun xx => (merge S xx.2 xx.1, merge S xx.1 xx.2)
              left_inv := fun xx => by
                ext i <;> by_cases h : i ∈ S <;> simp [merge, h]
              right_inv := fun xx => by
                ext i <;> by_cases h : i ∈ S <;> simp [merge, h] }, fun _ => rfl⟩
  have hc10 : ∑ p, wFull p * ∑ y : Fin q, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2 = e_0 :=
    hcorner_err z10 (fun ss => ss.2.1) heZ10
      ⟨{ toFun := fun ss => (ss.2.1, ss.1, ss.2.2.1, ss.2.2.2)
         invFun := fun ss => (ss.2.1, ss.1, ss.2.2.1, ss.2.2.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }, fun _ => rfl, fun ss => by ring⟩
  have heZ01 : ∃ (eZ : ((Fin d → Fin q) × (Fin d → Fin q)) ≃
      ((Fin d → Fin q) × (Fin d → Fin q))), ∀ xx, z01 xx = (eZ xx).1 := by
    refine ⟨{ toFun := fun xx => (merge S xx.1 xx.2, merge S xx.2 xx.1)
              invFun := fun xx => (merge S xx.1 xx.2, merge S xx.2 xx.1)
              left_inv := fun xx => by
                ext i <;> by_cases h : i ∈ S <;> simp [merge, h]
              right_inv := fun xx => by
                ext i <;> by_cases h : i ∈ S <;> simp [merge, h] }, fun _ => rfl⟩
  have hc01 : ∑ p, wFull p * ∑ y : Fin q, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2 = e_0 :=
    hcorner_err z01 (fun ss => ss.2.2.1) heZ01
      ⟨{ toFun := fun ss => (ss.2.2.1, ss.2.1, ss.1, ss.2.2.2)
         invFun := fun ss => (ss.2.2.1, ss.2.1, ss.1, ss.2.2.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }, fun _ => rfl, fun ss => by ring⟩
  have hc11 : ∑ p, wFull p * ∑ y : Fin q, (Y (z11 p.1) p.2.2.2.2 y - L (z11 p.1) y) ^ 2 = e_0 :=
    hcorner_err z11 (fun ss => ss.2.2.2) ⟨Equiv.prodComm _ _, fun _ => rfl⟩
      ⟨{ toFun := fun ss => (ss.2.2.2, ss.2.1, ss.2.2.1, ss.1)
         invFun := fun ss => (ss.2.2.2, ss.2.1, ss.2.2.1, ss.1)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }, fun _ => rfl, fun ss => by ring⟩
  -- 1) `Pr[f z00 s00 ≠ f z10 s10 ∧ f z00 s00 ≠ f z01 s01] ≤ 16 * e_0`
  have h16 : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
        f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) ≤ 16 * e_0 := by
    have hpt : ∀ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
          f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) ≤
        4 * ((∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2) +
          (∑ y, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2) +
          (∑ y, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2) +
          (∑ y, (Y (z11 p.1) p.2.2.2.2 y - L (z11 p.1) y) ^ 2)) := by
      intro p
      by_cases hcond : f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
          f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1
      · simp only [eq_true hcond, ↓reduceIte]
        let a := f (z00 p.1) p.2.1
        have h1 : (1 : ℝ) ≤ (Y (z00 p.1) p.2.1 a - Y (z10 p.1) p.2.2.1 a -
            Y (z01 p.1) p.2.2.2.1 a + Y (z11 p.1) p.2.2.2.2 a) ^ 2 := by
          have ha00 : Y (z00 p.1) p.2.1 a = 1 := by simp [Y, a]
          have ha10 : Y (z10 p.1) p.2.2.1 a = 0 := by
            dsimp [Y, a]; simp only [eq_false hcond.1.symm, ↓reduceIte]
          have ha01 : Y (z01 p.1) p.2.2.2.1 a = 0 := by
            dsimp [Y, a]; simp only [eq_false hcond.2.symm, ↓reduceIte]
          have ha11 : 0 ≤ Y (z11 p.1) p.2.2.2.2 a := by dsimp [Y]; split_ifs <;> norm_num
          rw [ha00, ha10, ha01]
          have hlin : (1 : ℝ) ≤ 1 - 0 - 0 + Y (z11 p.1) p.2.2.2.2 a := by linarith
          exact one_le_pow₀ hlin
        have h2 : (Y (z00 p.1) p.2.1 a - Y (z10 p.1) p.2.2.1 a -
            Y (z01 p.1) p.2.2.2.1 a + Y (z11 p.1) p.2.2.2.2 a) ^ 2 ≤
            4 * ((Y (z00 p.1) p.2.1 a - L (z00 p.1) a) ^ 2 +
              (Y (z10 p.1) p.2.2.1 a - L (z10 p.1) a) ^ 2 +
              (Y (z01 p.1) p.2.2.2.1 a - L (z01 p.1) a) ^ 2 +
              (Y (z11 p.1) p.2.2.2.2 a - L (z11 p.1) a) ^ 2) := by
          have hL0 := hL_alt0 p.1 a
          have heq : Y (z00 p.1) p.2.1 a - Y (z10 p.1) p.2.2.1 a -
              Y (z01 p.1) p.2.2.2.1 a + Y (z11 p.1) p.2.2.2.2 a =
              (Y (z00 p.1) p.2.1 a - L (z00 p.1) a) -
              (Y (z10 p.1) p.2.2.1 a - L (z10 p.1) a) -
              (Y (z01 p.1) p.2.2.2.1 a - L (z01 p.1) a) +
              (Y (z11 p.1) p.2.2.2.2 a - L (z11 p.1) a) := by linarith
          rw [heq]
          nlinarith [sq_nonneg ((Y (z00 p.1) p.2.1 a - L (z00 p.1) a) +
              (Y (z10 p.1) p.2.2.1 a - L (z10 p.1) a)),
            sq_nonneg ((Y (z01 p.1) p.2.2.2.1 a - L (z01 p.1) a) +
              (Y (z11 p.1) p.2.2.2.2 a - L (z11 p.1) a)),
            sq_nonneg ((Y (z00 p.1) p.2.1 a - L (z00 p.1) a) -
              (Y (z10 p.1) p.2.2.1 a - L (z10 p.1) a) +
              (Y (z01 p.1) p.2.2.2.1 a - L (z01 p.1) a) -
              (Y (z11 p.1) p.2.2.2.2 a - L (z11 p.1) a))]
        have h3 : (Y (z00 p.1) p.2.1 a - L (z00 p.1) a) ^ 2 ≤
            ∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        have h4 : (Y (z10 p.1) p.2.2.1 a - L (z10 p.1) a) ^ 2 ≤
            ∑ y, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        have h5 : (Y (z01 p.1) p.2.2.2.1 a - L (z01 p.1) a) ^ 2 ≤
            ∑ y, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        have h6 : (Y (z11 p.1) p.2.2.2.2 a - L (z11 p.1) a) ^ 2 ≤
            ∑ y, (Y (z11 p.1) p.2.2.2.2 y - L (z11 p.1) y) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        linarith
      · simp only [eq_false hcond, ↓reduceIte]
        exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt p) (hwFull_prob.1 p))
    have hpt4 : ∀ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (4 * ((∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2) +
          (∑ y, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2) +
          (∑ y, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2) +
          (∑ y, (Y (z11 p.1) p.2.2.2.2 y - L (z11 p.1) y) ^ 2))) =
        4 * ((wFull p * ∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2) +
          (wFull p * ∑ y, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2) +
          (wFull p * ∑ y, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2) +
          (wFull p * ∑ y, (Y (z11 p.1) p.2.2.2.2 y - L (z11 p.1) y) ^ 2)) :=
      fun p => by ring
    have hrhs : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (4 * ((∑ y, (Y (z00 p.1) p.2.1 y - L (z00 p.1) y) ^ 2) +
          (∑ y, (Y (z10 p.1) p.2.2.1 y - L (z10 p.1) y) ^ 2) +
          (∑ y, (Y (z01 p.1) p.2.2.2.1 y - L (z01 p.1) y) ^ 2) +
          (∑ y, (Y (z11 p.1) p.2.2.2.2 y - L (z11 p.1) y) ^ 2))) = 16 * e_0 := by
      rw [Finset.sum_congr rfl (fun p _ => hpt4 p), ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hc00, hc10, hc01, hc11]
      ring
    linarith [hsum, hrhs]
  -- 2) Edge disagreement probabilities ≥ `W_S` and `W_T`
  have hedge_S_dis : W_S ≤ ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) := by
    let P_T : (Fin d → Fin q) → Fin q → ℝ :=
      applyCoordList (fun j => if j ∈ S then avgCoordOp j else id) (List.finRange d) Ybar
    have heq_eq : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 = f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) =
        vecNormSqQ P_T := by
      have hss_eval : ∀ x1 x2 : Fin d → Fin q,
          ∑ ss : Ξ × Ξ × Ξ × Ξ,
            (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2) *
              (if f x1 ss.1 = f x2 ss.2.1 then (1 : ℝ) else 0) =
          ∑ y : Fin q, Ybar x1 y * Ybar x2 y := by
        intro x1 x2
        simp_rw [Fintype.sum_prod_type]
        have h34 : ∀ s1 s2 : Ξ, (∑ s3 : Ξ, ∑ s4 : Ξ,
            (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4) *
              (if f x1 s1 = f x2 s2 then (1 : ℝ) else 0)) =
            (ξLaw s1 * ξLaw s2) * (if f x1 s1 = f x2 s2 then (1 : ℝ) else 0) := by
          intro s1 s2
          have hpt : ∀ s3 s4 : Ξ, (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4) *
              (if f x1 s1 = f x2 s2 then (1 : ℝ) else 0) =
              ((ξLaw s1 * ξLaw s2) * (if f x1 s1 = f x2 s2 then (1 : ℝ) else 0)) *
                (ξLaw s3 * ξLaw s4) := fun _ _ => by ring
          simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one]
        simp_rw [h34]
        dsimp [Ybar, Y]
        have hpt : ∀ s1 s2 : Ξ, (ξLaw s1 * ξLaw s2) *
            (if f x1 s1 = f x2 s2 then (1 : ℝ) else 0) =
            ∑ y : Fin q, (ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s2 * (if f x2 s2 = y then (1 : ℝ) else 0)) := by
          intro s1 s2
          by_cases h12 : f x1 s1 = f x2 s2
          · simp only [h12, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (f x2 s2)]
            · simp
            · intro y _ hy; simp [Ne.symm hy]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          · simp only [h12, ↓reduceIte, mul_zero]
            refine Finset.sum_eq_zero (fun y _ => ?_)
            by_cases hy1 : f x1 s1 = y
            · have hy2 : f x2 s2 ≠ y := fun h => h12 (hy1.trans h.symm)
              simp [hy1, hy2]
            · simp [hy1]
        rw [Finset.sum_congr rfl (fun s1 _ => Finset.sum_congr rfl (fun s2 _ => hpt s1 s2))]
        rw [Finset.sum_comm]
        have hswap : ∀ s2 : Ξ, (∑ s1 : Ξ, ∑ y : Fin q,
            (ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s2 * (if f x2 s2 = y then (1 : ℝ) else 0))) =
            ∑ y : Fin q, (∑ s1 : Ξ, ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s2 * (if f x2 s2 = y then (1 : ℝ) else 0)) := fun s2 => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => by rw [Finset.sum_mul])
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.mul_sum])
      have hlhs : (∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
          wFull p * (if f (z00 p.1) p.2.1 = f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0)) =
          (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ∑ x1 : Fin d → Fin q, ∑ x2 : Fin d → Fin q,
            ∑ y : Fin q, Ybar x1 y * Ybar (merge S x2 x1) y := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x2 _ => ?_)
        have hpt : ∀ ss : Ξ × Ξ × Ξ × Ξ,
            wFull ((x1, x2), ss) *
              (if f (z00 (x1, x2)) ss.1 = f (z10 (x1, x2)) ss.2.1 then (1 : ℝ) else 0) =
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
              ((ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2) *
                (if f x1 ss.1 = f (merge S x2 x1) ss.2.1 then (1 : ℝ) else 0)) := fun ss => by
          dsimp [wFull, z00, z10]; ring
        rw [Finset.sum_congr rfl (fun ss _ => hpt ss), ← Finset.mul_sum,
          hss_eval x1 (merge S x2 x1)]
      have hmerge_eq : ∀ x1 x2 : Fin d → Fin q,
          merge S x2 x1 = (fun j => if j ∈ List.finRange d ∧ j ∈ S then x2 j else x1 j) := by
        intro x1 x2; ext j; simp only [merge, List.mem_finRange, true_and]
      have hsum_x2 : ∀ x1 : Fin d → Fin q, ∀ y : Fin q,
          ∑ x2 : Fin d → Fin q, Ybar x1 y * Ybar (merge S x2 x1) y =
          (q : ℝ) ^ d * (Ybar x1 y * P_T x1 y) := by
        intro x1 y
        rw [← Finset.mul_sum]
        have hmg := sum_merge_eq_avgComplList hq0 (List.finRange d) (List.nodup_finRange d) S
          Ybar x1 x1 y
        have heq_f : (∑ x2 : Fin d → Fin q, Ybar (merge S x2 x1) y) =
            ∑ z : Fin d → Fin q,
              Ybar (fun j => if j ∈ List.finRange d ∧ j ∈ S then z j else x1 j) y :=
          Finset.sum_congr rfl (fun z _ => by rw [hmerge_eq x1 z])
        rw [heq_f, hmg]; ring
      have hPT_eq : P_T = fun x y => ∑ U ∈ (Sᶜ).powerset, anovaComp U Ybar x y := by
        ext x y
        have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) (Sᶜ)
          Ybar x y
        have hinter : (List.finRange d).toFinset ∩ Sᶜ = Sᶜ := by
          rw [List.toFinset_finRange, Finset.univ_inter]
        have heq_op : (fun j => if j ∈ Sᶜ then id else avgCoordOp (q := q) (d := d) j) =
            fun j => if j ∈ S then avgCoordOp j else id := by
          ext1 j; by_cases hj : j ∈ S <;>
            simp only [hj, Finset.mem_compl, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        rw [hinter] at h1
        dsimp [P_T]
        rw [← heq_op]
        exact h1.symm
      have hinner_pt : vecInnerQ Ybar P_T = vecNormSqQ P_T := by
        have hY_eq : Ybar = fun x y => ∑ U : Finset (Fin d), anovaComp U Ybar x y := by
          ext x y; exact (anova_sum_all Ybar x y).symm
        conv_lhs => rw [hY_eq, hPT_eq]
        rw [vecInnerQ_sum_left Finset.univ (fun U => anovaComp U Ybar)]
        have hsub : ∑ U : Finset (Fin d), vecInnerQ (anovaComp U Ybar)
            (fun x y => ∑ V ∈ (Sᶜ).powerset, anovaComp V Ybar x y) =
            ∑ U ∈ (Sᶜ).powerset, vecNormSqQ (anovaComp U Ybar) := by
          have hpt_u : ∀ U : Finset (Fin d), vecInnerQ (anovaComp U Ybar)
              (fun x y => ∑ V ∈ (Sᶜ).powerset, anovaComp V Ybar x y) =
              if U ∈ (Sᶜ).powerset then vecNormSqQ (anovaComp U Ybar) else 0 := by
            intro U
            rw [vecInnerQ_sum_right (Sᶜ).powerset (anovaComp U Ybar) (fun V => anovaComp V Ybar)]
            by_cases hU : U ∈ (Sᶜ).powerset
            · simp only [hU, ↓reduceIte]
              rw [Finset.sum_eq_single U]
              · rfl
              · intro V hV hne; exact anovaComp_orthog hq0 hne.symm Ybar Ybar
              · intro hk; exact (hk hU).elim
            · simp only [hU, ↓reduceIte]
              refine Finset.sum_eq_zero (fun V hV => ?_)
              have hne : U ≠ V := fun heq => hU (heq ▸ hV)
              exact anovaComp_orthog hq0 hne Ybar Ybar
          rw [Finset.sum_congr rfl (fun U _ => hpt_u U), Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsub]
        conv_rhs => rw [hPT_eq]
        exact (vecNormSqQ_sum_orthog (Sᶜ).powerset (fun V => anovaComp V Ybar)
          (fun V₁ _ V₂ _ hne => anovaComp_orthog hq0 hne Ybar Ybar)).symm
      rw [hlhs]
      have hreord2 : (∑ x1 : Fin d → Fin q, ∑ x2 : Fin d → Fin q, ∑ y : Fin q,
          Ybar x1 y * Ybar (merge S x2 x1) y) =
          (q : ℝ) ^ d * ∑ x1 : Fin d → Fin q, ∑ y : Fin q, Ybar x1 y * P_T x1 y := by
        have hin : ∀ x1 : Fin d → Fin q, (∑ x2 : Fin d → Fin q, ∑ y : Fin q,
            Ybar x1 y * Ybar (merge S x2 x1) y) =
            (q : ℝ) ^ d * ∑ y : Fin q, Ybar x1 y * P_T x1 y := fun x1 => by
          rw [Finset.sum_comm]
          simp_rw [hsum_x2 x1, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun x1 _ => hin x1), ← Finset.mul_sum]
      rw [hreord2, ← mul_assoc, ← hinner_pt]
      unfold vecInnerQ
      have hq_pow : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (q : ℝ) ^ d = (q : ℝ) ^ (-(d : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
        field [(pow_pos hq_posR d).ne']
      rw [hq_pow]
    have hPT_le : vecNormSqQ P_T ≤ 1 - W_S := by
      have hPT_eq : P_T = fun x y => ∑ U ∈ (Sᶜ).powerset, anovaComp U Ybar x y := by
        ext x y
        have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) (Sᶜ)
          Ybar x y
        have hinter : (List.finRange d).toFinset ∩ Sᶜ = Sᶜ := by
          rw [List.toFinset_finRange, Finset.univ_inter]
        have heq_op : (fun j => if j ∈ Sᶜ then id else avgCoordOp (q := q) (d := d) j) =
            fun j => if j ∈ S then avgCoordOp j else id := by
          ext1 j; by_cases hj : j ∈ S <;>
            simp only [hj, Finset.mem_compl, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        rw [hinter] at h1
        dsimp [P_T]
        rw [← heq_op]
        exact h1.symm
      have hPT_norm : vecNormSqQ P_T = ∑ U ∈ (Sᶜ).powerset, vecNormSqQ (anovaComp U Ybar) := by
        rw [hPT_eq]
        exact vecNormSqQ_sum_orthog (Sᶜ).powerset (fun V => anovaComp V Ybar)
          (fun V₁ _ V₂ _ hne => anovaComp_orthog hq0 hne Ybar Ybar)
      have hsub1 : (Sᶜ).powerset ⊆ Finset.univ := Finset.subset_univ _
      have hdisj : Disjoint (Sᶜ).powerset (S.image (fun i : Fin d => ({i} : Finset (Fin d)))) := by
        rw [Finset.disjoint_left]
        intro U hU1 hU2
        rcases Finset.mem_image.mp hU2 with ⟨i, hiS, rfl⟩
        have hic := Finset.mem_powerset.mp hU1 (Finset.mem_singleton_self i)
        exact (Finset.mem_compl.mp hic) hiS
      have hsum_sub : ∑ U ∈ (Sᶜ).powerset ∪ S.image (fun i : Fin d => ({i} : Finset (Fin d))),
          vecNormSqQ (anovaComp U Ybar) ≤
          ∑ U : Finset (Fin d), vecNormSqQ (anovaComp U Ybar) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => vecNormSqQ_nonneg _)
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h),
        ← hPT_norm, ← vecNormSqQ_anova_decomp hq0 Ybar] at hsum_sub
      have hY1 : vecNormSqQ Ybar ≤ 1 := by unfold e_seed at he_seed_nn; linarith
      linarith
    have hsplit_tot : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) +
        ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 = f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ p, wFull p * (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) +
          wFull p * (if f (z00 p.1) p.2.1 = f (z10 p.1) p.2.2.1 then (1 : ℝ) else 0) = wFull p :=
        fun p => by by_cases h : f (z00 p.1) p.2.1 = f (z10 p.1) p.2.2.1 <;> simp [h]
      rw [Finset.sum_congr rfl (fun p _ => hpt p), hwFull_prob.2]
    linarith
  -- Similarly `W_T ≤ Pr[f z00 s00 ≠ f z01 s01]` by replacing `S` with `Sᶜ`
  have hedge_T_dis : W_T ≤ ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) := by
    let P_S : (Fin d → Fin q) → Fin q → ℝ :=
      applyCoordList (fun j => if j ∈ Sᶜ then avgCoordOp j else id) (List.finRange d) Ybar
    have hmerge_compl : ∀ xx, z01 xx = merge Sᶜ xx.2 xx.1 := by
      intro xx; ext i; by_cases hi : i ∈ S <;> simp [z01, merge, hi]
    have heq_eq : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 = f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) =
        vecNormSqQ P_S := by
      have hss_eval : ∀ x1 x2 : Fin d → Fin q,
          ∑ ss : Ξ × Ξ × Ξ × Ξ,
            (ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2) *
              (if f x1 ss.1 = f x2 ss.2.2.1 then (1 : ℝ) else 0) =
          ∑ y : Fin q, Ybar x1 y * Ybar x2 y := by
        intro x1 x2
        simp_rw [Fintype.sum_prod_type]
        have hperm : ∀ s1 s3 : Ξ, (∑ s2 : Ξ, ∑ s4 : Ξ,
            (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4) *
              (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0)) =
            (ξLaw s1 * ξLaw s3) * (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0) := by
          intro s1 s3
          have hpt : ∀ s2 s4 : Ξ, (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4) *
              (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0) =
              ((ξLaw s1 * ξLaw s3) * (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0)) *
                (ξLaw s2 * ξLaw s4) := fun _ _ => by ring
          simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one]
        have hswap23 : ∀ s1 : Ξ, (∑ s2 : Ξ, ∑ s3 : Ξ, ∑ s4 : Ξ,
            (ξLaw s1 * ξLaw s2 * ξLaw s3 * ξLaw s4) *
              (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0)) =
            ∑ s3 : Ξ, (ξLaw s1 * ξLaw s3) * (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0) := by
          intro s1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s3 _ => hperm s1 s3)
        simp_rw [hswap23]
        dsimp [Ybar, Y]
        have hpt : ∀ s1 s3 : Ξ, (ξLaw s1 * ξLaw s3) *
            (if f x1 s1 = f x2 s3 then (1 : ℝ) else 0) =
            ∑ y : Fin q, (ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s3 * (if f x2 s3 = y then (1 : ℝ) else 0)) := by
          intro s1 s3
          by_cases h13 : f x1 s1 = f x2 s3
          · simp only [h13, ↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (f x2 s3)]
            · simp
            · intro y _ hy; simp [Ne.symm hy]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          · simp only [h13, ↓reduceIte, mul_zero]
            refine Finset.sum_eq_zero (fun y _ => ?_)
            by_cases hy1 : f x1 s1 = y
            · have hy3 : f x2 s3 ≠ y := fun h => h13 (hy1.trans h.symm)
              simp [hy1, hy3]
            · simp [hy1]
        rw [Finset.sum_congr rfl (fun s1 _ => Finset.sum_congr rfl (fun s3 _ => hpt s1 s3))]
        rw [Finset.sum_comm]
        have hswap : ∀ s3 : Ξ, (∑ s1 : Ξ, ∑ y : Fin q,
            (ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s3 * (if f x2 s3 = y then (1 : ℝ) else 0))) =
            ∑ y : Fin q, (∑ s1 : Ξ, ξLaw s1 * (if f x1 s1 = y then (1 : ℝ) else 0)) *
              (ξLaw s3 * (if f x2 s3 = y then (1 : ℝ) else 0)) := fun s3 => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => by rw [Finset.sum_mul])
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.mul_sum])
      have hlhs : (∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
          wFull p * (if f (z00 p.1) p.2.1 = f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0)) =
          (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * ∑ x1 : Fin d → Fin q, ∑ x2 : Fin d → Fin q,
            ∑ y : Fin q, Ybar x1 y * Ybar (merge Sᶜ x2 x1) y := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x2 _ => ?_)
        have hpt : ∀ ss : Ξ × Ξ × Ξ × Ξ,
            wFull ((x1, x2), ss) *
              (if f (z00 (x1, x2)) ss.1 = f (z01 (x1, x2)) ss.2.2.1 then (1 : ℝ) else 0) =
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
              ((ξLaw ss.1 * ξLaw ss.2.1 * ξLaw ss.2.2.1 * ξLaw ss.2.2.2) *
                (if f x1 ss.1 = f (merge Sᶜ x2 x1) ss.2.2.1 then (1 : ℝ) else 0)) := fun ss => by
          rw [hmerge_compl (x1, x2)]; dsimp [wFull, z00]; ring
        rw [Finset.sum_congr rfl (fun ss _ => hpt ss), ← Finset.mul_sum,
          hss_eval x1 (merge Sᶜ x2 x1)]
      have hmerge_eq : ∀ x1 x2 : Fin d → Fin q,
          merge Sᶜ x2 x1 = (fun j => if j ∈ List.finRange d ∧ j ∈ Sᶜ then x2 j else x1 j) := by
        intro x1 x2; ext j; simp only [merge, List.mem_finRange, true_and]
      have hsum_x2 : ∀ x1 : Fin d → Fin q, ∀ y : Fin q,
          ∑ x2 : Fin d → Fin q, Ybar x1 y * Ybar (merge Sᶜ x2 x1) y =
          (q : ℝ) ^ d * (Ybar x1 y * P_S x1 y) := by
        intro x1 y
        rw [← Finset.mul_sum]
        have hmg := sum_merge_eq_avgComplList hq0 (List.finRange d) (List.nodup_finRange d) (Sᶜ)
          Ybar x1 x1 y
        have heq_f : (∑ x2 : Fin d → Fin q, Ybar (merge Sᶜ x2 x1) y) =
            ∑ z : Fin d → Fin q,
              Ybar (fun j => if j ∈ List.finRange d ∧ j ∈ Sᶜ then z j else x1 j) y :=
          Finset.sum_congr rfl (fun z _ => by rw [hmerge_eq x1 z])
        rw [heq_f, hmg]; ring
      have hinner_pt : vecInnerQ Ybar P_S = vecNormSqQ P_S := by
        have hPS_eq : P_S = fun x y => ∑ U ∈ S.powerset, anovaComp U Ybar x y := by
          ext x y
          have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) S
            Ybar x y
          have hinter : (List.finRange d).toFinset ∩ S = S := by
            rw [List.toFinset_finRange, Finset.univ_inter]
          have heq_op : (fun j => if j ∈ S then id else avgCoordOp (q := q) (d := d) j) =
              fun j => if j ∈ Sᶜ then avgCoordOp j else id := by
            ext1 j; by_cases hj : j ∈ S <;>
              simp only [hj, Finset.mem_compl, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          rw [hinter] at h1
          dsimp [P_S]
          rw [← heq_op]
          exact h1.symm
        have hY_eq : Ybar = fun x y => ∑ U : Finset (Fin d), anovaComp U Ybar x y := by
          ext x y; exact (anova_sum_all Ybar x y).symm
        conv_lhs => rw [hY_eq, hPS_eq]
        rw [vecInnerQ_sum_left Finset.univ (fun U => anovaComp U Ybar)]
        have hsub : ∑ U : Finset (Fin d), vecInnerQ (anovaComp U Ybar)
            (fun x y => ∑ V ∈ S.powerset, anovaComp V Ybar x y) =
            ∑ U ∈ S.powerset, vecNormSqQ (anovaComp U Ybar) := by
          have hpt_u : ∀ U : Finset (Fin d), vecInnerQ (anovaComp U Ybar)
              (fun x y => ∑ V ∈ S.powerset, anovaComp V Ybar x y) =
              if U ∈ S.powerset then vecNormSqQ (anovaComp U Ybar) else 0 := by
            intro U
            rw [vecInnerQ_sum_right S.powerset (anovaComp U Ybar) (fun V => anovaComp V Ybar)]
            by_cases hU : U ∈ S.powerset
            · simp only [hU, ↓reduceIte]
              rw [Finset.sum_eq_single U]
              · rfl
              · intro V hV hne; exact anovaComp_orthog hq0 hne.symm Ybar Ybar
              · intro hk; exact (hk hU).elim
            · simp only [hU, ↓reduceIte]
              refine Finset.sum_eq_zero (fun V hV => ?_)
              have hne : U ≠ V := fun heq => hU (heq ▸ hV)
              exact anovaComp_orthog hq0 hne Ybar Ybar
          rw [Finset.sum_congr rfl (fun U _ => hpt_u U), Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsub]
        conv_rhs => rw [hPS_eq]
        exact (vecNormSqQ_sum_orthog S.powerset (fun V => anovaComp V Ybar)
          (fun V₁ _ V₂ _ hne => anovaComp_orthog hq0 hne Ybar Ybar)).symm
      rw [hlhs]
      have hreord2 : (∑ x1 : Fin d → Fin q, ∑ x2 : Fin d → Fin q, ∑ y : Fin q,
          Ybar x1 y * Ybar (merge Sᶜ x2 x1) y) =
          (q : ℝ) ^ d * ∑ x1 : Fin d → Fin q, ∑ y : Fin q, Ybar x1 y * P_S x1 y := by
        have hin : ∀ x1 : Fin d → Fin q, (∑ x2 : Fin d → Fin q, ∑ y : Fin q,
            Ybar x1 y * Ybar (merge Sᶜ x2 x1) y) =
            (q : ℝ) ^ d * ∑ y : Fin q, Ybar x1 y * P_S x1 y := fun x1 => by
          rw [Finset.sum_comm]
          simp_rw [hsum_x2 x1, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun x1 _ => hin x1), ← Finset.mul_sum]
      rw [hreord2, ← mul_assoc, ← hinner_pt]
      unfold vecInnerQ
      have hq_pow : (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (q : ℝ) ^ d = (q : ℝ) ^ (-(d : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hq_posR.ne', zpow_neg, zpow_natCast]
        field [(pow_pos hq_posR d).ne']
      rw [hq_pow]
    have hPS_le : vecNormSqQ P_S ≤ 1 - W_T := by
      have hPS_eq : P_S = fun x y => ∑ U ∈ S.powerset, anovaComp U Ybar x y := by
        ext x y
        have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) S
          Ybar x y
        have hinter : (List.finRange d).toFinset ∩ S = S := by
          rw [List.toFinset_finRange, Finset.univ_inter]
        have heq_op : (fun j => if j ∈ S then id else avgCoordOp (q := q) (d := d) j) =
            fun j => if j ∈ Sᶜ then avgCoordOp j else id := by
          ext1 j; by_cases hj : j ∈ S <;>
            simp only [hj, Finset.mem_compl, not_true_eq_false, not_false_eq_true, ↓reduceIte]
        rw [hinter] at h1
        dsimp [P_S]
        rw [← heq_op]
        exact h1.symm
      have hPS_norm : vecNormSqQ P_S = ∑ U ∈ S.powerset, vecNormSqQ (anovaComp U Ybar) := by
        rw [hPS_eq]
        exact vecNormSqQ_sum_orthog S.powerset (fun V => anovaComp V Ybar)
          (fun V₁ _ V₂ _ hne => anovaComp_orthog hq0 hne Ybar Ybar)
      have hdisj : Disjoint S.powerset (Sᶜ.image (fun i : Fin d => ({i} : Finset (Fin d)))) := by
        rw [Finset.disjoint_left]
        intro U hU1 hU2
        rcases Finset.mem_image.mp hU2 with ⟨i, hic, rfl⟩
        exact (Finset.mem_compl.mp hic) (Finset.mem_powerset.mp hU1 (Finset.mem_singleton_self i))
      have hsum_sub : ∑ U ∈ S.powerset ∪ Sᶜ.image (fun i : Fin d => ({i} : Finset (Fin d))),
          vecNormSqQ (anovaComp U Ybar) ≤
          ∑ U : Finset (Fin d), vecNormSqQ (anovaComp U Ybar) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => vecNormSqQ_nonneg _)
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h),
        ← hPS_norm, ← vecNormSqQ_anova_decomp hq0 Ybar] at hsum_sub
      have hY1 : vecNormSqQ Ybar ≤ 1 := by unfold e_seed at he_seed_nn; linarith
      linarith
    have hsplit_tot : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) +
        ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
        wFull p * (if f (z00 p.1) p.2.1 = f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ p, wFull p * (if f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) +
          wFull p * (if f (z00 p.1) p.2.1 = f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) = wFull p :=
        fun p => by by_cases h : f (z00 p.1) p.2.1 = f (z01 p.1) p.2.2.2.1 <;> simp [h]
      rw [Finset.sum_congr rfl (fun p _ => hpt p), hwFull_prob.2]
    linarith
  -- 3) Edge approximation failures `≤ 64 * e_0`
  have herr_edge_S : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z10 p.1) y) -
        (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) ≤
      64 * e_0 :=
    rect_edge_err_bound Y L e_0 wFull hwFull_prob.1 z00 z10 (fun ss => ss.1) (fun ss => ss.2.1)
      hc00 hc10
  have herr_edge_T : ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ),
      wFull p * (if 1 / 16 ≤ ∑ y : Fin q, ((L (z00 p.1) y - L (z01 p.1) y) -
        (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) ≤
      64 * e_0 :=
    rect_edge_err_bound Y L e_0 wFull hwFull_prob.1 z00 z01 (fun ss => ss.1)
      (fun ss => ss.2.2.1) hc00 hc01
  -- 4) Events on `L`: `‖L00 - L10‖^2 > 1/4` and `‖L00 - L01‖^2 > 1/4`
  let pL_S : ℝ := ∑ xx : (Fin d → Fin q) × (Fin d → Fin q),
    (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
      (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0)
  let pL_T : ℝ := ∑ xx : (Fin d → Fin q) × (Fin d → Fin q),
    (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
      (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)
  have hLS_low : W_S - 64 * e_0 ≤ pL_S :=
    rect_edge_line_bound ξLaw hξ f Y (fun _ _ _ => rfl) L e_0 W_S wFull (fun _ => rfl)
      hwFull_prob.1 z00 z10 (fun ss => ss.1) (fun ss => ss.2.1) hedge_S_dis herr_edge_S
  have hLT_low : W_T - 64 * e_0 ≤ pL_T :=
    rect_edge_line_bound ξLaw hξ f Y (fun _ _ _ => rfl) L e_0 W_T wFull (fun _ => rfl)
      hwFull_prob.1 z00 z01 (fun ss => ss.1) (fun ss => ss.2.2.1) hedge_T_dis herr_edge_T
  -- 5) Independence of `L_S` and `L_T` via `splitCoordEquiv`
  have hindep_L : pL_S * pL_T =
      ∑ xx : (Fin d → Fin q) × (Fin d → Fin q), (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        ((if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
         (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)) :=
    rect_indep_L hq0 S μ hη_props.2.2.2.2.2.1 g_coord
      (fun i _ _ h y => g_coord_depends_only_on_i hq0 i Ybar h y)
  -- 6) Bound `pL_S * pL_T ≤ 144 * e_0`
  have hpL_prod : pL_S * pL_T ≤ 144 * e_0 := by
    have hjoint_le : ∑ xx : (Fin d → Fin q) × (Fin d → Fin q), (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
        ((if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
         (if 1 / 4 < ∑ y : Fin q, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)) ≤
        (∑ p, wFull p * (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
          f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0)) +
        (∑ p, wFull p * (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
          (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 then (1 : ℝ) else 0)) +
        (∑ p, wFull p * (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
          (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 then (1 : ℝ) else 0)) := by
      have hlhs_full : (∑ xx : (Fin d → Fin q) × (Fin d → Fin q), (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
          ((if 1 / 4 < ∑ y, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
           (if 1 / 4 < ∑ y, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0))) =
          ∑ p : ((Fin d → Fin q) × (Fin d → Fin q)) × (Ξ × Ξ × Ξ × Ξ), wFull p *
            ((if 1 / 4 < ∑ y, (L (z00 p.1) y - L (z10 p.1) y) ^ 2 then (1 : ℝ) else 0) *
             (if 1 / 4 < ∑ y, (L (z00 p.1) y - L (z01 p.1) y) ^ 2 then (1 : ℝ) else 0)) := by
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun xx _ => ?_)
        have hss : (∑ ss : Ξ × Ξ × Ξ × Ξ, wFull (xx, ss) *
            ((if 1 / 4 < ∑ y, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
             (if 1 / 4 < ∑ y, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0))) =
            (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) *
              ((if 1 / 4 < ∑ y, (L (z00 xx) y - L (z10 xx) y) ^ 2 then (1 : ℝ) else 0) *
               (if 1 / 4 < ∑ y, (L (z00 xx) y - L (z01 xx) y) ^ 2 then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_mul]
          simp_rw [Fintype.sum_prod_type]
          have h1 : ∑ s1 : Ξ, ∑ s2 : Ξ, ∑ s3 : Ξ, ∑ s4 : Ξ, wFull (xx, (s1, s2, s3, s4)) =
              (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) := by
            have hpt : ∀ s1 s2 s3 s4 : Ξ, wFull (xx, (s1, s2, s3, s4)) =
                (q : ℝ) ^ (-(d : ℤ) - (d : ℤ)) * (ξLaw s1 * (ξLaw s2 * (ξLaw s3 * ξLaw s4))) :=
              fun _ _ _ _ => by dsimp [wFull]; ring
            simp_rw [hpt, ← Finset.mul_sum, hξ.2, mul_one]
          rw [h1]
        exact hss.symm
      rw [hlhs_full, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      simp_rw [← mul_add]
      refine Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left ?_ (hwFull_prob.1 p))
      by_cases hS_big : 1 / 4 < ∑ y : Fin q, (L (z00 p.1) y - L (z10 p.1) y) ^ 2
      · by_cases hT_big : 1 / 4 < ∑ y : Fin q, (L (z00 p.1) y - L (z01 p.1) y) ^ 2
        · simp only [hS_big, hT_big, ↓reduceIte, mul_one]
          by_cases heS : 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
              (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2
          · simp only [heS, ↓reduceIte]
            have hnn1 : 0 ≤ (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
                f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            have hnn2 : 0 ≤ (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
                (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            linarith
          · by_cases heT : 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
                (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2
            · simp only [heT, ↓reduceIte]
              have hnn1 : 0 ≤ (if f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 ∧
                  f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              have hnn2 : 0 ≤ (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
                  (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              linarith
            · have hne_S : f (z00 p.1) p.2.1 ≠ f (z10 p.1) p.2.2.1 := by
                intro heq
                have hL_le : ∑ y, (L (z00 p.1) y - L (z10 p.1) y) ^ 2 =
                    ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
                      (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 := by
                  refine Finset.sum_congr rfl (fun y _ => by
                    dsimp [Y]; rw [heq, sub_self, sub_zero])
                linarith [lt_of_not_ge heS]
              have hne_T : f (z00 p.1) p.2.1 ≠ f (z01 p.1) p.2.2.2.1 := by
                intro heq
                have hL_le : ∑ y, (L (z00 p.1) y - L (z01 p.1) y) ^ 2 =
                    ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
                      (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 := by
                  refine Finset.sum_congr rfl (fun y _ => by
                    dsimp [Y]; rw [heq, sub_self, sub_zero])
                linarith [lt_of_not_ge heT]
              simp only [eq_true hne_S, eq_true hne_T, and_self, ↓reduceIte]
              have hnn1 : 0 ≤ (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z10 p.1) y) -
                  (Y (z00 p.1) p.2.1 y - Y (z10 p.1) p.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              have hnn2 : 0 ≤ (if 1 / 16 ≤ ∑ y, ((L (z00 p.1) y - L (z01 p.1) y) -
                  (Y (z00 p.1) p.2.1 y - Y (z01 p.1) p.2.2.2.1 y)) ^ 2 then (1 : ℝ) else 0) := by
                split_ifs <;> norm_num
              linarith
        · simp only [eq_false hT_big, ↓reduceIte, mul_zero]
          exact add_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
            (by split_ifs <;> norm_num)
      · simp only [eq_false hS_big, ↓reduceIte, zero_mul]
        exact add_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (by split_ifs <;> norm_num)
    linarith [hindep_L, hjoint_le, h16, herr_edge_S, herr_edge_T]
  by_cases hbigS : W_S ≤ 64 * e_0
  · calc
      W_S * W_T ≤ (64 * e_0) * 1 := mul_le_mul hbigS hW_T_le1 hW_T_nn (by positivity)
      _ ≤ 272 * e_0 := by linarith
  · by_cases hbigT : W_T ≤ 64 * e_0
    · calc
        W_S * W_T ≤ 1 * (64 * e_0) := mul_le_mul hW_S_le1 hbigT hW_T_nn (by positivity)
        _ ≤ 272 * e_0 := by linarith
    · have hS64 : 0 ≤ W_S - 64 * e_0 := sub_nonneg.mpr (le_of_not_ge hbigS)
      have hT64 : 0 ≤ W_T - 64 * e_0 := sub_nonneg.mpr (le_of_not_ge hbigT)
      have hm := mul_le_mul hLS_low hLT_low hT64 (by linarith)
      have hprod : (W_S - 64 * e_0) * (W_T - 64 * e_0) ≤ 144 * e_0 := le_trans hm hpL_prod
      exact rect_arith_bound hW_tot_le1 he0_nn hprod

private lemma subset_split_pair_count {d : ℕ} (i j : Fin d) (hne : i ≠ j) :
    4 * (Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S)).card = 2 ^ d := by
  let A00 := Finset.univ.filter (fun S : Finset (Fin d) => i ∉ S ∧ j ∉ S)
  let A10 := Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S)
  let A01 := Finset.univ.filter (fun S : Finset (Fin d) => i ∉ S ∧ j ∈ S)
  let A11 := Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∈ S)
  have h10_00 : A00.card = A10.card := Finset.card_nbij' (fun S => insert i S) (fun S => S.erase i)
    (fun S hS => by
      simp only [A00, A10, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.mem_insert_self i S, fun hj => hS.2 (Finset.mem_insert.mp hj |>.resolve_left
        hne.symm)⟩)
    (fun S hS => by
      simp only [A10, A00, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.notMem_erase i S, fun hj => hS.2 (Finset.mem_of_mem_erase hj)⟩)
    (fun S hS => by
      simp only [A00, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.erase_insert hS.1)
    (fun S hS => by
      simp only [A10, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.insert_erase hS.1)
  have h10_01 : A01.card = A10.card := Finset.card_nbij'
    (fun S => insert i (S.erase j)) (fun S => insert j (S.erase i))
    (fun S hS => by
      simp only [A01, A10, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.mem_insert_self i _, fun hj => by
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hne rfl
        · exact Finset.notMem_erase j S hj'⟩)
    (fun S hS => by
      simp only [A10, A01, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨fun hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hne rfl
        · exact Finset.notMem_erase i S hi', Finset.mem_insert_self j _⟩)
    (fun S hS => by
      simp only [A01, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      ext k
      by_cases hk1 : k = i <;> by_cases hk2 : k = j
      · subst hk1; exact (hne hk2).elim
      · subst hk1; simp [hS.1, hne]
      · subst hk2; simp [hS.2]
      · simp [hk1, hk2])
    (fun S hS => by
      simp only [A10, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      ext k
      by_cases hk1 : k = i <;> by_cases hk2 : k = j
      · subst hk1; exact (hne hk2).elim
      · subst hk1; simp [hS.1]
      · subst hk2; simp [hS.2, Ne.symm hne]
      · simp [hk1, hk2])
  have h10_11 : A11.card = A10.card := Finset.card_nbij' (fun S => S.erase j) (fun S => insert j S)
    (fun S hS => by
      simp only [A11, A10, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.mem_erase.mpr ⟨hne, hS.1⟩, Finset.notMem_erase j S⟩)
    (fun S hS => by
      simp only [A10, A11, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨Finset.mem_insert_of_mem hS.1, Finset.mem_insert_self j S⟩)
    (fun S hS => by
      simp only [A11, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.insert_erase hS.2)
    (fun S hS => by
      simp only [A10, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.erase_insert hS.2)
  have hu : (Finset.univ : Finset (Finset (Fin d))) = (A00 ∪ A10) ∪ (A01 ∪ A11) := by
    ext S
    simp only [A00, A10, A01, A11, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> tauto
  have hd01 : Disjoint A00 A10 := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hd23 : Disjoint A01 A11 := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hdL : Disjoint (A00 ∪ A10) (A01 ∪ A11) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have hj1 : j ∉ S := by
      rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).2.2
    have hj2 : j ∈ S := by
      rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).2.2
    exact hj1 hj2
  have hcard_u : (Finset.univ : Finset (Finset (Fin d))).card = 2 ^ d := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [hu, Finset.card_union_of_disjoint hdL, Finset.card_union_of_disjoint hd01,
    Finset.card_union_of_disjoint hd23, h10_00, h10_01, h10_11] at hcard_u
  omega

/-- Dimension-free §5.1 ANOVA Coloring Lemma (`C_d = 10^5 q^2`). -/
theorem coloring_lemma_5_1 {q d : ℕ} (hq : 32 ≤ q) (hd : 1 ≤ d)
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    (ξLaw : Ξ → ℝ) (hξ : IsProbDist ξLaw)
    (f : (Fin d → Fin q) → Ξ → Fin q) :
    let lam : ℝ := 1 / ((q : ℝ) - 1)
    let η : ℝ := ∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s1 : Ξ, ∑ s2 : Ξ,
      (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i = x i then 0 else lam) *
        ξLaw s1 * ξLaw s2 * (if f x s1 = f x' s2 then (1 : ℝ) else 0)
    ∃ (i : Fin d) (σ : Equiv.Perm (Fin q)),
      ∑ x : Fin d → Fin q, ∑ s : Ξ,
        (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * (if f x s ≠ σ (x i) then (1 : ℝ) else 0) ≤
      (100000 * (q : ℝ) ^ 2) * η := by
  intro lam η
  have hq0 : 0 < q := by omega
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  have hq_ge32 : (32 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; exact div_nonneg zero_le_one (by linarith)
  have hη_nn : 0 ≤ η := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun s1 _ => Finset.sum_nonneg (fun s2 _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg (fun _ _ => by split_ifs <;> positivity))) (hξ.1 s1)) (hξ.1 s2))
        (by split_ifs <;> norm_num)))))
  by_cases hbig : 1 ≤ (100000 * (q : ℝ) ^ 2) * η
  · let i0 : Fin d := ⟨0, hd⟩
    refine ⟨i0, Equiv.refl (Fin q), le_trans ?_ hbig⟩
    have hpt : ∀ x : Fin d → Fin q, ∀ s : Ξ,
        (q : ℝ) ^ (-(d : ℤ)) * ξLaw s *
          (if f x s ≠ (Equiv.refl (Fin q)) (x i0) then (1 : ℝ) else 0) ≤
        (q : ℝ) ^ (-(d : ℤ)) * ξLaw s := fun x s => by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hξ.1 s))
      split_ifs <;> norm_num
    calc
      ∑ x : Fin d → Fin q, ∑ s : Ξ,
          (q : ℝ) ^ (-(d : ℤ)) * ξLaw s *
            (if f x s ≠ (Equiv.refl (Fin q)) (x i0) then (1 : ℝ) else 0) ≤
          ∑ x : Fin d → Fin q, ∑ s : Ξ, (q : ℝ) ^ (-(d : ℤ)) * ξLaw s :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun s _ => hpt x s))
      _ = 1 := by
        simp_rw [← Finset.mul_sum, hξ.2, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_pos hq_posR d).ne']
  · have hη_lt : (100000 * (q : ℝ) ^ 2) * η < 1 := lt_of_not_ge hbig
    have hη_props := eta_ge_mu_and_e0 hq ξLaw hξ f
    dsimp only at hη_props
    let Y : (Fin d → Fin q) → Ξ → Fin q → ℝ := fun x s y => if f x s = y then 1 else 0
    let Ybar : (Fin d → Fin q) → Fin q → ℝ := fun x y => ∑ s : Ξ, ξLaw s * Y x s y
    let μ : (Fin d → Fin q) → Fin q → ℝ := anovaComp ∅ Ybar
    let g_coord : Fin d → (Fin d → Fin q) → Fin q → ℝ := fun i => anovaComp {i} Ybar
    let e_seed : ℝ := 1 - vecNormSqQ Ybar
    let res : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card),
      vecNormSqQ (anovaComp S Ybar)
    let e_0 : ℝ := res + e_seed
    let Uq : (Fin d → Fin q) → Fin q → ℝ := fun _ _ => 1 / (q : ℝ)
    let W : Fin d → ℝ := fun i => vecNormSqQ (g_coord i)
    let Wtot : ℝ := ∑ i : Fin d, W i
    have he0_nn : 0 ≤ e_0 := hη_props.2.2.1
    have he0_le : e_0 ≤ 2 * (q : ℝ) * η := hη_props.2.2.2.2.2.2.2
    have he0_small : e_0 < 1 / (50000 * (q : ℝ)) := by
      have h1 : 2 * (q : ℝ) * η < 2 * (q : ℝ) * (1 / (100000 * (q : ℝ) ^ 2)) := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        rw [lt_div_iff₀ (by positivity), mul_comm]; exact hη_lt
      have h2 : 2 * (q : ℝ) * (1 / (100000 * (q : ℝ) ^ 2)) = 1 / (50000 * (q : ℝ)) := by
        field [hq_posR.ne']
      linarith
    have hμ_diff_le : vecNormSqQ (fun x y => μ x y - Uq x y) < 1 / (100000 * (q : ℝ) ^ 2) := by
      have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
      have hlam_pos : 0 < lam := by
        dsimp [lam]; exact one_div_pos.mpr (by linarith)
      have hlam_diff_nn : 0 ≤ lam - lam ^ 3 := by
        have hlam_lt1 : lam < 1 := by
          dsimp [lam]; rw [div_lt_one (by linarith)]
          exact_mod_cast (by omega : 2 < q)
        have hsq_le1 : lam ^ 2 ≤ 1 := by nlinarith
        have hsq : lam ^ 3 ≤ lam := by nlinarith [hsq_le1]
        linarith
      have hmain := hη_props.2.2.2.2.2.2.1
      change (1 + lam) * vecNormSqQ (fun x y => μ x y - Uq x y) +
        (lam - lam ^ 3) * e_0 ≤ η at hmain
      have h1 : vecNormSqQ (fun x y => μ x y - Uq x y) ≤
          (1 + lam) * vecNormSqQ (fun x y => μ x y - Uq x y) := by
        have hnn := vecNormSqQ_nonneg (fun x y => μ x y - Uq x y)
        linarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 1 + lam) hnn]
      have h2 : vecNormSqQ (fun x y => μ x y - Uq x y) ≤ η := by
        linarith [hmain, h1, mul_nonneg hlam_diff_nn he0_nn]
      have h3 : η < 1 / (100000 * (q : ℝ) ^ 2) := by
        rw [lt_div_iff₀ (by positivity), mul_comm]; exact hη_lt
      linarith
    -- Prove `Wtot > 3/4`
    have hWtot_gt : 3 / 4 < Wtot := by
      have hsplit_norm : vecNormSqQ Ybar = vecNormSqQ μ + Wtot + res := by
        rw [vecNormSqQ_anova_decomp hq0 Ybar]
        let U0 : Finset (Finset (Fin d)) := {∅}
        let U1 : Finset (Finset (Fin d)) :=
          Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
        let U2 : Finset (Finset (Fin d)) :=
          Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card)
        have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = U0 ∪ (U1 ∪ U2) := by
          ext U
          simp only [U0, U1, U2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_filter, true_and, true_iff]
          by_cases h0 : U.card = 0
          · left; exact Finset.card_eq_zero.mp h0
          · by_cases h1 : U.card = 1
            · right; left; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; exact ⟨i, hi.symm⟩
            · right; right; omega
        have hd0 : Disjoint U0 (U1 ∪ U2) := by
          rw [Finset.disjoint_left]; intro U h0 h12
          rw [Finset.mem_singleton.mp h0] at h12
          simp only [U1, U2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at h12
          rcases h12 with ⟨i, hi⟩ | hc
          · exact Finset.singleton_ne_empty i hi
          · rw [Finset.card_empty] at hc; omega
        have hd12 : Disjoint U1 U2 := by
          rw [Finset.disjoint_left]; intro U h1 h2
          rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
          have hc := (Finset.mem_filter.mp h2).2
          rw [Finset.card_singleton] at hc; omega
        rw [hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
        have hs0 : ∑ U ∈ U0, vecNormSqQ (anovaComp U Ybar) = vecNormSqQ μ := by simp [U0, μ]
        have hs1 : ∑ U ∈ U1, vecNormSqQ (anovaComp U Ybar) = Wtot := by
          dsimp [U1, Wtot, W]
          rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h)]
        rw [hs0, hs1, add_assoc]
      have hμ_norm : vecNormSqQ μ = 1 / (q : ℝ) + vecNormSqQ (fun x y => μ x y - Uq x y) := by
        have horth : vecInnerQ Uq (fun x y => μ x y - Uq x y) = 0 := by
          unfold vecInnerQ
          have hpt : ∀ x : Fin d → Fin q, ∑ y : Fin q, Uq x y * (μ x y - Uq x y) = 0 := fun x => by
            dsimp [Uq]
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hη_props.2.2.2.2.1 x,
              Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field [hq_posR.ne']
          simp_rw [hpt, Finset.sum_const_zero, mul_zero]
        have hUq_norm : vecNormSqQ Uq = 1 / (q : ℝ) := by
          unfold vecNormSqQ vecInnerQ Uq
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
            push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
          calc
            (q : ℝ) ^ (-(d : ℤ)) * (((q ^ d : ℕ) : ℝ) * ((q : ℝ) * (1 / (q : ℝ) * (1 / (q : ℝ))))) =
                ((q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ)) *
                  ((q : ℝ) * (1 / (q : ℝ) * (1 / (q : ℝ)))) := by ring
            _ = 1 * (1 / (q : ℝ)) := by rw [hq_pow]; field [hq_posR.ne']
            _ = 1 / (q : ℝ) := one_mul _
        have hsplit_mu : μ = fun x y => Uq x y + (μ x y - Uq x y) := by ext x y; ring
        unfold vecNormSqQ at hUq_norm ⊢
        conv_lhs => rw [hsplit_mu]
        rw [vecInnerQ_add_left, vecInnerQ_add_right, vecInnerQ_add_right, horth,
          vecInnerQ_symm (fun x y => μ x y - Uq x y) Uq, horth, hUq_norm]
        ring
      have h1q : 1 / (q : ℝ) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ hq_posR (by norm_num)]; linarith
      have hsmall1 : 1 / (100000 * (q : ℝ) ^ 2) ≤ 1 / (100000 * 32 ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hq_ge32]
      have hsmall2 : 1 / (50000 * (q : ℝ)) ≤ 1 / (50000 * 32) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hW_eq : Wtot = 1 - 1 / (q : ℝ) - vecNormSqQ (fun x y => μ x y - Uq x y) - e_0 := by
        unfold e_0 e_seed at *
        linarith [hsplit_norm, hμ_norm]
      linarith
    -- Random subset split: `Wtot - W iStar ≤ 1500 * e_0`
    obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty hd) W
    have hW_max : ∀ i : Fin d, W i ≤ W iStar := fun i => by
      rw [hiStar]; exact Finset.le_sup' W (Finset.mem_univ i)
    have hsplit_var : Wtot - W iStar ≤ 1500 * e_0 := by
      have hsum_subsets : ∑ S : Finset (Fin d), (∑ i ∈ S, W i) * (∑ j ∈ Sᶜ, W j) =
          ((2 ^ d : ℕ) : ℝ) / 4 * (Wtot ^ 2 - ∑ i : Fin d, W i ^ 2) := by
        have hlhs : ∑ S : Finset (Fin d), (∑ i ∈ S, W i) * (∑ j ∈ Sᶜ, W j) =
            ∑ i : Fin d, ∑ j : Fin d, (W i * W j) *
              ((Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S)).card : ℝ) := by
          have hpt : ∀ S : Finset (Fin d), (∑ i ∈ S, W i) * (∑ j ∈ Sᶜ, W j) =
              ∑ i : Fin d, ∑ j : Fin d,
                if i ∈ S ∧ j ∉ S then W i * W j else 0 := fun S => by
            have hS_sum : ∑ i ∈ S, W i = ∑ i : Fin d, if i ∈ S then W i else 0 := by
              symm; rw [Finset.sum_ite_mem, Finset.univ_inter]
            have hSc_sum : ∑ j ∈ Sᶜ, W j = ∑ j : Fin d, if j ∉ S then W j else 0 := by
              rw [← Finset.univ_inter (Sᶜ), ← Finset.sum_ite_mem]
              refine Finset.sum_congr rfl (fun j _ => by simp only [Finset.mem_compl])
            rw [hS_sum, hSc_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by
                by_cases h1 : i ∈ S <;> by_cases h2 : j ∉ S <;>
                  simp only [h1, h2, and_self, and_true, and_false, not_true_eq_false,
                    not_false_eq_true, ↓reduceIte, mul_zero, zero_mul]))
          rw [Finset.sum_congr rfl (fun S _ => hpt S), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => by
            have hmem : ∀ S : Finset (Fin d), (if i ∈ S ∧ j ∉ S then W i * W j else 0) =
                if S ∈ Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S) then
                  W i * W j else 0 := fun S => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Finset.sum_congr rfl (fun S _ => hmem S), Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, mul_comm])
        have hdiag_split : ∑ i : Fin d, ∑ j : Fin d, (W i * W j) *
            ((Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ j ∉ S)).card : ℝ) =
            ((2 ^ d : ℕ) : ℝ) / 4 * (∑ i : Fin d, ∑ j : Fin d,
              if i = j then 0 else W i * W j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases heq : i = j
          · subst heq
            have h0 : (Finset.univ.filter (fun S : Finset (Fin d) => i ∈ S ∧ i ∉ S)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro S _ hc
              exact hc.2 hc.1
            simp [h0]
          · simp only [heq, ↓reduceIte]
            have hc : (4 : ℝ) * ((Finset.univ.filter (fun S : Finset (Fin d) =>
                i ∈ S ∧ j ∉ S)).card : ℝ) = ((2 ^ d : ℕ) : ℝ) := by
              exact_mod_cast subset_split_pair_count i j heq
            have hc' : ((Finset.univ.filter (fun S : Finset (Fin d) =>
                i ∈ S ∧ j ∉ S)).card : ℝ) = ((2 ^ d : ℕ) : ℝ) / 4 := by linarith
            rw [hc', mul_comm]
        have hoff_eq : (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else W i * W j) =
            Wtot ^ 2 - ∑ i : Fin d, W i ^ 2 := by
          have htot : Wtot ^ 2 = ∑ i : Fin d, ∑ j : Fin d, W i * W j := by
            unfold Wtot; rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
          have hdiag : ∑ i : Fin d, W i ^ 2 = ∑ i : Fin d, ∑ j : Fin d,
              if i = j then W i * W j else 0 := by
            refine Finset.sum_congr rfl (fun i _ => by
              rw [Finset.sum_eq_single i]
              · simp [sq]
              · intro j _ hne; simp [Ne.symm hne]
              · intro hk; exact (hk (Finset.mem_univ _)).elim)
          rw [htot, hdiag, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun j _ => by by_cases h : i = j <;> simp [h]))
        rw [hlhs, hdiag_split, hoff_eq]
      have hrect_all : ∑ S : Finset (Fin d), (∑ i ∈ S, W i) * (∑ j ∈ Sᶜ, W j) ≤
          ((2 ^ d : ℕ) : ℝ) * (272 * e_0) := by
        calc
          ∑ S : Finset (Fin d), (∑ i ∈ S, W i) * (∑ j ∈ Sᶜ, W j) ≤
              ∑ _S : Finset (Fin d), (272 * e_0) :=
            Finset.sum_le_sum (fun S _ => rect_WS_WT_le_272 hq ξLaw hξ f S)
          _ = ((2 ^ d : ℕ) : ℝ) * (272 * e_0) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset,
              Fintype.card_fin, nsmul_eq_mul]
      have h2d_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := by positivity
      have hW_diff : Wtot ^ 2 - ∑ i : Fin d, W i ^ 2 ≤ 1088 * e_0 := by
        rw [hsum_subsets] at hrect_all
        have heq4 : ((2 ^ d : ℕ) : ℝ) * (Wtot ^ 2 - ∑ i : Fin d, W i ^ 2) =
            4 * (((2 ^ d : ℕ) : ℝ) / 4 * (Wtot ^ 2 - ∑ i : Fin d, W i ^ 2)) := by ring
        have hmul4 : ((2 ^ d : ℕ) : ℝ) * (Wtot ^ 2 - ∑ i : Fin d, W i ^ 2) ≤
            ((2 ^ d : ℕ) : ℝ) * (1088 * e_0) := by linarith
        exact le_of_mul_le_mul_left hmul4 h2d_pos
      have hsum_sq_le : ∑ i : Fin d, W i ^ 2 ≤ Wtot * W iStar := by
        calc
          ∑ i : Fin d, W i ^ 2 ≤ ∑ i : Fin d, W i * W iStar :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hW_max i)
              (vecNormSqQ_nonneg _))
          _ = Wtot * W iStar := by rw [← Finset.sum_mul]
      have hexp : Wtot * (Wtot - W iStar) = Wtot ^ 2 - Wtot * W iStar := by ring
      have hmul_le : Wtot * (Wtot - W iStar) ≤ 1088 * e_0 := by linarith
      have hW_diff_nn : 0 ≤ Wtot - W iStar := by
        have hle := Finset.single_le_sum (fun i _ => vecNormSqQ_nonneg (g_coord i))
          (Finset.mem_univ iStar)
        linarith
      have h34 : (3 / 4 : ℝ) * (Wtot - W iStar) ≤ Wtot * (Wtot - W iStar) :=
        mul_le_mul_of_nonneg_right hWtot_gt.le hW_diff_nn
      linarith
    -- Modal predictor from coordinate `iStar`
    let P_iStar : (Fin d → Fin q) → Fin q → ℝ := fun x y => μ x y + g_coord iStar x y
    have hPi_eq : P_iStar = applyCoordList
        (fun j => if j ∈ ({iStar} : Finset (Fin d)) then id else avgCoordOp j)
        (List.finRange d) Ybar := by
      ext x y
      have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) {iStar}
        Ybar x y
      have hinter : (List.finRange d).toFinset ∩ {iStar} = ({iStar} : Finset (Fin d)) := by
        rw [List.toFinset_finRange, Finset.univ_inter]
      rw [hinter] at h1
      have hpow_1 : ({iStar} : Finset (Fin d)).powerset = {∅, {iStar}} := by
        ext U
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
          Finset.subset_singleton_iff]
      rw [hpow_1, Finset.sum_pair (Finset.singleton_ne_empty iStar).symm] at h1
      exact h1
    have hPi_nn : ∀ x y, 0 ≤ P_iStar x y := by
      rw [hPi_eq]
      have hgen : ∀ (l : List (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
          (∀ x' y', 0 ≤ φ x' y') → ∀ x' y',
            0 ≤ applyCoordList (fun j => if j ∈ ({iStar} : Finset (Fin d)) then id
              else avgCoordOp j) l φ x' y' := by
        intro l
        induction l with
        | nil => intro φ h x' y'; exact h x' y'
        | cons j l ih =>
            intro φ h x' y'
            dsimp only [applyCoordList]
            by_cases hj : j ∈ ({iStar} : Finset (Fin d))
            · simp only [hj, ↓reduceIte, id_eq]; exact ih φ h x' y'
            · simp only [hj, ↓reduceIte]; unfold avgCoordOp
              exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => ih φ h _ y'))
      exact hgen (List.finRange d) Ybar (fun x y => Finset.sum_nonneg (fun s _ =>
        mul_nonneg (hξ.1 s) (by dsimp [Y]; split_ifs <;> norm_num)))
    have hPi_sum1 : ∀ x, ∑ y : Fin q, P_iStar x y = 1 := by
      rw [hPi_eq]
      have hYbar_sum : ∀ x, ∑ y : Fin q, Ybar x y = 1 := fun x => by
        dsimp [Ybar, Y]; rw [Finset.sum_comm]
        have hpt : ∀ s : Ξ, ∑ y : Fin q, ξLaw s * (if f x s = y then (1 : ℝ) else 0) =
            ξLaw s := fun s => by
          rw [Finset.sum_eq_single (f x s)]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun s _ => hpt s), hξ.2]
      have hgen : ∀ (l : List (Fin d)) (φ : (Fin d → Fin q) → Fin q → ℝ),
          (∀ x', ∑ y : Fin q, φ x' y = 1) → ∀ x', ∑ y : Fin q,
            applyCoordList (fun j => if j ∈ ({iStar} : Finset (Fin d)) then id
              else avgCoordOp j) l φ x' y = 1 := by
        intro l
        induction l with
        | nil => intro φ h x'; exact h x'
        | cons j l ih =>
            intro φ h x'
            dsimp only [applyCoordList]
            by_cases hj : j ∈ ({iStar} : Finset (Fin d))
            · simp only [hj, ↓reduceIte, id_eq]; exact ih φ h x'
            · simp only [hj, ↓reduceIte]; unfold avgCoordOp
              rw [← Finset.mul_sum, Finset.sum_comm]
              have hpt : ∀ a : Fin q, ∑ y : Fin q,
                  applyCoordList (fun k => if k ∈ ({iStar} : Finset (Fin d)) then id
                    else avgCoordOp k) l φ (Function.update x' j a) y = 1 := fun a => ih φ h _
              rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul]
              field [hq_posR.ne']
      exact hgen (List.finRange d) Ybar hYbar_sum
    let v : Fin q → Fin q → ℝ := fun a y => P_iStar (fun _ => a) y
    have hv_dep : ∀ x y, P_iStar x y = v (x iStar) y := fun x y => by
      dsimp [v, P_iStar]
      rw [hη_props.2.2.2.2.2.1 x (fun _ => x iStar) y,
        g_coord_depends_only_on_i hq0 iStar Ybar rfl y]
    let τ : Fin q → Fin q := fun a =>
      (Finset.exists_mem_eq_sup' (fin_univ_nonempty hq0) (v a)).choose
    have hτ_max : ∀ a y, v a y ≤ v a (τ a) := fun a y => by
      have hs := (Finset.exists_mem_eq_sup' (fin_univ_nonempty hq0) (v a)).choose_spec.2
      change Finset.univ.sup' (fin_univ_nonempty hq0) (v a) = v a (τ a) at hs
      rw [← hs]
      exact Finset.le_sup' (v a) (Finset.mem_univ y)
    have herr_τ : ∑ x : Fin d → Fin q, ∑ s : Ξ,
        (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * (if f x s ≠ τ (x iStar) then (1 : ℝ) else 0) ≤
        1501 * e_0 := by
      have h1 : ∑ x : Fin d → Fin q, ∑ s : Ξ,
          (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * (if f x s ≠ τ (x iStar) then (1 : ℝ) else 0) =
          1 - (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, Ybar x (τ (x iStar)) := by
        have htot : ∀ x : Fin d → Fin q, ∑ s : Ξ,
            (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * (if f x s ≠ τ (x iStar) then (1 : ℝ) else 0) =
            (q : ℝ) ^ (-(d : ℤ)) * (1 - Ybar x (τ (x iStar))) := fun x => by
          have hpt : ∀ s : Ξ, (q : ℝ) ^ (-(d : ℤ)) * ξLaw s *
              (if f x s ≠ τ (x iStar) then (1 : ℝ) else 0) =
              (q : ℝ) ^ (-(d : ℤ)) * (ξLaw s - ξLaw s * Y x s (τ (x iStar))) := by
            intro s; dsimp [Y]; by_cases h : f x s = τ (x iStar) <;> simp [h]
          rw [Finset.sum_congr rfl (fun s _ => hpt s), ← Finset.mul_sum, Finset.sum_sub_distrib,
            hξ.2]
          rfl
        rw [Finset.sum_congr rfl (fun x _ => htot x), ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_one, mul_sub]
        have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
          push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
        rw [hq_pow]
      have horth_Pi : vecInnerQ (fun x y => Ybar x y - P_iStar x y) P_iStar = 0 := by
        have hsub : (fun x y => Ybar x y - P_iStar x y) = fun x y =>
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) =>
              S ≠ ∅ ∧ S ≠ {iStar}), anovaComp S Ybar x y := by
          ext x y
          have htot := anova_sum_all Ybar x y
          rw [← htot]
          have hdisj : Disjoint ({∅, {iStar}} : Finset (Finset (Fin d)))
              (Finset.univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ {iStar})) := by
            rw [Finset.disjoint_left]; intro S h1 h2
            have hf := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact hf.1 rfl
            · exact hf.2 (Finset.mem_singleton.mp h1')
          have hu : (Finset.univ : Finset (Finset (Fin d))) =
              {∅, {iStar}} ∪ Finset.univ.filter (fun S : Finset (Fin d) =>
                S ≠ ∅ ∧ S ≠ {iStar}) := by
            ext S
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_filter, true_and, true_iff]
            tauto
          rw [hu, Finset.sum_union hdisj,
            Finset.sum_pair (Finset.singleton_ne_empty iStar).symm]
          dsimp [P_iStar, μ, g_coord]; ring
        rw [hsub, vecInnerQ_sum_left]
        refine Finset.sum_eq_zero (fun S hS => ?_)
        have hne := (Finset.mem_filter.mp hS).2
        dsimp [P_iStar]
        rw [vecInnerQ_add_right, anovaComp_orthog hq0 hne.1 Ybar Ybar,
          anovaComp_orthog hq0 hne.2 Ybar Ybar, add_zero]
      have hPi_Ybar_inner : vecInnerQ Ybar P_iStar = vecNormSqQ P_iStar := by
        have h1 : Ybar = fun x y => (Ybar x y - P_iStar x y) + P_iStar x y := by ext x y; ring
        conv_lhs => rw [h1]
        rw [vecInnerQ_add_left, horth_Pi, zero_add]
        rfl
      have hτ_avg : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, Ybar x (τ (x iStar)) =
          (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, P_iStar x (τ (x iStar)) := by
        congr 1
        have heq_f : (fun x : Fin d → Fin q => Ybar x (τ (x iStar))) =
            (fun x => ∑ y : Fin q, Ybar x y * (if τ (x iStar) = y then (1 : ℝ) else 0)) := by
          ext x
          rw [Finset.sum_eq_single (τ (x iStar))]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        have heq_g : (fun x : Fin d → Fin q => P_iStar x (τ (x iStar))) =
            (fun x => ∑ y : Fin q, P_iStar x y * (if τ (x iStar) = y then (1 : ℝ) else 0)) := by
          ext x
          rw [Finset.sum_eq_single (τ (x iStar))]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        -- Notice `fun x y => if τ (x iStar) = y then 1 else 0` is orthogonal to `Ybar - P_iStar`
        -- since it depends only on `x iStar`!
        let indτ : (Fin d → Fin q) → Fin q → ℝ := fun x y =>
          if τ (x iStar) = y then 1 else 0
        have hind_proj : applyCoordList (fun j => if j ∈ ({iStar} : Finset (Fin d)) then id
            else avgCoordOp j) (List.finRange d) indτ = indτ := by
          have hgen : ∀ (l : List (Fin d)),
              applyCoordList (fun j => if j ∈ ({iStar} : Finset (Fin d)) then id
                else avgCoordOp j) l indτ = indτ := by
            intro l
            induction l with
            | nil => rfl
            | cons j l ih =>
                dsimp only [applyCoordList]
                rw [ih]
                by_cases hj : j ∈ ({iStar} : Finset (Fin d))
                · simp [hj]
                · simp only [hj, ↓reduceIte]
                  ext x y
                  unfold avgCoordOp
                  have hjne : j ≠ iStar := fun h => hj (Finset.mem_singleton.mpr h)
                  have hpt : ∀ a : Fin q, indτ (Function.update x j a) y = indτ x y := fun a => by
                    simp [indτ, hjne.symm]
                  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_const, Finset.card_fin,
                    nsmul_eq_mul]
                  field [hq_posR.ne']
          exact hgen (List.finRange d)
        have hind_sum : indτ = anovaComp ∅ indτ + anovaComp {iStar} indτ := by
          have h1 := coord_proj_eq_anova_sum hq0 (List.finRange d) (List.nodup_finRange d) {iStar}
            indτ
          have hinter : (List.finRange d).toFinset ∩ {iStar} = ({iStar} : Finset (Fin d)) := by
            rw [List.toFinset_finRange, Finset.univ_inter]
          have hpow_1 : ({iStar} : Finset (Fin d)).powerset = {∅, {iStar}} := by
            ext U; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
              Finset.subset_singleton_iff]
          ext x y
          have h1xy := h1 x y
          rw [hinter, hpow_1, Finset.sum_pair (Finset.singleton_ne_empty iStar).symm] at h1xy
          have h2xy := congrFun (congrFun hind_proj x) y
          rw [← h1xy, h2xy]
          rfl
        have hdiff_orth : vecInnerQ (fun x y => Ybar x y - P_iStar x y) indτ = 0 := by
          have hsub : (fun x y => Ybar x y - P_iStar x y) = fun x y =>
              ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) =>
                S ≠ ∅ ∧ S ≠ {iStar}), anovaComp S Ybar x y := by
            ext x y
            have htot := anova_sum_all Ybar x y
            rw [← htot]
            have hdisj : Disjoint ({∅, {iStar}} : Finset (Finset (Fin d)))
                (Finset.univ.filter (fun S : Finset (Fin d) => S ≠ ∅ ∧ S ≠ {iStar})) := by
              rw [Finset.disjoint_left]; intro S h1 h2
              have hf := (Finset.mem_filter.mp h2).2
              rcases Finset.mem_insert.mp h1 with rfl | h1'
              · exact hf.1 rfl
              · exact hf.2 (Finset.mem_singleton.mp h1')
            have hu : (Finset.univ : Finset (Finset (Fin d))) =
                {∅, {iStar}} ∪ Finset.univ.filter (fun S : Finset (Fin d) =>
                  S ≠ ∅ ∧ S ≠ {iStar}) := by
              ext S
              simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_filter, true_and, true_iff]
              tauto
            rw [hu, Finset.sum_union hdisj,
              Finset.sum_pair (Finset.singleton_ne_empty iStar).symm]
            dsimp [P_iStar, μ, g_coord]; ring
          rw [hsub, vecInnerQ_sum_left]
          refine Finset.sum_eq_zero (fun S hS => ?_)
          have hne := (Finset.mem_filter.mp hS).2
          rw [hind_sum]
          change vecInnerQ (anovaComp S Ybar)
            (fun x y => anovaComp ∅ indτ x y + anovaComp {iStar} indτ x y) = 0
          rw [vecInnerQ_add_right, anovaComp_orthog hq0 hne.1 Ybar indτ,
            anovaComp_orthog hq0 hne.2 Ybar indτ, add_zero]
        have heq_inn : vecInnerQ Ybar indτ = vecInnerQ P_iStar indτ := by
          have h1 : Ybar = fun x y => (Ybar x y - P_iStar x y) + P_iStar x y := by ext x y; ring
          conv_lhs => rw [h1]
          rw [vecInnerQ_add_left, hdiff_orth, zero_add]
        unfold vecInnerQ at heq_inn
        have h1 : ∑ x : Fin d → Fin q, ∑ y : Fin q, Ybar x y * indτ x y =
            ∑ x : Fin d → Fin q, ∑ y : Fin q, P_iStar x y * indτ x y :=
          mul_left_cancel₀ (by positivity : (q : ℝ) ^ (-(d : ℤ)) ≠ 0) heq_inn
        rw [Finset.sum_congr rfl (fun x _ => congrFun heq_f x),
          Finset.sum_congr rfl (fun x _ => congrFun heq_g x)]
        exact h1
      have hPi_le_max : vecNormSqQ P_iStar ≤
          (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, P_iStar x (τ (x iStar)) := by
        unfold vecNormSqQ vecInnerQ
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (by positivity)
        calc
          ∑ y : Fin q, P_iStar x y * P_iStar x y ≤
              ∑ y : Fin q, P_iStar x y * P_iStar x (τ (x iStar)) :=
            Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
              (by rw [hv_dep x y, hv_dep x (τ (x iStar))]; exact hτ_max (x iStar) y) (hPi_nn x y))
          _ = P_iStar x (τ (x iStar)) := by rw [← Finset.sum_mul, hPi_sum1 x, one_mul]
      have hPi_norm : vecNormSqQ P_iStar = vecNormSqQ μ + W iStar := by
        dsimp [P_iStar, W]
        unfold vecNormSqQ
        rw [vecInnerQ_add_left, vecInnerQ_add_right, vecInnerQ_add_right,
          anovaComp_orthog hq0 (Finset.singleton_ne_empty iStar).symm Ybar Ybar,
          anovaComp_orthog hq0 (Finset.singleton_ne_empty iStar) Ybar Ybar, add_zero, zero_add]
      have hW_eq_norm : vecNormSqQ Ybar = vecNormSqQ μ + Wtot + res := by
        rw [vecNormSqQ_anova_decomp hq0 Ybar]
        let U0 : Finset (Finset (Fin d)) := {∅}
        let U1 : Finset (Finset (Fin d)) :=
          Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))
        let U2 : Finset (Finset (Fin d)) :=
          Finset.univ.filter (fun U : Finset (Fin d) => 2 ≤ U.card)
        have hu_eq : (Finset.univ : Finset (Finset (Fin d))) = U0 ∪ (U1 ∪ U2) := by
          ext U
          simp only [U0, U1, U2, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_filter, true_and, true_iff]
          by_cases h0 : U.card = 0
          · left; exact Finset.card_eq_zero.mp h0
          · by_cases h1 : U.card = 1
            · right; left; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; exact ⟨i, hi.symm⟩
            · right; right; omega
        have hd0 : Disjoint U0 (U1 ∪ U2) := by
          rw [Finset.disjoint_left]; intro U h0 h12
          rw [Finset.mem_singleton.mp h0] at h12
          simp only [U1, U2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and] at h12
          rcases h12 with ⟨i, hi⟩ | hc
          · exact Finset.singleton_ne_empty i hi
          · rw [Finset.card_empty] at hc; omega
        have hd12 : Disjoint U1 U2 := by
          rw [Finset.disjoint_left]; intro U h1 h2
          rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
          have hc := (Finset.mem_filter.mp h2).2
          rw [Finset.card_singleton] at hc; omega
        rw [hu_eq, Finset.sum_union hd0, Finset.sum_union hd12]
        have hs0 : ∑ U ∈ U0, vecNormSqQ (anovaComp U Ybar) = vecNormSqQ μ := by simp [U0, μ]
        have hs1 : ∑ U ∈ U1, vecNormSqQ (anovaComp U Ybar) = Wtot := by
          dsimp [U1, Wtot, W]
          rw [Finset.sum_image (fun i₁ _ i₂ _ h => Finset.singleton_injective h)]
        rw [hs0, hs1, add_assoc]
      have h1mPi : 1 - vecNormSqQ P_iStar = (Wtot - W iStar) + e_0 := by
        unfold e_0 e_seed; linarith [hPi_norm, hW_eq_norm]
      linarith
    -- Surjectivity of `τ`
    have hτ_surj : Function.Surjective τ := by
      intro b
      by_contra hmiss
      push Not at hmiss
      have hμ_ge : 1 / (2 * (q : ℝ)) < μ (fun _ => ⟨0, hq0⟩) b := by
        have hsq_b : (μ (fun _ => ⟨0, hq0⟩) b - 1 / (q : ℝ)) ^ 2 ≤
            vecNormSqQ (fun x y => μ x y - Uq x y) := by
          unfold vecNormSqQ vecInnerQ Uq
          have hconst : ∀ x : Fin d → Fin q,
              ∑ y : Fin q, (μ x y - 1 / (q : ℝ)) * (μ x y - 1 / (q : ℝ)) =
              ∑ y : Fin q, (μ (fun _ => ⟨0, hq0⟩) y - 1 / (q : ℝ)) ^ 2 := fun x => by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [hη_props.2.2.2.2.2.1 x (fun _ => ⟨0, hq0⟩) y]; ring
          rw [Finset.sum_congr rfl (fun x _ => hconst x), Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
            push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
          rw [← mul_assoc, hq_pow, one_mul]
          exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        have hsq_lt : (μ (fun _ => ⟨0, hq0⟩) b - 1 / (q : ℝ)) ^ 2 < (1 / (300 * (q : ℝ))) ^ 2 := by
          have h1 : 1 / (100000 * (q : ℝ) ^ 2) < (1 / (300 * (q : ℝ))) ^ 2 := by
            rw [one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_pos_of_pos hq_posR]
          linarith
        by_contra hle
        push Not at hle
        have hhalf : 1 / (2 * (q : ℝ)) + 1 / (300 * (q : ℝ)) =
            (151 / 300) * (1 / (q : ℝ)) := by field [hq_posR.ne']
        have hinv : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
        have hgap : 1 / (300 * (q : ℝ)) ≤ 1 / (q : ℝ) - μ (fun _ => ⟨0, hq0⟩) b := by linarith
        have hsq_eq : (μ (fun _ => ⟨0, hq0⟩) b - 1 / (q : ℝ)) ^ 2 =
            (1 / (q : ℝ) - μ (fun _ => ⟨0, hq0⟩) b) ^ 2 := by ring
        have hsq_ge : (1 / (300 * (q : ℝ))) ^ 2 ≤ (1 / (q : ℝ) - μ (fun _ => ⟨0, hq0⟩) b) ^ 2 := by
          nlinarith [show (0 : ℝ) ≤ 1 / (300 * (q : ℝ)) by positivity]
        linarith
      have hμ_le : μ (fun _ => ⟨0, hq0⟩) b ≤ 1501 * e_0 := by
        have hμ_eq_Pr : μ (fun _ => ⟨0, hq0⟩) b =
            ∑ x : Fin d → Fin q, ∑ s : Ξ,
              (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * (if f x s = b then (1 : ℝ) else 0) := by
          have hconst_x : μ (fun _ => ⟨0, hq0⟩) b =
              (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, μ x b := by
            have hpt : ∀ x : Fin d → Fin q, μ x b = μ (fun _ => ⟨0, hq0⟩) b :=
              fun x => hη_props.2.2.2.2.2.1 x (fun _ => ⟨0, hq0⟩) b
            rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_const, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
            have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
              push_cast; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq_posR d).ne']
            rw [hq_pow, one_mul]
          let ind_b : (Fin d → Fin q) → Fin q → ℝ := fun _ y => if y = b then 1 else 0
          have hYbar_ind : vecInnerQ Ybar ind_b = vecInnerQ μ ind_b := by
            have hY : Ybar = fun x y => ∑ S : Finset (Fin d), anovaComp S Ybar x y := by
              ext x y; exact (anova_sum_all Ybar x y).symm
            have havg_ind : ∀ (l : List (Fin d)),
                applyCoordList avgCoordOp l ind_b = ind_b := by
              intro l; induction l with
              | nil => rfl
              | cons j l ih =>
                  dsimp only [applyCoordList]; rw [ih]
                  ext x y; unfold avgCoordOp
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                  field [hq_posR.ne']
            have hind_anova0 : ind_b = anovaComp ∅ ind_b := (havg_ind (List.finRange d)).symm
            conv_lhs => rw [hY, hind_anova0]
            rw [vecInnerQ_sum_left Finset.univ (fun S => anovaComp S Ybar),
              Finset.sum_eq_single ∅]
            · rw [← hind_anova0]
            · intro S _ hne; exact anovaComp_orthog hq0 hne Ybar ind_b
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          have h1 : (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, Ybar x b =
              (q : ℝ) ^ (-(d : ℤ)) * ∑ x : Fin d → Fin q, μ x b := by
            have hsum_y : ∀ (φ : (Fin d → Fin q) → Fin q → ℝ),
                ∑ x : Fin d → Fin q, ∑ y : Fin q, φ x y * ind_b x y =
                ∑ x : Fin d → Fin q, φ x b := fun φ => by
              refine Finset.sum_congr rfl (fun x _ => by
                rw [Finset.sum_eq_single b]
                · simp [ind_b]
                · intro y _ hy; simp [ind_b, hy]
                · intro hk; exact (hk (Finset.mem_univ _)).elim)
            unfold vecInnerQ at hYbar_ind
            rw [hsum_y Ybar, hsum_y μ] at hYbar_ind
            exact hYbar_ind.symm
          rw [hconst_x, ← h1, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          dsimp [Ybar, Y]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => by ring)
        rw [hμ_eq_Pr]
        refine le_trans (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun s _ => ?_))) herr_τ
        by_cases hfx : f x s = b
        · have hne : f x s ≠ τ (x iStar) := by rw [hfx]; exact (hmiss (x iStar)).symm
          simp only [eq_true hfx, eq_true hne, ↓reduceIte, le_refl]
        · simp only [eq_false hfx, ↓reduceIte, mul_zero]
          exact mul_nonneg (mul_nonneg (by positivity) (hξ.1 s)) (by split_ifs <;> norm_num)
      have h1501_lt : 1501 * e_0 < 1 / (2 * (q : ℝ)) := by
        have h1 : 1501 * e_0 < 1501 * (1 / (50000 * (q : ℝ))) :=
          mul_lt_mul_of_pos_left he0_small (by norm_num)
        have h2 : 1501 * (1 / (50000 * (q : ℝ))) ≤ 1 / (2 * (q : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      linarith
    have hτ_bij : Function.Bijective τ := Finite.surjective_iff_bijective.mp hτ_surj
    let σ : Equiv.Perm (Fin q) := Equiv.ofBijective τ hτ_bij
    refine ⟨iStar, σ, ?_⟩
    have hσ_eq : ∀ a, σ a = τ a := fun _ => rfl
    simp_rw [hσ_eq]
    have h3002 : 1501 * e_0 ≤ (100000 * (q : ℝ) ^ 2) * η := by
      have h1 : 1501 * e_0 ≤ 1501 * (2 * (q : ℝ) * η) :=
        mul_le_mul_of_nonneg_left he0_le (by norm_num)
      have h2 : 1501 * (2 * (q : ℝ)) ≤ 100000 * (q : ℝ) ^ 2 := by
        calc
          1501 * (2 * (q : ℝ)) = 3002 * (q : ℝ) := by ring
          _ ≤ (100000 * (q : ℝ)) * (q : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hq_posR.le
          _ = 100000 * (q : ℝ) ^ 2 := by ring
      have h3 : (1501 * (2 * (q : ℝ))) * η ≤ (100000 * (q : ℝ) ^ 2) * η :=
        mul_le_mul_of_nonneg_right h2 hη_nn
      linarith
    exact le_trans herr_τ h3002

/-! ### Soundness Module 6C: Active Subset Extraction, 1-Role & q-Role Probe Bounds -/


end AnovaColoring6D

end UMT2
