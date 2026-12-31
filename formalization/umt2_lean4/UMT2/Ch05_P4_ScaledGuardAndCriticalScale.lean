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
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Field
/-!
# UMT-2 Chapter 5 (Part 4): Scaled Guard `T_s`, `guard_path` & Critical-Scale Threshold
-/
@[expose] public section
namespace UMT2
open scoped BigOperators
private lemma table323_X : table323.X = 3 := rfl
private lemma table323_Q : table323.Q = 2 := rfl
private lemma table323_A : table323.A = 3 := rfl
private lemma table323_c_apply (x : Fin table323.X) (q : Fin table323.Q)
    (a : Fin table323.A) : table323.c x q a = (rawLoss323 x.1 q.1 a.1 : ℚ) / H323 := rfl
/-! ## Section 5: Scaled Guard `T_s` (§20.8), `guard_path` & §21.3 Threshold -/
section ScaledGuardAndMetric

/-- Bounded polytope `P_UV(T)` of `1`-letter upper vectors paired with per-question action laws. -/
def uvPolyRow (T : LossTable) :
    Fin (2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q) → Fin (T.X + T.Q * T.A) → ℚ := fun i j =>
  if _h1 : i.1 < T.X then if j.1 = i.1 then -1 else 0
  else if _h2 : i.1 < 2 * T.X then if j.1 = i.1 - T.X then 1 else 0
  else if _h3 : i.1 < 2 * T.X + T.Q * T.A then if j.1 = T.X + (i.1 - 2 * T.X) then -1 else 0
  else if _h4 : i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q then
    let idx := i.1 - (2 * T.X + T.Q * T.A); let x := idx / T.Q
    let q := idx % T.Q; if j.1 = x then -1
    else if _hj : T.X ≤ j.1 then
      let qa := j.1 - T.X
      if qa / T.A = q then
        let a := qa % T.A
        if hx : x < T.X then
          if hq : q < T.Q then if ha : a < T.A then T.c ⟨x, hx⟩ ⟨q, hq⟩ ⟨a, ha⟩ else 0 else 0
        else 0
      else 0
    else 0
  else if _h5 : i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q then
    let q := i.1 - (2 * T.X + T.Q * T.A + T.X * T.Q)
    if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q then 1 else 0
  else
    let q := i.1 - (2 * T.X + T.Q * T.A + T.X * T.Q + T.Q)
    if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q then -1 else 0
def uvPolyRhs (T : LossTable) : Fin (2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q) → ℚ := fun i =>
  if i.1 < T.X then 0 else if i.1 < 2 * T.X then 1
  else if i.1 < 2 * T.X + T.Q * T.A then 0 else if i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q then 0
  else if i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q then 1 else -1
private lemma qaIdx_lt (T : LossTable) (q : Fin T.Q) (a : Fin T.A) :
    T.X + q.1 * T.A + a.1 < T.X + T.Q * T.A := by
  have : q.1 * T.A + a.1 < T.Q * T.A := by
    calc q.1 * T.A + a.1 < q.1 * T.A + T.A := Nat.add_lt_add_left a.2 _
      _ = (q.1 + 1) * T.A := by ring
      _ ≤ T.Q * T.A := Nat.mul_le_mul_right T.A q.2
  omega
private lemma qaIdx_div (T : LossTable) (q : Fin T.Q) (a : Fin T.A) :
    (T.X + q.1 * T.A + a.1 - T.X) / T.A = q.1 := by
  have h : T.X + q.1 * T.A + a.1 - T.X = q.1 * T.A + a.1 := by omega
  rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ T.hA, Nat.div_eq_of_lt a.2, zero_add]
private lemma qaIdx_mod (T : LossTable) (q : Fin T.Q) (a : Fin T.A) :
    (T.X + q.1 * T.A + a.1 - T.X) % T.A = a.1 := by
  have h : T.X + q.1 * T.A + a.1 - T.X = q.1 * T.A + a.1 := by omega
  rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
private lemma xqIdx_lt (T : LossTable) (x : Fin T.X) (q : Fin T.Q) :
    x.1 * T.Q + q.1 < T.X * T.Q := by
  calc x.1 * T.Q + q.1 < x.1 * T.Q + T.Q := Nat.add_lt_add_left q.2 _
    _ = (x.1 + 1) * T.Q := by ring
    _ ≤ T.X * T.Q := Nat.mul_le_mul_right T.Q x.2
private lemma uvPoly_feasible_iff (T : LossTable) (v : Fin (T.X + T.Q * T.A) → ℝ) :
    (∀ i : Fin (2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q),
      ∑ j : Fin (T.X + T.Q * T.A), (uvPolyRow T i j : ℝ) * v j ≤ (uvPolyRhs T i : ℝ)) ↔
      (∀ x : Fin T.X, 0 ≤ v ⟨x.1, by omega⟩ ∧ v ⟨x.1, by omega⟩ ≤ 1) ∧
      (∀ (q : Fin T.Q) (a : Fin T.A), 0 ≤ v ⟨T.X + q.1 * T.A + a.1, qaIdx_lt T q a⟩) ∧
      (∀ q : Fin T.Q, ∑ a : Fin T.A, v ⟨T.X + q.1 * T.A + a.1, qaIdx_lt T q a⟩ = 1) ∧
      (∀ (x : Fin T.X) (q : Fin T.Q),
        ∑ a : Fin T.A, v ⟨T.X + q.1 * T.A + a.1, qaIdx_lt T q a⟩ * (T.c x q a : ℝ) ≤
          v ⟨x.1, by omega⟩) := by
  let d := T.X + T.Q * T.A; let m := 2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q
  let qaIdx : Fin T.Q → Fin T.A → Fin d := fun q a => ⟨T.X + q.1 * T.A + a.1, qaIdx_lt T q a⟩
  have hsingle : ∀ (k : Fin d) (c : ℝ),
      (∑ j : Fin d, (if j.1 = k.1 then c else 0) * v j) = c * v k := fun k c => by
    rw [Finset.sum_eq_single k (fun j _ hj => by
      have hne : j.1 ≠ k.1 := fun h => hj (Fin.ext h); simp [hne])
      (fun h => (h (Finset.mem_univ k)).elim)]
    simp
  have hqa_sum : ∀ (q : Fin T.Q) (f : Fin T.A → ℝ),
      (∑ j : Fin d, (if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1 then
        f ⟨(j.1 - T.X) % T.A, Nat.mod_lt _ T.hA⟩ else 0) * v j) =
      ∑ a : Fin T.A, f a * v (qaIdx q a) := by
    intro q f; have hfilt : (Finset.univ : Finset (Fin d)).filter
        (fun j : Fin d => T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1) =
        Finset.univ.image (fun a : Fin T.A => qaIdx q a) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, qaIdx, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨(j.1 - T.X) % T.A, Nat.mod_lt _ T.hA⟩, ?_⟩
        dsimp; rw [add_assoc, ← h2, Nat.mul_comm _ T.A, Nat.div_add_mod]; omega
      · rintro ⟨a, ha⟩
        refine ⟨by omega, ?_⟩
        have hsub : j.1 - T.X = q.1 * T.A + a.1 := by omega
        rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ T.hA, Nat.div_eq_of_lt a.2, zero_add]
    have hinj : Function.Injective (fun a : Fin T.A => qaIdx q a) := fun a b hab => by
      have := Fin.ext_iff.mp hab; dsimp [qaIdx] at this; exact Fin.ext (by omega)
    have hlhs : (∑ j : Fin d, (if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1 then
        f ⟨(j.1 - T.X) % T.A, Nat.mod_lt _ T.hA⟩ else 0) * v j) =
        ∑ j ∈ (Finset.univ : Finset (Fin d)).filter
          (fun j : Fin d => T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1),
          f ⟨(j.1 - T.X) % T.A, Nat.mod_lt _ T.hA⟩ * v j := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
    rw [hlhs, hfilt, Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hmod' : ((qaIdx q a).1 - T.X) % T.A = a.1 := qaIdx_mod T q a; congr 2; exact Fin.ext hmod'
  have hrow0 : ∀ x : Fin T.X, ∑ j : Fin d,
      (uvPolyRow T ⟨x.1, by omega⟩ j : ℝ) * v j = -v ⟨x.1, by omega⟩ := fun x => by
    have heq : (∑ j : Fin d, (uvPolyRow T ⟨x.1, by omega⟩ j : ℝ) * v j) =
        ∑ j : Fin d, (if j.1 = x.1 then (-1 : ℝ) else 0) * v j := Finset.sum_congr rfl fun j _ => by
      dsimp [uvPolyRow]; by_cases hj : j.1 = x.1 <;> simp [x.2, hj]
    rw [heq, show (-v ⟨x.1, by omega⟩) = (-1 : ℝ) * v ⟨x.1, by omega⟩ by ring]
    exact hsingle ⟨x.1, by omega⟩ (-1)
  have hrow1 : ∀ x : Fin T.X, ∑ j : Fin d,
      (uvPolyRow T ⟨T.X + x.1, by omega⟩ j : ℝ) * v j = v ⟨x.1, by omega⟩ := fun x => by
    have hn1 : ¬ T.X + x.1 < T.X := by omega
    have hlt2 : T.X + x.1 < 2 * T.X := by omega
    have heq : (∑ j : Fin d, (uvPolyRow T ⟨T.X + x.1, by omega⟩ j : ℝ) * v j) =
        ∑ j : Fin d, (if j.1 = x.1 then (1 : ℝ) else 0) * v j := Finset.sum_congr rfl fun j _ => by
      dsimp [uvPolyRow]; by_cases hj : j.1 = x.1 <;> simp [hn1, hlt2, hj]
    rw [heq, show v ⟨x.1, by omega⟩ = (1 : ℝ) * v ⟨x.1, by omega⟩ by ring]
    exact hsingle ⟨x.1, by omega⟩ 1
  have hrow2 : ∀ (q : Fin T.Q) (a : Fin T.A), ∑ j : Fin d,
      (uvPolyRow T ⟨2 * T.X + (q.1 * T.A + a.1), by
        have := qaIdx_lt T q a; omega⟩ j : ℝ) * v j = -v (qaIdx q a) := fun q a => by
    have hltqa := qaIdx_lt T q a
    have hn1 : ¬ 2 * T.X + (q.1 * T.A + a.1) < T.X := by omega
    have hn2 : ¬ 2 * T.X + (q.1 * T.A + a.1) < 2 * T.X := by omega
    have hlt3 : 2 * T.X + (q.1 * T.A + a.1) < 2 * T.X + T.Q * T.A := by omega
    have hj_eq : ∀ j : Fin d, j.1 = (qaIdx q a).1 ↔ j.1 = T.X + (q.1 * T.A + a.1) := fun j => by
      dsimp [qaIdx]; rw [show T.X + q.1 * T.A + a.1 = T.X + (q.1 * T.A + a.1) by omega]
    have heq : (∑ j : Fin d, (uvPolyRow T ⟨2 * T.X + (q.1 * T.A + a.1), by omega⟩ j : ℝ) * v j) =
        ∑ j : Fin d, (if j.1 = (qaIdx q a).1 then (-1 : ℝ) else 0) * v j :=
      Finset.sum_congr rfl fun j _ => by
        dsimp [uvPolyRow]
        have hqa_eq : (qaIdx q a).1 = T.X + (q.1 * T.A + a.1) := by dsimp [qaIdx]; omega
        by_cases hj : j.1 = T.X + (q.1 * T.A + a.1) <;> simp [hn1, hn2, hlt3, hqa_eq, hj]
    rw [heq, show (-v (qaIdx q a)) = (-1 : ℝ) * v (qaIdx q a) by ring]
    exact hsingle (qaIdx q a) (-1)
  have hrow3 : ∀ (x : Fin T.X) (q : Fin T.Q), ∑ j : Fin d,
      (uvPolyRow T ⟨2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1), by
        have := xqIdx_lt T x q; omega⟩ j : ℝ) * v j =
      (-v ⟨x.1, by omega⟩) + ∑ a : Fin T.A, (T.c x q a : ℝ) * v (qaIdx q a) := fun x q => by
    have hltxq : x.1 * T.Q + q.1 < T.X * T.Q := xqIdx_lt T x q
    have hn1 : ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < T.X := by omega
    have hn2 : ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < 2 * T.X := by omega
    have hn3 : ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < 2 * T.X + T.Q * T.A := by omega
    have hlt4 : 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) <
        2 * T.X + T.Q * T.A + T.X * T.Q := by omega
    have hdiv_x : (x.1 * T.Q + q.1) / T.Q = x.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ T.hQ, Nat.div_eq_of_lt q.2, zero_add]
    have hmod_q : (x.1 * T.Q + q.1) % T.Q = q.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2]
    have hsplit : ∀ j : Fin d,
        (uvPolyRow T ⟨2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1), by omega⟩ j : ℝ) * v j =
        (if j.1 = x.1 then (-1 : ℝ) else 0) * v j +
        (if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1 then
          (T.c x q ⟨(j.1 - T.X) % T.A, Nat.mod_lt _ T.hA⟩ : ℝ) else 0) * v j := by
      intro j; dsimp [uvPolyRow]
      simp [hn1, hn2, hn3, hlt4, hdiv_x, hmod_q]
      by_cases hjx : j.1 = x.1
      · simp [hjx]
      · by_cases hTX : T.X ≤ j.1 <;> by_cases hqeq : (j.1 - T.X) / T.A = q.1
        · simp [hjx, hTX, hqeq, Nat.mod_lt _ T.hA]
        · simp [hjx, hTX, hqeq]
        · simp [hjx, hTX]
        · simp [hjx, hTX]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
      hqa_sum q (fun a => (T.c x q a : ℝ))]
    have hm1 := hsingle ⟨x.1, by omega⟩ (-1); linarith
  have hrow4 : ∀ q : Fin T.Q, ∑ j : Fin d,
      (uvPolyRow T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + q.1, by omega⟩ j : ℝ) * v j =
      ∑ a : Fin T.A, v (qaIdx q a) := fun q => by
    have hn1 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < T.X := by omega
    have hn2 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X := by omega
    have hn3 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X + T.Q * T.A := by omega
    have hn4 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X + T.Q * T.A + T.X * T.Q := by omega
    have hlt5 : 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 <
        2 * T.X + T.Q * T.A + T.X * T.Q + T.Q := by omega
    have heq : (∑ j : Fin d,
        (uvPolyRow T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + q.1, by omega⟩ j : ℝ) * v j) =
        ∑ j : Fin d, (if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1 then (1 : ℝ) else 0) * v j := by
      refine Finset.sum_congr rfl (fun j _ => ?_); dsimp [uvPolyRow]
      simp only [hn1, hn2, hn3, hn4, hlt5, Nat.add_sub_cancel_left]
      by_cases hTX : T.X ≤ j.1 <;> by_cases hqeq : (j.1 - T.X) / T.A = q.1 <;> simp [hTX, hqeq]
    rw [heq, hqa_sum q (fun _ => 1)]; simp
  have hrow5 : ∀ q : Fin T.Q, ∑ j : Fin d,
      (uvPolyRow T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1, by omega⟩ j : ℝ) * v j =
      -(∑ a : Fin T.A, v (qaIdx q a)) := fun q => by
    have hm1 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < T.X := by omega
    have hm2 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < 2 * T.X := by omega
    have hm3 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < 2 * T.X + T.Q * T.A := by omega
    have hm4 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 <
        2 * T.X + T.Q * T.A + T.X * T.Q := by omega
    have hm5 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 <
        2 * T.X + T.Q * T.A + T.X * T.Q + T.Q := by omega
    have heq : (∑ j : Fin d,
        (uvPolyRow T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1, by omega⟩ j : ℝ) * v j) =
        ∑ j : Fin d, (if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1 then (-1 : ℝ) else 0) * v j := by
      refine Finset.sum_congr rfl (fun j _ => ?_); dsimp [uvPolyRow]
      simp only [hm1, hm2, hm3, hm4, hm5, Nat.add_sub_cancel_left]
      by_cases hTX : T.X ≤ j.1 <;> by_cases hqeq : (j.1 - T.X) / T.A = q.1 <;> simp [hTX, hqeq]
    rw [heq, hqa_sum q (fun _ => -1)]; simp [Finset.sum_neg_distrib]
  have hrhs0 : ∀ x : Fin T.X, (uvPolyRhs T ⟨x.1, by omega⟩ : ℝ) = 0 := fun x => by
    dsimp [uvPolyRhs]; simp [x.2]
  have hrhs1 : ∀ x : Fin T.X, (uvPolyRhs T ⟨T.X + x.1, by omega⟩ : ℝ) = 1 := fun x => by
    dsimp [uvPolyRhs]; simp [show ¬ T.X + x.1 < T.X by omega, show T.X + x.1 < 2 * T.X by omega]
  have hrhs2 : ∀ (q : Fin T.Q) (a : Fin T.A), (uvPolyRhs T
      ⟨2 * T.X + (q.1 * T.A + a.1), by have := qaIdx_lt T q a; omega⟩ : ℝ) = 0 := fun q a => by
    have := qaIdx_lt T q a; dsimp [uvPolyRhs]
    simp [show ¬ 2 * T.X + (q.1 * T.A + a.1) < T.X by omega,
      show ¬ 2 * T.X + (q.1 * T.A + a.1) < 2 * T.X by omega,
      show 2 * T.X + (q.1 * T.A + a.1) < 2 * T.X + T.Q * T.A by omega]
  have hrhs3 : ∀ (x : Fin T.X) (q : Fin T.Q), (uvPolyRhs T
      ⟨2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1), by
        have := xqIdx_lt T x q; omega⟩ : ℝ) = 0 := fun x q => by
    have := xqIdx_lt T x q; dsimp [uvPolyRhs]
    simp [show ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < 2 * T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < 2 * T.X + T.Q * T.A by omega,
      show 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < 2 * T.X + T.Q * T.A + T.X * T.Q by omega]
  have hrhs4 : ∀ q : Fin T.Q,
      (uvPolyRhs T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + q.1, by omega⟩ : ℝ) = 1 := fun q => by
    dsimp [uvPolyRhs]; simp [show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X + T.Q * T.A by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X + T.Q * T.A + T.X * T.Q by omega,
      show 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q by omega]
  have hrhs5 : ∀ q : Fin T.Q,
      (uvPolyRhs T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1, by omega⟩ : ℝ) = -1 :=
      fun q => by
    dsimp [uvPolyRhs]; simp [show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < 2 * T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < 2 * T.X + T.Q * T.A by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < 2 * T.X + T.Q * T.A + T.X * T.Q by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 <
        2 * T.X + T.Q * T.A + T.X * T.Q + T.Q by omega]
  constructor
  · intro h
    refine ⟨fun x => ⟨?_, ?_⟩, fun q a => ?_, fun q => ?_, fun x q => ?_⟩
    · have hi := h ⟨x.1, by omega⟩; rw [hrow0 x, hrhs0 x] at hi; linarith
    · have hi := h ⟨T.X + x.1, by omega⟩; rw [hrow1 x, hrhs1 x] at hi; linarith
    · have := qaIdx_lt T q a; have hi := h ⟨2 * T.X + (q.1 * T.A + a.1), by omega⟩
      rw [hrow2 q a, hrhs2 q a] at hi; linarith
    · have hi1 := h ⟨2 * T.X + T.Q * T.A + T.X * T.Q + q.1, by omega⟩
      have hi2 := h ⟨2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1, by omega⟩
      rw [hrow4 q, hrhs4 q] at hi1; rw [hrow5 q, hrhs5 q] at hi2; linarith
    · have := xqIdx_lt T x q; have hi := h ⟨2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1), by omega⟩
      rw [hrow3 x q, hrhs3 x q] at hi
      rw [show (∑ a : Fin T.A, v (qaIdx q a) * (T.c x q a : ℝ)) =
        ∑ a : Fin T.A, (T.c x q a : ℝ) * v (qaIdx q a) from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _]; linarith
  · rintro ⟨hl, hμ_nn, hμ_sum, hcov⟩ i
    by_cases h1 : i.1 < T.X
    · rw [show i = ⟨(⟨i.1, h1⟩ : Fin T.X).1, by omega⟩ from Fin.ext rfl,
        hrow0 ⟨i.1, h1⟩, hrhs0 ⟨i.1, h1⟩]; linarith [(hl ⟨i.1, h1⟩).1]
    · by_cases h2 : i.1 < 2 * T.X
      · let x : Fin T.X := ⟨i.1 - T.X, by omega⟩
        rw [show i = ⟨T.X + x.1, by omega⟩ from Fin.ext (by dsimp [x]; omega), hrow1 x, hrhs1 x]
        exact (hl x).2
      · by_cases h3 : i.1 < 2 * T.X + T.Q * T.A
        · let qa := i.1 - 2 * T.X
          let q : Fin T.Q := ⟨qa / T.A, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
          let a : Fin T.A := ⟨qa % T.A, Nat.mod_lt _ T.hA⟩; have := qaIdx_lt T q a
          rw [show i = ⟨2 * T.X + (q.1 * T.A + a.1), by
            have : q.1 * T.A + a.1 = qa := by dsimp [q, a]; rw [mul_comm, Nat.div_add_mod]
            dsimp [qa] at *; omega⟩ from Fin.ext (by
              have : q.1 * T.A + a.1 = qa := by dsimp [q, a]; rw [mul_comm, Nat.div_add_mod]
              dsimp [qa] at *; omega), hrow2 q a, hrhs2 q a]
          linarith [hμ_nn q a]
        · by_cases h4 : i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q
          · let idx := i.1 - (2 * T.X + T.Q * T.A)
            let x : Fin T.X := ⟨idx / T.Q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
            let q : Fin T.Q := ⟨idx % T.Q, Nat.mod_lt _ T.hQ⟩; have := xqIdx_lt T x q
            rw [show i = ⟨2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1), by
              have : x.1 * T.Q + q.1 = idx := by dsimp [x, q]; rw [mul_comm, Nat.div_add_mod]
              dsimp [idx] at *; omega⟩ from Fin.ext (by
                have : x.1 * T.Q + q.1 = idx := by dsimp [x, q]; rw [mul_comm, Nat.div_add_mod]
                dsimp [idx] at *; omega), hrow3 x q, hrhs3 x q,
              show (∑ a : Fin T.A, (T.c x q a : ℝ) * v (qaIdx q a)) =
                ∑ a : Fin T.A, v (qaIdx q a) * (T.c x q a : ℝ) from
                Finset.sum_congr rfl fun _ _ => mul_comm _ _]
            linarith [hcov x q]
          · let q : Fin T.Q := ⟨i.1 - (2 * T.X + T.Q * T.A + T.X * T.Q +
              if i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q then 0 else T.Q), by
                split_ifs <;> omega⟩
            by_cases h5 : i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q
            · rw [show i = ⟨2 * T.X + T.Q * T.A + T.X * T.Q + q.1, by simp [q, h5]; omega⟩ from
                Fin.ext (by simp [q, h5]; omega), hrow4 q, hrhs4 q]
              exact (hμ_sum q).le
            · rw [show i = ⟨2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1, by
                simp [q, h5]; omega⟩ from Fin.ext (by simp [q, h5]; omega), hrow5 q, hrhs5 q]
              linarith [hμ_sum q]

/-- Finite rational vertex columns of the `1`-letter upper polytope `P_UV(T)`. -/
noncomputable def guardCols (T : LossTable) : Finset (Fin T.X → ℚ) :=
  let d := T.X + T.Q * T.A; let m := 2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q
  let cand : Finset (Fin m) → Fin T.X → ℚ := fun S =>
    if hS : S.card = d then
      let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
      let M : Matrix (Fin d) (Fin d) ℚ := fun i j => uvPolyRow T (eS i).1 j
      let r : Fin d → ℚ := fun i => uvPolyRhs T (eS i).1
      if M.det ≠ 0 then
        let v := (M.det)⁻¹ • Matrix.mulVec M.adjugate r
        if ∀ i : Fin m, ∑ j : Fin d, uvPolyRow T i j * v j ≤ uvPolyRhs T i then
          fun x => v ⟨x.1, by omega⟩
        else fun _ => 1
      else fun _ => 1
    else fun _ => 1
  insert (fun _ => 1) ((Finset.univ.filter (fun S : Finset (Fin m) => S.card = d)).image cand)
lemma one_mem_guardCols (T : LossTable) : (fun _ : Fin T.X => (1 : ℚ)) ∈ guardCols T :=
  Finset.mem_insert_self _ _
lemma guardCols_nonempty (T : LossTable) : (guardCols T).Nonempty :=
  ⟨fun _ => 1, one_mem_guardCols T⟩
lemma guardCols_isUpperVector (T : LossTable) (l : Fin T.X → ℚ) (hl : l ∈ guardCols T) :
    (∀ x, 0 ≤ l x ∧ l x ≤ 1) ∧ IsUpperVector T 1 (fun w => (l (w 0) : ℝ)) := by
  let d := T.X + T.Q * T.A; let m := 2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q
  have hv_to_uv : ∀ v : Fin d → ℝ,
      (∀ i : Fin m, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j ≤ (uvPolyRhs T i : ℝ)) →
      (∀ x : Fin T.X, 0 ≤ v ⟨x.1, by omega⟩ ∧ v ⟨x.1, by omega⟩ ≤ 1) ∧
      IsUpperVector T 1 (fun w => v ⟨(w 0).1, by omega⟩) := by
    intro v hv; obtain ⟨hlb, hμ_nn, hμ_sum, hcov⟩ := (uvPoly_feasible_iff T v).mp hv
    refine ⟨hlb, (upperVector_duality T 1 (fun w => v ⟨(w 0).1, by omega⟩)).mpr ?_⟩
    refine ⟨fun w => (hlb (w 0)).1, fun w => by
      simpa [ch05_pnat_one_val] using (hlb (w 0)).2, ?_⟩
    let dec : JDecoder T 1 := fun q _ =>
      ⟨fun a => v ⟨T.X + (q 0).1 * T.A + a.1, by
        have : (q 0).1 * T.A + a.1 < T.Q * T.A := by
          calc (q 0).1 * T.A + a.1 < (q 0).1 * T.A + T.A := Nat.add_lt_add_left a.2 _
            _ = ((q 0).1 + 1) * T.A := by ring
            _ ≤ T.Q * T.A := Nat.mul_le_mul_right T.A (q 0).2
        omega⟩, fun a => hμ_nn (q 0) a, hμ_sum (q 0)⟩
    refine ⟨dec, fun u q => ?_⟩; rw [ch05_fin_sum_pnat_one]; exact hcov (u 0) (q 0)
  dsimp [guardCols] at hl; rcases Finset.mem_insert.mp hl with rfl | himg
  · refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
    simpa [ch05_pnat_one_val] using const_upperVector T 1
  · rcases Finset.mem_image.mp himg with ⟨S, hS_mem, hl_eq⟩
    have hS : S.card = d := (Finset.mem_filter.mp hS_mem).2
    have hS' : S.card = T.X + T.Q * T.A := hS
    rw [dite_eq_left_of_eq_true (eq_true hS')] at hl_eq
    let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
    let M : Matrix (Fin d) (Fin d) ℚ := fun i j => uvPolyRow T (eS i).1 j
    let r : Fin d → ℚ := fun i => uvPolyRhs T (eS i).1
    let v : Fin d → ℚ := (M.det)⁻¹ • Matrix.mulVec M.adjugate r
    change (if M.det ≠ 0 then
        if ∀ i : Fin m, ∑ j : Fin d, uvPolyRow T i j * v j ≤ uvPolyRhs T i then
          (fun x : Fin T.X => v ⟨x.1, by omega⟩)
        else (fun _ => 1)
      else (fun _ => 1)) = l at hl_eq
    split_ifs at hl_eq with hdet hfeas
    · rw [← hl_eq]
      have hfeasR : ∀ i : Fin m, _ := fun i => (Rat.cast_le (K := ℝ)).mpr (hfeas i)
      push_cast at hfeasR
      have h1 := hv_to_uv _ hfeasR
      exact ⟨fun x => ⟨Rat.cast_nonneg.mp (h1.1 x).1, by exact_mod_cast (h1.1 x).2⟩, h1.2⟩
    · rw [← hl_eq]; exact ⟨fun _ => ⟨zero_le_one, le_rfl⟩,
        by simpa [ch05_pnat_one_val] using const_upperVector T 1⟩
    · rw [← hl_eq]; exact ⟨fun _ => ⟨zero_le_one, le_rfl⟩,
        by simpa [ch05_pnat_one_val] using const_upperVector T 1⟩
private lemma exists_guardCol_le_upperVector (T : LossTable) (p : Fin T.X → ℝ)
    (hp : IsProbDist p) (l0 : Word T.X 1 → ℝ) (hl0 : IsUpperVector T 1 l0) :
    ∃ l ∈ guardCols T, ∑ x : Fin T.X, p x * (l x : ℝ) ≤ ∑ x : Fin T.X, p x * l0 (fun _ => x) := by
  classical
  let d := T.X + T.Q * T.A; let m := 2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q
  let P_poly : Set (Fin d → ℝ) :=
    { v | ∀ i : Fin m, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j ≤ (uvPolyRhs T i : ℝ) }
  obtain ⟨_, _, dec, hdec⟩ := (upperVector_duality T 1 l0).mp hl0
  let v0 : Fin d → ℝ := fun j =>
    if hj : j.1 < T.X then l0 (fun _ => ⟨j.1, hj⟩)
    else
      let qa := j.1 - T.X
      let q : Fin T.Q := ⟨qa / T.A, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
      let a : Fin T.A := ⟨qa % T.A, Nat.mod_lt _ T.hA⟩; (dec (fun _ => q) 0).probs a
  have hv0_mem : v0 ∈ P_poly := by
    refine (uvPoly_feasible_iff T v0).mpr ⟨fun x => ?_, fun q a => ?_, fun q => ?_, fun x q => ?_⟩
    · have hx : (⟨x.1, by omega⟩ : Fin d).1 < T.X := x.2
      dsimp [v0]; simp only [hx, ↓reduceDIte]
      have hle1 : l0 (fun _ => ⟨x.1, hx⟩) ≤ 1 := by
        simpa [ch05_pnat_one_val] using hl0.2.1 (fun _ => ⟨x.1, hx⟩)
      exact ⟨hl0.1 _, hle1⟩
    · have hge : ¬ (T.X + q.1 * T.A + a.1 < T.X) := by omega
      dsimp [v0]; simp only [hge, ↓reduceDIte]
      rw [show (⟨(T.X + q.1 * T.A + a.1 - T.X) / T.A, _⟩ : Fin T.Q) = q from
          Fin.ext (qaIdx_div T q a),
        show (⟨(T.X + q.1 * T.A + a.1 - T.X) % T.A, _⟩ : Fin T.A) = a from
          Fin.ext (qaIdx_mod T q a)]
      exact (dec (fun _ => q) 0).nonneg a
    · have h_term : ∀ a : Fin T.A, v0 ⟨T.X + q.1 * T.A + a.1,
          qaIdx_lt T q a⟩ = (dec (fun _ => q) 0).probs a := fun a => by
        have hge : ¬ (T.X + q.1 * T.A + a.1 < T.X) := by omega
        dsimp [v0]; simp only [hge, ↓reduceDIte]
        rw [show (⟨(T.X + q.1 * T.A + a.1 - T.X) / T.A, _⟩ : Fin T.Q) = q from
            Fin.ext (qaIdx_div T q a),
          show (⟨(T.X + q.1 * T.A + a.1 - T.X) % T.A, _⟩ : Fin T.A) = a from
            Fin.ext (qaIdx_mod T q a)]
      simp_rw [h_term]; exact (dec (fun _ => q) 0).sum_one
    · simp_rw [show ∀ a : Fin T.A, v0 ⟨T.X + q.1 * T.A + a.1, qaIdx_lt T q a⟩ =
          (dec (fun _ => q) 0).probs a from fun a => by
        dsimp [v0]; simp only [show ¬ (T.X + q.1 * T.A + a.1 < T.X) by omega, ↓reduceDIte]
        rw [show (⟨(T.X + q.1 * T.A + a.1 - T.X) / T.A, _⟩ : Fin T.Q) = q from
            Fin.ext (qaIdx_div T q a),
          show (⟨(T.X + q.1 * T.A + a.1 - T.X) % T.A, _⟩ : Fin T.A) = a from
            Fin.ext (qaIdx_mod T q a)]]
      have hx : (⟨x.1, by omega⟩ : Fin d).1 < T.X := x.2; dsimp [v0]; simp only [hx, ↓reduceDIte]
      have h1 := hdec (fun _ => x) (fun _ => q); rw [ch05_fin_sum_pnat_one] at h1; exact h1
  let tight : (Fin d → ℝ) → Finset (Fin m) := fun v =>
    Finset.univ.filter (fun i : Fin m =>
      ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j = (uvPolyRhs T i : ℝ))
  let obj : (Fin d → ℝ) → ℝ := fun v => ∑ x : Fin T.X, p x * v ⟨x.1, by omega⟩
  have hP_sub_box : P_poly ⊆ Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    intro v hv j _; obtain ⟨hlb, hμ_nn, hμ_sum, _⟩ := (uvPoly_feasible_iff T v).mp hv
    by_cases hj : j.1 < T.X
    · simpa using hlb ⟨j.1, hj⟩
    · let qa := j.1 - T.X
      let q : Fin T.Q := ⟨qa / T.A, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
      let a : Fin T.A := ⟨qa % T.A, Nat.mod_lt _ T.hA⟩
      have hqa_eq : j = ⟨T.X + q.1 * T.A + a.1,
          qaIdx_lt T q a⟩ := by
        ext; dsimp [q, a, qa]; rw [add_assoc, Nat.mul_comm _ T.A, Nat.div_add_mod]; omega
      rw [hqa_eq]; refine ⟨hμ_nn q a, ?_⟩
      calc v ⟨T.X + q.1 * T.A + a.1, _⟩
          ≤ ∑ a' : Fin T.A, v ⟨T.X + q.1 * T.A + a'.1, _⟩ :=
            Finset.single_le_sum (fun a' _ => hμ_nn q a') (Finset.mem_univ a)
        _ = 1 := hμ_sum q
  have hP_closed : IsClosed P_poly := by
    have heq : P_poly = ⋂ i : Fin m,
        { v : Fin d → ℝ | ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j ≤ (uvPolyRhs T i : ℝ) } := by
      ext v; simp [P_poly]
    rw [heq]; refine isClosed_iInter (fun i => isClosed_le ?_ continuous_const)
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  have hP_compact : IsCompact P_poly :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hP_closed hP_sub_box
  have htight_step : ∀ (k : ℕ) (v : Fin d → ℝ), v ∈ P_poly → m - (tight v).card ≤ k →
      ∃ vStar ∈ P_poly, obj vStar ≤ obj v ∧
        ∃ S : Finset (Fin m), S ⊆ tight vStar ∧ S.card = d ∧
          LinearIndependent ℝ (fun i : S => fun j : Fin d => (uvPolyRow T i.1 j : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro v hv hk
      have hTX := T.hX; have hTQ := T.hQ; have _hTA := T.hA
      have hcard_m : (tight v).card = m := by
        have := Finset.card_le_univ (tight v); rw [Fintype.card_fin] at this; omega
      exfalso
      have hmem0 : (⟨0, by omega⟩ : Fin m) ∈ tight v := by
        have heq : tight v = Finset.univ :=
          Finset.eq_univ_of_card (tight v) (by rw [hcard_m, Fintype.card_fin])
        rw [heq]; exact Finset.mem_univ _
      have hmemX : (⟨T.X, by omega⟩ : Fin m) ∈ tight v := by
        have heq : tight v = Finset.univ :=
          Finset.eq_univ_of_card (tight v) (by rw [hcard_m, Fintype.card_fin])
        rw [heq]; exact Finset.mem_univ _
      have h0 := (Finset.mem_filter.mp hmem0).2; have hX := (Finset.mem_filter.mp hmemX).2
      have h0_eq : ∑ j : Fin d, (uvPolyRow T ⟨0, by omega⟩ j : ℝ) * v j = -v ⟨0, by omega⟩ := by
        dsimp [uvPolyRow]; have hlt : 0 < T.X := T.hX; simp only [hlt]
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by
          have : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [this])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      have hX_eq : ∑ j : Fin d, (uvPolyRow T ⟨T.X, by omega⟩ j : ℝ) * v j = v ⟨0, by omega⟩ := by
        dsimp [uvPolyRow]; have hlt1 : ¬ T.X < T.X := by omega
        have hlt2 : T.X < 2 * T.X := by { omega }; simp only [hlt1, hlt2, Nat.sub_self]
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by
          have : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [this])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      have hr0 : (uvPolyRhs T ⟨0, by omega⟩ : ℝ) = 0 := by dsimp [uvPolyRhs]; simp [T.hX]
      have hrX : (uvPolyRhs T ⟨T.X, by omega⟩ : ℝ) = 1 := by
        dsimp [uvPolyRhs]; have hlt2 : T.X < 2 * T.X := by omega
        simp [hlt2]
      rw [h0_eq, hr0] at h0; rw [hX_eq, hrX] at hX; linarith
    | succ k ih =>
      intro v hv hk
      let indSets := (tight v).powerset.filter (fun S : Finset (Fin m) =>
        LinearIndependent ℝ (fun i : ↥S => fun j : Fin d => (uvPolyRow T i.1 j : ℝ)))
      have hind_ne : indSets.Nonempty := by
        let : IsEmpty (↥(∅ : Finset (Fin m))) := ⟨fun ⟨x, hx⟩ => Finset.notMem_empty x hx⟩
        exact ⟨∅, Finset.mem_filter.mpr
          ⟨Finset.empty_mem_powerset _, linearIndependent_empty_type⟩⟩
      obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image indSets Finset.card hind_ne
      have hB_sub : B ⊆ tight v := Finset.mem_powerset.mp (Finset.mem_filter.mp hB_mem).1
      have hB_ind : LinearIndependent ℝ (fun i : B => fun j : Fin d => (uvPolyRow T i.1 j : ℝ)) :=
        (Finset.mem_filter.mp hB_mem).2
      have hB_le_d : B.card ≤ d := by
        have := hB_ind.fintype_card_le_finrank
        simpa [Module.finrank_pi_fintype, Fintype.card_coe] using this
      by_cases hB_eq : B.card = d
      · exact ⟨v, hv, le_rfl, B, hB_sub, hB_eq, hB_ind⟩
      · have hB_lt : B.card < d := lt_of_le_of_ne hB_le_d hB_eq
        let eB : B ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
        let Mpad : Matrix (Fin d) (Fin d) ℝ := fun r j =>
          if hr : r.1 < B.card then (uvPolyRow T (eB.symm ⟨r.1, hr⟩).1 j : ℝ) else 0
        have hM_det0 : Mpad.det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero ⟨B.card, hB_lt⟩ (fun j => by dsimp [Mpad]; simp)
        obtain ⟨u0, hu0_ne, hu0_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hM_det0
        let u : Fin d → ℝ := if 0 ≤ obj u0 then -u0 else u0; have hu_ne : u ≠ 0 := by
          dsimp [u]; split_ifs with h
          · exact neg_ne_zero.mpr hu0_ne
          · exact hu0_ne
        have hu_obj : obj u ≤ 0 := by
          dsimp [u]; split_ifs with h
          · dsimp [obj]
            have heq : ∑ x : Fin T.X, p x * (-u0 ⟨x.1, by omega⟩) = -obj u0 := by
              dsimp [obj]; rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun x _ => by ring)
            rw [heq]; linarith
          · exact (le_of_not_ge h)
        have hu_B : ∀ i ∈ B, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j = 0 := by
          intro i hi; let r0 := eB ⟨i, hi⟩; have hr_lt : r0.1 < B.card := r0.2
          have hrow := congrFun hu0_mul ⟨r0.1, lt_trans hr_lt hB_lt⟩
          have hrow' : ∑ j : Fin d, Mpad ⟨r0.1, lt_trans hr_lt hB_lt⟩ j * u0 j = 0 := by
            simpa [Matrix.mulVec, dotProduct] using hrow
          have hM_eq : ∀ j : Fin d, Mpad ⟨r0.1, lt_trans hr_lt hB_lt⟩ j =
              (uvPolyRow T i j : ℝ) := by
            intro j; dsimp [Mpad]; simp [hr_lt]
            have he : (eB.symm ⟨r0.1, hr_lt⟩).1 = i := by
              have : eB.symm r0 = ⟨i, hi⟩ := eB.symm_apply_apply ⟨i, hi⟩
              exact congrArg Subtype.val this
            rw [he]
          simp_rw [hM_eq] at hrow'; dsimp [u]; split_ifs
          · have : ∑ j : Fin d, (uvPolyRow T i j : ℝ) * (-u0) j =
                -(∑ j : Fin d, (uvPolyRow T i j : ℝ) * u0 j) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun j _ => by simp [Pi.neg_apply])
            rw [this, hrow', neg_zero]
          · exact hrow'
        have hu_tight : ∀ i ∈ tight v, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j = 0 := by
          intro i hi; by_cases hiB : i ∈ B
          · exact hu_B i hiB
          · let B' := insert i B
            have hB'_sub : B' ⊆ tight v := Finset.insert_subset_iff.mpr ⟨hi, hB_sub⟩
            have hdep : ¬ LinearIndependent ℝ (fun r : B' =>
                fun j : Fin d => (uvPolyRow T r.1 j : ℝ)) := by
              intro hind'; have hmem' : B' ∈ indSets :=
                Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'_sub, hind'⟩
              have hcard_le := hB_max B' hmem'; rw [Finset.card_insert_of_notMem hiB] at hcard_le
              omega
            have hmem_span : (fun j : Fin d => (uvPolyRow T i j : ℝ)) ∈
                Submodule.span ℝ (Set.range (fun r : B =>
                  fun j : Fin d => (uvPolyRow T r.1 j : ℝ))) := by
              by_contra hnot; apply hdep
              let eIns : B' ≃ Option B :=
                { toFun := fun r => if hr : r.1 = i then none else some ⟨r.1, by
                    have := Finset.mem_insert.mp r.2; exact this.elim (fun h => absurd h hr) id⟩
                  invFun := fun o => match o with
                    | none => ⟨i, Finset.mem_insert_self i B⟩
                    | some r => ⟨r.1, Finset.mem_insert_of_mem r.2⟩
                  left_inv := fun r => by
                    by_cases hr : r.1 = i
                    · simp only [hr, ↓reduceDIte]; exact Subtype.ext hr.symm
                    · simp [hr], right_inv := fun o => match o with
                    | none => by simp
                    | some r => by
                      have hne : r.1 ≠ i := fun h => hiB (h ▸ r.2); simp [hne] }
              rw [← linearIndependent_equiv eIns.symm]
              have hrange : Set.range ((fun r : B' => fun j : Fin d => (uvPolyRow T r.1 j : ℝ)) ∘
                  eIns.symm ∘ some) =
                  Set.range (fun r : B => fun j : Fin d => (uvPolyRow T r.1 j : ℝ)) := by
                ext v; simp [eIns]
              rw [← hrange] at hnot
              exact linearIndependent_option.mpr ⟨hB_ind, hnot⟩
            obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_span
            have heq : (fun j : Fin d => (uvPolyRow T i j : ℝ)) =
                ∑ r ∈ c.support, c r • (fun j : Fin d => (uvPolyRow T r.1 j : ℝ)) := by
              simpa [Finsupp.sum] using hc.symm
            have hcalc : ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j =
                ∑ r ∈ c.support, c r * (∑ j : Fin d, (uvPolyRow T r.1 j : ℝ) * u j) := by
              calc ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j
                  = ∑ j : Fin d, (∑ r ∈ c.support, c r * (uvPolyRow T r.1 j : ℝ)) * u j := by
                    refine Finset.sum_congr rfl (fun j _ => ?_); have hj := congrFun heq j
                    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrArg (· * u j) hj
                _ = ∑ r ∈ c.support, c r * (∑ j : Fin d, (uvPolyRow T r.1 j : ℝ) * u j) := by
                    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun r _ =>
                      Finset.sum_congr rfl (fun j _ => by ring))
            rw [hcalc]; exact Finset.sum_eq_zero (fun r _ => by rw [hu_B r.1 r.2, mul_zero])
        let C_hit := Finset.univ.filter fun i : Fin m =>
          0 < ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j
        have hC_ne : C_hit.Nonempty := by
          by_contra hno
          have hall_le : ∀ i : Fin m, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j ≤ 0 := fun i => by
            by_contra hgt
            exact hno ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩⟩
          exact hu_ne (funext fun j => by
            by_contra hnj; obtain ⟨n, hn⟩ := exists_nat_gt (2 / |u j|)
            have hvn : (fun k => v k + (n : ℝ) * u k) ∈ P_poly := fun i => by
              have hdot : ∑ k : Fin d, (uvPolyRow T i k : ℝ) * (v k + (n : ℝ) * u k) =
                  (∑ k, (uvPolyRow T i k : ℝ) * v k) +
                  (n : ℝ) * ∑ k, (uvPolyRow T i k : ℝ) * u k := by
                calc ∑ k : Fin d, (uvPolyRow T i k : ℝ) * (v k + (n : ℝ) * u k)
                    = (∑ k, (uvPolyRow T i k : ℝ) * v k) +
                        ∑ k, (n : ℝ) * ((uvPolyRow T i k : ℝ) * u k) := by
                      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
                      exact Finset.sum_congr rfl fun k _ => by ring
                  _ = _ := by rw [← Finset.mul_sum]
              linarith [hv i, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (hall_le i)]
            have habs : |(n : ℝ) * u j| ≤ 1 := abs_le.mpr
              ⟨by linarith [(hP_sub_box hvn j (Set.mem_univ j)).1,
                (hP_sub_box hv j (Set.mem_univ j)).2],
               by linarith [(hP_sub_box hvn j (Set.mem_univ j)).2,
                (hP_sub_box hv j (Set.mem_univ j)).1]⟩
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at habs
            have h1 := mul_lt_mul_of_pos_right hn (abs_pos.mpr hnj)
            rw [div_mul_cancel₀ _ (abs_pos.mpr hnj).ne'] at h1; linarith)
        let stepVal : Fin m → ℝ := fun i =>
          ((uvPolyRhs T i : ℝ) - ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j) /
            (∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j)
        obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := Finset.exists_min_image C_hit stepVal hC_ne
        let tStar := stepVal iStar
        have hiStar_pos : 0 < ∑ j : Fin d, (uvPolyRow T iStar j : ℝ) * u j :=
          (Finset.mem_filter.mp hiStar_mem).2
        have hiStar_ntight : iStar ∉ tight v := fun h => by linarith [hu_tight iStar h]
        have hiStar_gap : 0 < (uvPolyRhs T iStar : ℝ) -
            ∑ j : Fin d, (uvPolyRow T iStar j : ℝ) * v j :=
          lt_of_le_of_ne (sub_nonneg.mpr (hv iStar)) fun h => hiStar_ntight
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
        have htStar_pos : 0 < tStar := div_pos hiStar_gap hiStar_pos
        let v' : Fin d → ℝ := fun j => v j + tStar * u j
        have hdot_row : ∀ i, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v' j =
            (∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j) +
            tStar * (∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j) := fun i => by
          dsimp [v']; simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        have hv'_mem : v' ∈ P_poly := fun i => by
          rw [hdot_row i]; by_cases hi : i ∈ C_hit
          · have hi_pos := (Finset.mem_filter.mp hi).2
            have hmul := mul_le_mul_of_nonneg_right (hiStar_min i hi) hi_pos.le
            change tStar * (∑ j, (uvPolyRow T i j : ℝ) * u j) ≤
              stepVal i * (∑ j, (uvPolyRow T i j : ℝ) * u j) at hmul
            dsimp [stepVal] at hmul; rw [div_mul_cancel₀ _ hi_pos.ne'] at hmul; linarith
          · have hi_np : ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j ≤ 0 := by
              by_contra hgt; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
            linarith [hv i, mul_nonpos_of_nonneg_of_nonpos htStar_pos.le hi_np]
        have hv'_obj : obj v' ≤ obj v := by
          have hdot : obj v' = obj v + tStar * obj u := by
            dsimp [obj, v']; simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
          rw [hdot]; nlinarith [htStar_pos.le, hu_obj]
        have htight_sub : tight v ⊆ tight v' := fun i hi => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hdot_row i, hu_tight i hi, mul_zero, add_zero]; exact
            (Finset.mem_filter.mp hi).2⟩
        have hiStar_tight' : iStar ∈ tight v' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hdot_row iStar]; change _ + stepVal iStar * _ = _
          dsimp [stepVal]; rw [div_mul_cancel₀ _ hiStar_pos.ne']; ring⟩
        have hcard_lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨htight_sub, fun h => hiStar_ntight (h ▸ hiStar_tight')⟩)
        obtain ⟨vStar, hvStar_mem, hvStar_obj, S, hS_sub, hS_card, hS_ind⟩ :=
          ih v' hv'_mem (by omega)
        exact ⟨vStar, hvStar_mem, le_trans hvStar_obj hv'_obj, S, hS_sub, hS_card, hS_ind⟩
  obtain ⟨vStar, hvStar_mem, hvStar_obj, S, hS_sub, hS_card, hS_ind⟩ :=
    htight_step m v0 hv0_mem (Nat.sub_le m _)
  have hdet_of_eqv : ∀ e : Fin d ≃ S,
      Matrix.det (fun i j : Fin d => uvPolyRow T (e i).1 j) ≠ 0 := fun e h0 => by
    let M0_Q : Matrix (Fin d) (Fin d) ℚ := fun i j => uvPolyRow T (e i).1 j
    let M0 : Matrix (Fin d) (Fin d) ℝ := M0_Q.map (Rat.castHom ℝ)
    have hM0_det : M0.det = 0 := by
      have hmap : M0.det = (Rat.castHom ℝ) M0_Q.det := (RingHom.map_det (Rat.castHom ℝ) M0_Q).symm
      rw [hmap, h0, map_zero]
    rw [← Matrix.det_transpose] at hM0_det
    obtain ⟨w, hw_ne, hw_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hM0_det
    have hind' := (linearIndependent_equiv e).mpr hS_ind
    have hsum_w : ∑ i : Fin d, w i • (fun j : Fin d => (uvPolyRow T (e i).1 j : ℝ)) = 0 := by
      ext j; have hj := congrFun hw_mul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      change ∑ i : Fin d, (uvPolyRow T (e i).1 j : ℝ) * w i = 0 at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    exact hw_ne (funext ((Fintype.linearIndependent_iff.mp hind') w hsum_w))
  let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let M_Q : Matrix (Fin d) (Fin d) ℚ := fun i j => uvPolyRow T (eS i).1 j
  let r_Q : Fin d → ℚ := fun i => uvPolyRhs T (eS i).1
  let M_R : Matrix (Fin d) (Fin d) ℝ := M_Q.map (Rat.castHom ℝ)
  have hM_Q_det : M_Q.det ≠ 0 := hdet_of_eqv eS; have hM_R_det : M_R.det ≠ 0 := by
    have heq : M_R.det = ((Rat.castHom ℝ) M_Q.det) := (RingHom.map_det (Rat.castHom ℝ) M_Q).symm
    rw [heq]; exact Rat.cast_ne_zero.mpr hM_Q_det
  let v_Q : Fin d → ℚ := (M_Q.det)⁻¹ • Matrix.mulVec M_Q.adjugate r_Q
  have hv_Q_eq : (fun j : Fin d => (v_Q j : ℝ)) = vStar := by
    have hMul_Q : Matrix.mulVec M_Q v_Q = r_Q := by
      dsimp [v_Q]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hM_Q_det, one_smul]
    have hMul_R : Matrix.mulVec M_R (fun j => (v_Q j : ℝ)) = (fun i => (r_Q i : ℝ)) := by
      ext i; simpa [Matrix.mulVec, dotProduct, M_R] using
        congrArg (Rat.castHom ℝ) (congrFun hMul_Q i)
    have hvStar_eq : Matrix.mulVec M_R vStar = (fun i => (r_Q i : ℝ)) := by
      ext i
      change ∑ j : Fin d, (uvPolyRow T (eS i).1 j : ℝ) * vStar j = (r_Q i : ℝ)
      exact (Finset.mem_filter.mp (hS_sub (eS i).2)).2
    have hdiff : Matrix.mulVec M_R ((fun j => (v_Q j : ℝ)) - vStar) = 0 := by
      rw [Matrix.mulVec_sub, hMul_R, hvStar_eq, sub_self]
    have hadj := congrArg (Matrix.mulVec M_R.adjugate) hdiff
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    ext j; have hj := congrFun hadj j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hj
    have hj' := hj.resolve_left hM_R_det; dsimp at hj'; linarith
  have hv_Q_feas : ∀ i : Fin m, ∑ j : Fin d, uvPolyRow T i j * v_Q j ≤ uvPolyRhs T i :=
    fun i => by have hR := hvStar_mem i; rw [← hv_Q_eq] at hR; dsimp only at hR; exact_mod_cast hR
  let l_cand : Fin T.X → ℚ := fun x => v_Q ⟨x.1, by omega⟩
  have hl_mem : l_cand ∈ guardCols T := by
    dsimp [guardCols]; refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card⟩, ?_⟩)
    have hS_eq : S.card = T.X + T.Q * T.A := hS_card
    rw [dite_eq_left_of_eq_true (eq_true hS_eq)]
    change (if M_Q.det ≠ 0 then
        if ∀ i : Fin m, ∑ j : Fin d, uvPolyRow T i j * v_Q j ≤ uvPolyRhs T i then
          l_cand
        else (fun _ => 1)
      else (fun _ => 1)) = l_cand
    split_ifs with hdet hfeas
    · rfl
    · exact absurd hv_Q_feas hfeas
    · exact absurd hM_Q_det hdet
  refine ⟨l_cand, hl_mem, ?_⟩
  have hobj_eq : ∑ x : Fin T.X, p x * (l_cand x : ℝ) = obj vStar := by
    dsimp [l_cand, obj]; refine Finset.sum_congr rfl (fun x _ => ?_); rw [← hv_Q_eq]
  have hv0_obj : obj v0 = ∑ x : Fin T.X, p x * l0 (fun _ => x) := by
    dsimp [obj, v0]; refine Finset.sum_congr rfl (fun x _ => ?_)
    have hx : (⟨x.1, by omega⟩ : Fin d).1 < T.X := x.2; simp [hx]
  linarith
private lemma isProbDist_convex (n : ℕ) : Convex ℝ { q : Fin n → ℝ | IsProbDist q } :=
  fun a ha b hb c1 c2 hc1 hc2 hsum =>
  ⟨fun i => add_nonneg (mul_nonneg hc1 (ha.1 i)) (mul_nonneg hc2 (hb.1 i)), by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ha.2, hb.2]; linarith⟩
private lemma isProbDist_isCompact (n : ℕ) : IsCompact { q : Fin n → ℝ | IsProbDist q } := by
  have hc : IsClosed { q : Fin n → ℝ | IsProbDist q } := by
    have heq : { q : Fin n → ℝ | IsProbDist q } =
        (⋂ i : Fin n, { q : Fin n → ℝ | 0 ≤ q i }) ∩
          { q : Fin n → ℝ | ∑ i : Fin n, q i = 1 } := by
      ext q; simp [IsProbDist]
    rw [heq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)
  exact (isCompact_univ_pi fun _ =>
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).of_isClosed_subset hc
    fun q hq i _ => ⟨hq.1 i, isProbDist_le_one hq i⟩
private lemma polytope_dominates_of_dual_min {X A : ℕ} (hX : 0 < X) (hA : 0 < A)
    (v : Fin A → Fin X → ℝ) (y : Fin X → ℝ)
    (hdual : ∀ r : Fin X → ℝ, IsProbDist r → ∃ a : Fin A, ∑ x, r x * v a x ≤ ∑ x, r x * y x) :
    ∃ μ : Fin A → ℝ, IsProbDist μ ∧ ∀ x : Fin X, ∑ a : Fin A, μ a * v a x ≤ y x := by
  let Xs : Set (Fin A → ℝ) := { μ | IsProbDist μ }; let Ys : Set (Fin X → ℝ) := { r | IsProbDist r }
  let Φ : (Fin A → ℝ) → (Fin X → ℝ) → ℝ := fun μ r =>
    ∑ x : Fin X, r x * ((∑ a : Fin A, μ a * v a x) - y x)
  have hXne : Xs.Nonempty := ⟨fun a => if a = ⟨0, hA⟩ then 1 else 0,
    fun a => by dsimp; split_ifs <;> norm_num, by simp⟩
  have hYne : Ys.Nonempty := ⟨fun x => if x = ⟨0, hX⟩ then 1 else 0,
    fun x => by dsimp; split_ifs <;> norm_num, by simp⟩
  have hcont_r : ∀ r, Continuous (fun μ => Φ μ r) := fun r => continuous_finsetSum _ (fun x _ =>
    continuous_const.mul ((continuous_finsetSum _ (fun a _ =>
      (continuous_apply a).mul continuous_const)).sub continuous_const))
  have hcont_μ : ∀ μ, Continuous (fun r => Φ μ r) := fun μ =>
    continuous_finsetSum _ (fun x _ => (continuous_apply x).mul continuous_const)
  have hlin_μ : ∀ r, QuasiconvexOn ℝ Xs (fun μ => Φ μ r) := fun r =>
    (ConvexOn.quasiconvexOn ⟨isProbDist_convex A, fun μ1 _ μ2 _ c1 c2 _ _ hsum => le_of_eq (by
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht : ∀ x : Fin X, r x * ((∑ a : Fin A, (c1 * μ1 a + c2 * μ2 a) * v a x) - y x) =
          c1 * (r x * ((∑ a : Fin A, μ1 a * v a x) - y x)) +
          c2 * (r x * ((∑ a : Fin A, μ2 a * v a x) - y x)) := fun x => by
        have h1 : y x = (c1 + c2) * y x := by rw [hsum, one_mul]
        have h2 : ∑ a : Fin A, (c1 * μ1 a + c2 * μ2 a) * v a x =
            c1 * (∑ a, μ1 a * v a x) + c2 * (∑ a, μ2 a * v a x) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [h2]; (conv_lhs => rw [h1]); ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum])⟩)
  have hlin_r : ∀ μ, QuasiconcaveOn ℝ Ys (fun r => Φ μ r) := fun μ =>
    (ConcaveOn.quasiconcaveOn ⟨isProbDist_convex X, fun r1 _ r2 _ c1 c2 _ _ _ => le_of_eq (by
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum])⟩)
  obtain ⟨μS, hμS, rS, hrS, hsad⟩ := Sion.exists_isSaddlePointOn hXne (isProbDist_convex A)
    (isProbDist_isCompact A) (fun r _ => (hcont_r r).continuousOn.lowerSemicontinuousOn)
    (fun r _ => hlin_μ r) (isProbDist_convex X) hYne (isProbDist_isCompact X)
    (fun μ _ => (hcont_μ μ).continuousOn.upperSemicontinuousOn) (fun μ _ => hlin_r μ)
  obtain ⟨x0, _, hx0⟩ := Finset.exists_max_image Finset.univ
    (fun x : Fin X => (∑ a : Fin A, μS a * v a x) - y x) (fin_univ_nonempty hX)
  let rx0 : Fin X → ℝ := fun x => if x = x0 then 1 else 0
  have hrx0 : rx0 ∈ Ys := ⟨fun x => by dsimp [rx0]; split_ifs <;> norm_num, by simp [rx0]⟩
  obtain ⟨a0, ha0⟩ := hdual rS hrS; let μ0 : Fin A → ℝ := fun a => if a = a0 then 1 else 0
  have hμ0 : μ0 ∈ Xs := ⟨fun a => by dsimp [μ0]; split_ifs <;> norm_num, by simp [μ0]⟩
  have hΦ_le : Φ μ0 rS ≤ 0 := by
    dsimp [Φ, μ0]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have heq : (∑ x, rS x * ∑ a, (if a = a0 then (1 : ℝ) else 0) * v a x) =
        ∑ x, rS x * v a0 x := Finset.sum_congr rfl (fun x _ => by simp)
    rw [heq]; linarith
  have hmax_le0 : Φ μS rx0 ≤ 0 :=
    le_trans (hsad μS hμS rx0 hrx0) (le_trans (hsad μ0 hμ0 rS hrS) hΦ_le)
  have hrx0_eq : Φ μS rx0 = (∑ a : Fin A, μS a * v a x0) - y x0 := by dsimp [Φ, rx0]; simp
  exact ⟨μS, hμS, fun x => by have := hx0 x (Finset.mem_univ x); linarith⟩
lemma gHat_eq_inf_guardCols (T : LossTable) (p : Fin T.X → ℝ) (hp : IsProbDist p) :
    gHat T p = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨fun _ => 1, one_mem_guardCols T⟩⟩)
      (fun l : guardCols T => ∑ x : Fin T.X, p x * (l.1 x : ℝ)) := by
  classical
  let G_set : Finset (guardCols T) := Finset.univ
  have hG_ne : G_set.Nonempty := ⟨⟨fun _ => 1, one_mem_guardCols T⟩, Finset.mem_univ _⟩
  let m0 := G_set.inf' hG_ne (fun l : guardCols T => ∑ x : Fin T.X, p x * (l.1 x : ℝ))
  apply le_antisymm
  · obtain ⟨lStar, _, hlStar⟩ := Finset.exists_mem_eq_inf' hG_ne
      (fun l : guardCols T => ∑ x : Fin T.X, p x * (l.1 x : ℝ))
    change gHat T p ≤ m0; dsimp [m0]; rw [hlStar]
    have huv := (guardCols_isUpperVector T lStar.1 lStar.2).2
    refine csSup_le (by
      refine ⟨g T p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => p,
        ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp, fun _ => by simp⟩, ?_⟩; simp) ?_
    rintro v ⟨n, hn, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
    let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X :=
      { toFun := fun w => w 0, invFun := fun x _ => x,
        left_inv := fun w => funext fun t => by rw [word_pnat1_eq0 w t],
        right_inv := fun _ => rfl }
    have hstep : ∀ i : Fin n, g T (ps i) ≤ ∑ x : Fin T.X, ps i x * (lStar.1 x : ℝ) := fun i => by
      let μ : Word T.X (1 : ℕ+).1 → ℝ := fun w => ps i (w 0)
      have hμ : IsProbDist μ := ⟨fun w => (hps i).1 (w 0),
        (Fintype.sum_equiv e1 _ (ps i) (fun _ => rfl)).trans (hps i).2⟩
      have hupp := huv.2.2 μ hμ; rw [ch05_fin_sum_pnat_one] at hupp
      have hmarg : (fun x => ∑ w : Word T.X (1 : ℕ+).1, if w 0 = x then μ w else 0) = ps i := by
        ext x; let wx : Word T.X (1 : ℕ+).1 := fun _ => x
        rw [Finset.sum_eq_single wx (fun w _ hw => by
          simp [show w 0 ≠ x from fun h =>
            hw (funext fun t => (word_pnat1_eq0 w t).trans h)])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp [μ, wx]
      rw [hmarg] at hupp
      exact le_trans hupp (le_of_eq (Fintype.sum_equiv e1 (fun w => μ w * (lStar.1 (w 0) : ℝ))
        (fun x => ps i x * (lStar.1 x : ℝ)) (fun _ => rfl)))
    calc ∑ i : Fin n, lam i * g T (ps i)
        ≤ ∑ i : Fin n, lam i * ∑ x : Fin T.X, ps i x * (lStar.1 x : ℝ) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hstep i) (hlam.1 i))
      _ = ∑ x : Fin T.X, (∑ i : Fin n, lam i * ps i x) * (lStar.1 x : ℝ) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ x : Fin T.X, p x * (lStar.1 x : ℝ) := by
          refine Finset.sum_congr rfl (fun x _ => by rw [hsplit x])
  · by_contra hlt
    have hm0_gt : gHat T p < m0 := lt_of_not_ge hlt; let E := (Fin T.X → ℝ) × ℝ
    let K : Set E := { pt | IsProbDist pt.1 ∧ 0 ≤ pt.2 ∧ pt.2 ≤ gHat T pt.1 }; let nK := T.X + 1
    let D_box : Set ((Fin nK → ℝ) × (Fin nK → Fin T.X → ℝ) × ℝ) :=
      { tr | (∀ i, 0 ≤ tr.1 i ∧ tr.1 i ≤ 1) ∧ ∑ i, tr.1 i = 1 ∧
        (∀ i x, 0 ≤ tr.2.1 i x ∧ tr.2.1 i x ≤ 1) ∧ (∀ i, ∑ x, tr.2.1 i x = 1) ∧
        0 ≤ tr.2.2 ∧ tr.2.2 ≤ ∑ i, tr.1 i * g T (tr.2.1 i) }
    have hg_cont : Continuous (g T) := by
      refine finset_sup'_continuous Finset.univ (fin_univ_nonempty T.hQ)
        (fun q p => h_q T p q) (fun q _ => ?_)
      have hneg : Continuous (fun p : Fin T.X → ℝ => Finset.univ.sup'
          (fin_univ_nonempty T.hA) (fun a => -(∑ x : Fin T.X, p x * (T.c x q a : ℝ)))) :=
        finset_sup'_continuous Finset.univ (fin_univ_nonempty T.hA) _ (fun a _ =>
          (continuous_finsetSum _ (fun x _ => (continuous_apply x).mul continuous_const)).neg)
      have heq : (fun p : Fin T.X → ℝ => h_q T p q) = fun p => -(Finset.univ.sup'
          (fin_univ_nonempty T.hA) (fun a => -(∑ x : Fin T.X, p x * (T.c x q a : ℝ)))) := by
        funext p; apply le_antisymm
        · rw [le_neg]; refine Finset.sup'_le _ _ (fun a _ => ?_)
          rw [le_neg, neg_neg]; exact Finset.inf'_le _ (Finset.mem_univ a)
        · refine Finset.le_inf' _ _ (fun a _ => ?_)
          rw [neg_le]; exact Finset.le_sup' (fun a' => -(∑ x, p x * (T.c x q a' : ℝ)))
            (Finset.mem_univ a)
      rw [heq]; exact hneg.neg
    have hD_closed : IsClosed D_box := by
      let c1 := fun (i : Fin nK) (tr : (Fin nK → ℝ) × (Fin nK → Fin T.X → ℝ) × ℝ) => tr.1 i
      let c2 := fun (i : Fin nK) (tr : (Fin nK → ℝ) × (Fin nK → Fin T.X → ℝ) × ℝ) => tr.2.1 i
      have hc1 : ∀ i, Continuous (c1 i) := fun i => (continuous_apply i).comp continuous_fst
      have hc2 : ∀ i, Continuous (c2 i) := fun i =>
        (continuous_apply i).comp (continuous_fst.comp continuous_snd)
      have heq : D_box =
          (⋂ i : Fin nK, { tr | 0 ≤ c1 i tr } ∩ { tr | c1 i tr ≤ 1 }) ∩
          ({ tr | ∑ i : Fin nK, c1 i tr = 1 } ∩
          ((⋂ i : Fin nK, ⋂ x : Fin T.X,
              { tr | 0 ≤ c2 i tr x } ∩ { tr | c2 i tr x ≤ 1 }) ∩
          ((⋂ i : Fin nK, { tr | ∑ x : Fin T.X, c2 i tr x = 1 }) ∩
          ({ tr | 0 ≤ tr.2.2 } ∩
           { tr | tr.2.2 ≤ ∑ i : Fin nK, c1 i tr * g T (c2 i tr) })))) := by
        ext tr; simp [D_box, c1, c2]
      rw [heq]
      refine (isClosed_iInter fun i => (isClosed_le continuous_const (hc1 i)).inter
        (isClosed_le (hc1 i) continuous_const)).inter <|
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => hc1 i) continuous_const).inter <|
        (isClosed_iInter fun i => isClosed_iInter fun x =>
          (isClosed_le continuous_const ((continuous_apply x).comp (hc2 i))).inter
          (isClosed_le ((continuous_apply x).comp (hc2 i)) continuous_const)).inter <|
        (isClosed_iInter fun i => isClosed_eq (continuous_finsetSum Finset.univ fun x _ =>
          (continuous_apply x).comp (hc2 i)) continuous_const).inter <|
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
        (isClosed_le (continuous_snd.comp continuous_snd)
          (continuous_finsetSum Finset.univ fun i _ => (hc1 i).mul (hg_cont.comp (hc2 i))))
    have hD_compact : IsCompact D_box :=
      ((isCompact_univ_pi fun _ => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).prod
        ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
          (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))).prod
          (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))).of_isClosed_subset hD_closed
        fun tr htr => ⟨fun i _ => htr.1 i, ⟨fun i _ x _ => htr.2.2.1 i x, htr.2.2.2.2.1,
          le_trans htr.2.2.2.2.2
            (le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (g_le_one T ⟨fun x => (htr.2.2.1 i x).1, htr.2.2.2.1 i⟩) (htr.1 i).1)
              (le_of_eq (by simpa [mul_one] using htr.2.1)))⟩⟩
    have hproj1_cont : Continuous
        (fun tr : (Fin nK → ℝ) × (Fin nK → Fin T.X → ℝ) × ℝ =>
          fun x => ∑ i : Fin nK, tr.1 i * tr.2.1 i x) :=
      continuous_pi fun x => continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul
          ((continuous_apply x).comp ((continuous_apply i).comp
            (continuous_fst.comp continuous_snd)))
    let projE : ((Fin nK → ℝ) × (Fin nK → Fin T.X → ℝ) × ℝ) → E :=
      fun tr => (fun x => ∑ i : Fin nK, tr.1 i * tr.2.1 i x, tr.2.2)
    have hproj_cont : Continuous projE := hproj1_cont.prodMk (continuous_snd.comp continuous_snd)
    have hK_eq_img : K = projE '' D_box := by
      ext pt; constructor
      · rintro ⟨hpt1, hpt2_0, hpt2_le⟩
        let D_p := D_box ∩ { tr | (fun x => ∑ i : Fin nK, tr.1 i * tr.2.1 i x) = pt.1 }
        have hDp_comp : IsCompact D_p :=
          hD_compact.of_isClosed_subset
            (hD_compact.isClosed.inter (isClosed_eq hproj1_cont continuous_const))
            Set.inter_subset_left
        have hDp_ne : D_p.Nonempty := by
          refine ⟨(fun i => if i.1 = 0 then 1 else 0, fun _ => pt.1, 0),
            ⟨fun i => by dsimp; split_ifs <;> norm_num, by simp, fun _ x => ⟨hpt1.1 x,
              isProbDist_le_one hpt1 x⟩, fun _ => hpt1.2, le_rfl, by
              simp [g_nonneg T hpt1.1]⟩, funext fun x => by simp⟩
        obtain ⟨tr_m, htr_m_mem, htr_m_max⟩ := hDp_comp.exists_isMaxOn hDp_ne
          (continuous_snd.comp continuous_snd).continuousOn
        have hsup_eq : gHat T pt.1 ≤ ∑ i : Fin nK, tr_m.1 i * g T (tr_m.2.1 i) := by
          refine csSup_le (by
            refine ⟨g T pt.1, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1,
              fun _ => pt.1, ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hpt1,
                fun _ => by simp⟩, by simp⟩) ?_
          rintro v ⟨n, hn, hn_le, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
          let lam' : Fin nK → ℝ := fun i => if h : i.1 < n then lam ⟨i.1, h⟩ else 0
          let ps' : Fin nK → Fin T.X → ℝ := fun i => if h : i.1 < n then ps ⟨i.1, h⟩ else pt.1
          have hpad_sum : ∀ (fK : Fin nK → ℝ) (fn : Fin n → ℝ),
              (∀ (i : Fin nK) (h : i.1 < n), fK i = fn ⟨i.1, h⟩) →
              (∀ i : Fin nK, ¬ i.1 < n → fK i = 0) → ∑ i : Fin nK, fK i = ∑ i : Fin n, fn i :=
            fun fK fn h1 h0 => by
            rw [← Finset.sum_filter_of_ne (p := fun i : Fin nK => i.1 < n)
              (fun i _ hne => by by_contra hi; exact hne (h0 i hi))]
            exact (Finset.sum_bij (fun i _ => ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩)
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ => (h1 ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ i.2).symm)).symm
          let v0 := ∑ i : Fin nK, lam' i * g T (ps' i)
          have htr_cand : (lam', ps', v0) ∈ D_p := ⟨⟨fun i => by
              by_cases h : i.1 < n <;> simp [lam', h, hlam.1, isProbDist_le_one hlam],
            by rw [hpad_sum lam' lam (fun i h => by simp [lam', h])
              (fun i h => by simp [lam', h]), hlam.2],
            fun i x => by by_cases h : i.1 < n <;>
              simp [ps', h, (hps _).1 x, isProbDist_le_one (hps _), hpt1.1 x,
                isProbDist_le_one hpt1],
            fun i => by by_cases h : i.1 < n <;> simp [ps', h, (hps _).2, hpt1.2],
            show 0 ≤ v0 from Finset.sum_nonneg fun (i : Fin nK) _ => mul_nonneg
              (by by_cases h : i.1 < n <;> simp [lam', h, hlam.1])
              (g_nonneg T fun x => by
                by_cases h : i.1 < n <;> simp [ps', h, (hps _).1 x, hpt1.1 x]), le_rfl⟩,
            funext fun x => by
              rw [hpad_sum (fun i => lam' i * ps' i x) (fun i => lam i * ps i x)
                (fun i h => by simp [lam', ps', h]) (fun i h => by simp [lam', h]), hsplit x]⟩
          have hv0_eq := hpad_sum (fun i => lam' i * g T (ps' i)) (fun i => lam i * g T (ps i))
            (fun i h => by simp [lam', ps', h]) (fun i h => by simp [lam', h])
          have hmax_tr := htr_m_max htr_cand; dsimp [v0] at hmax_tr
          linarith [hv0_eq, hmax_tr, htr_m_mem.1.2.2.2.2.2]
        refine ⟨(tr_m.1, tr_m.2.1, pt.2),
          ⟨htr_m_mem.1.1, htr_m_mem.1.2.1, htr_m_mem.1.2.2.1, htr_m_mem.1.2.2.2.1,
            hpt2_0, le_trans hpt2_le hsup_eq⟩, ?_⟩
        ext <;> [exact congrFun htr_m_mem.2 _; rfl]
      · rintro ⟨tr, htr, rfl⟩
        refine ⟨⟨fun x => by dsimp [projE]; exact Finset.sum_nonneg (fun i _ => mul_nonneg
          (htr.1 i).1 (htr.2.2.1 i x).1), ?_⟩, htr.2.2.2.2.1, ?_⟩
        · dsimp [projE]; rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, htr.2.2.2.1, mul_one, htr.2.1]
        · have hsplit : IsConcaveSplit T (fun x => ∑ i, tr.1 i * tr.2.1 i x) tr.1 tr.2.1 :=
            ⟨Nat.succ_pos T.X, ⟨fun i => (htr.1 i).1, htr.2.1⟩,
              fun i => ⟨fun x => (htr.2.2.1 i x).1, htr.2.2.2.1 i⟩, fun _ => rfl⟩
          exact le_trans htr.2.2.2.2.2
            (sum_mul_g_le_gHat T nK (Nat.succ_pos T.X) tr.1 tr.2.1 hsplit)
    have hK_closed : IsClosed K := by rw [hK_eq_img]; exact (hD_compact.image hproj_cont).isClosed
    have hK_conv : Convex ℝ K := by
      rintro ⟨p1, t1⟩ ⟨hp1, ht1_0, ht1_le⟩ ⟨p2, t2⟩ ⟨hp2, ht2_0, ht2_le⟩ c1 c2 hc1 hc2 hsum
      have hp_comb : IsProbDist (c1 • p1 + c2 • p2) := by
        refine ⟨fun x => add_nonneg (mul_nonneg hc1 (hp1.1 x)) (mul_nonneg hc2 (hp2.1 x)), ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp1.2, hp2.2]; linarith
      refine ⟨hp_comb, add_nonneg (mul_nonneg hc1 ht1_0) (mul_nonneg hc2 ht2_0), ?_⟩
      let lam2 : Fin 2 → ℝ := ![c1, c2]; let ps2 : Fin 2 → Fin T.X → ℝ := ![p1, p2]
      have hsplit2 : IsConcaveSplit T (c1 • p1 + c2 • p2) lam2 ps2 := by
        refine ⟨by decide, ⟨fun i => by fin_cases i <;> [exact hc1; exact hc2], by
          rw [Fin.sum_univ_two]; exact hsum⟩, fun i => by fin_cases i <;> [exact hp1; exact hp2],
          fun x => by rw [Fin.sum_univ_two]; rfl⟩
      have hconc := gHat_isConcave T (by decide : 0 < 2) hsplit2; rw [Fin.sum_univ_two] at hconc
      dsimp [lam2, ps2] at hconc
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left ht1_le hc1)
        (mul_le_mul_of_nonneg_left ht2_le hc2)) hconc
    have hnot_mem : (p, m0) ∉ K := fun h => by linarith [h.2.2]
    obtain ⟨f, u_sep, hsep_p, hsep_K⟩ :=
      geometric_hahn_banach_point_closed hK_conv hK_closed hnot_mem
    have hf_p : (p, gHat T p) ∈ K := ⟨hp, gHat_nonneg T hp, le_rfl⟩
    have hf_eq : ∀ q t, f (q, t) = (∑ x : Fin T.X, q x * f (Pi.single x 1, 0)) + t * f (0, 1) := by
      intro q t
      have hq_sum : q = ∑ x : Fin T.X, q x • Pi.single x (1 : ℝ) := by
        ext x; simp [Finset.sum_apply, Pi.single_apply]
      have hlin : (∑ x : Fin T.X, q x • (Pi.single x (1 : ℝ), (0 : ℝ))) =
          (∑ x : Fin T.X, q x • Pi.single x (1 : ℝ), (0 : ℝ)) := by
        induction (Finset.univ : Finset (Fin T.X)) using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ih, Prod.smul_mk, smul_zero,
            Prod.mk_add_mk, add_zero]
      have hdec : (q, t) = (∑ x : Fin T.X, q x • (Pi.single x 1, (0 : ℝ))) +
          t • ((0 : Fin T.X → ℝ), (1 : ℝ)) := by
        rw [hlin, ← hq_sum]; ext <;> simp
      conv_lhs => rw [hdec]; rw [map_add, map_sum, map_smul]
      congr 1; refine Finset.sum_congr rfl (fun x _ => by rw [map_smul, smul_eq_mul])
    have hneg_alpha : 0 < -f (0, 1) := by
      have h1 := hsep_p; have h2 := hsep_K (p, gHat T p) hf_p
      rw [hf_eq p m0] at h1; rw [hf_eq p (gHat T p)] at h2; nlinarith [hm0_gt]
    let α := -f (0, 1); let l0 : Fin T.X → ℝ := fun x => (f (Pi.single x 1, 0) - u_sep) / α
    have hl0_nn : ∀ x, 0 ≤ l0 x := by
      intro x; have hxK : (Pi.single x (1 : ℝ), (0 : ℝ)) ∈ K :=
        ⟨⟨fun y => by by_cases h : y = x <;> simp [h], by simp⟩, le_rfl,
          gHat_nonneg T ⟨fun y => by by_cases h : y = x <;> simp [h], by simp⟩⟩
      have hx_sep := hsep_K _ hxK; rw [hf_eq] at hx_sep
      have hsum_single : ∑ y : Fin T.X, (Pi.single x (1 : ℝ) : Fin T.X → ℝ) y *
          f (Pi.single y 1, 0) = f (Pi.single x 1, 0) := by
        rw [Finset.sum_eq_single x (fun y _ hy => by simp [Pi.single_eq_of_ne hy])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      rw [hsum_single, zero_mul, add_zero] at hx_sep
      dsimp [l0]; exact div_nonneg (sub_nonneg.mpr hx_sep.le) hneg_alpha.le
    have hrhs_eq : ∀ q : Fin T.X → ℝ, IsProbDist q →
        (∑ x : Fin T.X, q x * f (Pi.single x 1, 0)) - u_sep = α * ∑ x : Fin T.X, q x * l0 x :=
      fun q hq => by
      dsimp [l0, α]; rw [Finset.mul_sum]
      calc (∑ x, q x * f (Pi.single x 1, 0)) - u_sep
          = ∑ x, (q x * f (Pi.single x 1, 0) - q x * u_sep) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
        _ = ∑ x, (-f (0, 1)) * (q x * ((f (Pi.single x 1, 0) - u_sep) / (-f (0, 1)))) :=
            Finset.sum_congr rfl (fun x _ => by field_simp [show f (0, 1) ≠ 0 by linarith])
    have hl0_dom : ∀ q : Fin T.X → ℝ, IsProbDist q → g T q ≤ ∑ x : Fin T.X, q x * l0 x :=
      fun q hq => by
      have hq_sep := hsep_K (q, gHat T q) ⟨hq, gHat_nonneg T hq, le_rfl⟩; rw [hf_eq] at hq_sep
      have hle_sum : gHat T q * α < α * ∑ x : Fin T.X, q x * l0 x := by
        rw [← hrhs_eq q hq]; dsimp [α]; linarith
      exact le_trans (g_le_gHat T hq) (by nlinarith [hneg_alpha] : gHat T q ≤ _)
    have hl0_at_p : ∑ x : Fin T.X, p x * l0 x < m0 := by
      have hp_sep := hsep_p; rw [hf_eq] at hp_sep
      have hmul : α * ∑ x : Fin T.X, p x * l0 x < α * m0 := by
        rw [← hrhs_eq p hp]; dsimp [α]; linarith
      nlinarith [hneg_alpha]
    let l1 : Fin T.X → ℝ := fun x => min 1 (l0 x)
    have hl1_uv : IsUpperVector T 1 (fun w => l1 (w 0)) := by
      refine (upperVector_duality T 1 (fun w => l1 (w 0))).mpr
        ⟨fun w => le_min zero_le_one (hl0_nn (w 0)),
          fun w => by
            dsimp [l1]; simp only [ch05_pnat_one_val, Nat.cast_one]
            exact min_le_left 1 (l0 (w 0)), ?_⟩
      have h_for_q : ∀ q : Fin T.Q, ∃ μ : Simplex T.A T.hA,
          ∀ x : Fin T.X, ∑ a : Fin T.A, μ.probs a * (T.c x q a : ℝ) ≤ l1 x := fun q => by
        obtain ⟨μS, hμS, hle⟩ := polytope_dominates_of_dual_min T.hX T.hA
          (fun a x => (T.c x q a : ℝ)) l0 (fun r hr => by
            have hg_r := hl0_dom r hr
            have hhq := Finset.le_sup' (fun q' => h_q T r q') (Finset.mem_univ q)
            obtain ⟨a0, _, ha0⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty T.hA)
              (fun a : Fin T.A => ∑ x : Fin T.X, r x * (T.c x q a : ℝ))
            dsimp [g, h_q] at hg_r; dsimp [h_q] at hhq; exact ⟨a0, by linarith⟩)
        exact ⟨⟨μS, hμS.1, hμS.2⟩, fun x => le_min (by
          calc ∑ a : Fin T.A, μS a * (T.c x q a : ℝ) ≤ ∑ a : Fin T.A, μS a * 1 :=
                Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                  (by exact_mod_cast (T.h_bounds x q a).2) (hμS.1 a))
            _ = 1 := by simp [hμS.2]) (hle x)⟩
      refine ⟨fun q _ => Classical.choose (h_for_q (q 0)), fun u q => ?_⟩
      rw [ch05_fin_sum_pnat_one]; exact Classical.choose_spec (h_for_q (q 0)) (u 0)
    obtain ⟨l_cand, hl_cand_mem, hl_cand_le⟩ := exists_guardCol_le_upperVector T p hp _ hl1_uv
    have hm0_le_cand : m0 ≤ ∑ x : Fin T.X, p x * (l_cand x : ℝ) :=
      Finset.inf'_le (fun l : guardCols T => ∑ x : Fin T.X, p x * (l.1 x : ℝ))
        (Finset.mem_univ (⟨l_cand, hl_cand_mem⟩ : guardCols T))
    have hl1_le_l0 : ∑ x : Fin T.X, p x * l1 x ≤ ∑ x : Fin T.X, p x * l0 x :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (min_le_right 1 _) (hp.1 x))
    have hcand : ∑ x : Fin T.X, p x * (l_cand x : ℝ) ≤ ∑ x : Fin T.X, p x * l0 x := by
      simpa using le_trans hl_cand_le hl1_le_l0
    have hm0_lt_m0 : m0 < m0 := lt_of_le_of_lt (le_trans hm0_le_cand hcand) hl0_at_p
    exact lt_irrefl m0 hm0_lt_m0
lemma gHat_dirac_zero (T : LossTable) (x0 : Fin T.X) :
    gHat T (fun x => if x = x0 then 1 else 0) = 0 := by
  let dx : Fin T.X → ℝ := fun x => if x = x0 then 1 else 0
  have hdx : IsProbDist dx := isProbDist_dirac x0
  have hg0 : g T dx = 0 := by
    apply le_antisymm _ (g_nonneg T hdx.1)
    refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
    obtain ⟨a0, ha0⟩ := T.h_row_min x0 q
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ a0)) ?_; simp [dx, ha0]
  apply le_antisymm _ (gHat_nonneg T hdx)
  refine csSup_le (by
    refine ⟨0, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => dx,
      ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hdx, fun _ => by simp⟩,
      by simp [hg0]⟩) ?_
  rintro v ⟨n, _, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
  refine le_of_eq (Finset.sum_eq_zero (fun i _ => ?_)); by_cases hi : lam i = 0
  · rw [hi, zero_mul]
  · have hlam_pos : 0 < lam i := lt_of_le_of_ne (hlam.1 i) (Ne.symm hi)
    have hps_eq : ps i = dx := by
      ext x; by_cases hx : x = x0
      · subst hx
        have hsum_le : ∑ j : Fin n, lam j * ps j x = 1 := by simpa [dx] using hsplit x
        by_contra hne
        have hne1 : ps i x ≠ 1 := by simpa [dx] using hne
        have hlt : ps i x < 1 := lt_of_le_of_ne (isProbDist_le_one (hps i) x) hne1
        have hle1 : ∀ j, lam j * ps j x ≤ lam j := fun j =>
          mul_le_of_le_one_right (hlam.1 j) (isProbDist_le_one (hps j) x)
        have hlt_i : lam i * ps i x < lam i := mul_lt_of_lt_one_right hlam_pos hlt
        have hsum_lt : ∑ j : Fin n, lam j * ps j x < ∑ j : Fin n, lam j :=
          Finset.sum_lt_sum (fun j _ => hle1 j) ⟨i, Finset.mem_univ _, hlt_i⟩
        linarith [hlam.2]
      · have hsum_0 : ∑ j : Fin n, lam j * ps j x = 0 := by simpa [dx, hx] using hsplit x
        have hnn : ∀ j, 0 ≤ lam j * ps j x := fun j => mul_nonneg (hlam.1 j) ((hps j).1 x)
        have hi0 : lam i * ps i x = 0 := by
          apply le_antisymm _ (hnn i)
          calc lam i * ps i x ≤ ∑ j : Fin n, lam j * ps j x :=
                Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
            _ = 0 := hsum_0
        have hps0 : ps i x = 0 := (mul_eq_zero.mp hi0).resolve_left hi; simp [dx, hx, hps0]
    rw [hps_eq, hg0, mul_zero]

/-- Explicit scaled guard table `T_s` (§20.8): appends one guard question `G` whose columns
    are the finite rational vertices `guardCols T` scaled by `s ∈ [0, 1]`. -/
noncomputable def scaledGuardTable (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    LossTable where
  X := T.X
  Q := T.Q + 1
  A := max T.A (guardCols T).card
  hX := T.hX
  hQ := Nat.succ_pos T.Q
  hA := lt_of_lt_of_le T.hA (le_max_left _ _)
  c := fun x q a =>
    let cols := guardCols T
    let hcols_pos : 0 < cols.card := Finset.card_pos.mpr (guardCols_nonempty T)
    let eCols : Fin cols.card ≃ cols :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe cols)).symm
    if hq : q.1 < T.Q then T.c x ⟨q.1, hq⟩ ⟨a.1 % T.A, Nat.mod_lt _ T.hA⟩
    else s * (eCols ⟨a.1 % cols.card, Nat.mod_lt _ hcols_pos⟩).1 x
  h_bounds := fun x q a => by
    dsimp; split_ifs with hq
    · exact T.h_bounds x ⟨q.1, hq⟩ ⟨a.1 % T.A, Nat.mod_lt _ T.hA⟩
    · let cols := guardCols T
      have hcols_pos : 0 < cols.card := Finset.card_pos.mpr (guardCols_nonempty T)
      let eCols : Fin cols.card ≃ cols :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe cols)).symm
      let l := eCols ⟨a.1 % cols.card, Nat.mod_lt _ hcols_pos⟩
      have hb := (guardCols_isUpperVector T l.1 l.2).1 x
      exact ⟨mul_nonneg hs0 hb.1, le_trans (mul_le_of_le_one_right hs0 hb.2) hs1⟩
  h_row_min := fun x q => by
    by_cases hq : q.1 < T.Q
    · obtain ⟨a0, ha0⟩ := T.h_row_min x ⟨q.1, hq⟩
      refine ⟨⟨a0.1, lt_of_lt_of_le a0.2 (le_max_left _ _)⟩, ?_⟩
      dsimp; simp only [hq, ↓reduceDIte]
      have hmod : (⟨a0.1 % T.A, Nat.mod_lt _ T.hA⟩ : Fin T.A) = a0 := by
        ext; exact Nat.mod_eq_of_lt a0.2
      rw [hmod, ha0]
    · let cols := guardCols T
      have hcols_pos : 0 < cols.card := Finset.card_pos.mpr (guardCols_nonempty T)
      let eCols : Fin cols.card ≃ cols :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe cols)).symm
      have hdx := gHat_eq_inf_guardCols T (fun y => if y = x then 1 else 0) (isProbDist_dirac x)
      rw [gHat_dirac_zero] at hdx
      have hG_ne : (Finset.univ : Finset cols).Nonempty :=
        ⟨⟨fun _ => 1, one_mem_guardCols T⟩, Finset.mem_univ _⟩
      obtain ⟨l0, _, hl0⟩ := Finset.exists_mem_eq_inf' hG_ne
        (fun l : cols => ∑ y : Fin T.X, (if y = x then (1 : ℝ) else 0) * (l.1 y : ℝ))
      have hl0_R : (l0.1 x : ℝ) = 0 := by simpa using hl0.symm.trans hdx.symm
      have hl0_Q : l0.1 x = 0 := by exact_mod_cast hl0_R
      let a0 := (Fintype.equivFinOfCardEq (Fintype.card_coe cols)) l0
      refine ⟨⟨a0.1, lt_of_lt_of_le a0.2 (le_max_right _ _)⟩, ?_⟩
      dsimp; simp only [hq, ↓reduceDIte]
      have hmod : (⟨a0.1 % cols.card, Nat.mod_lt _ hcols_pos⟩ : Fin cols.card) = a0 := by
        ext; exact Nat.mod_eq_of_lt a0.2
      rw [hmod]
      have heq : eCols a0 = l0 := by dsimp [eCols, a0]; simp
      rw [heq, hl0_Q, mul_zero]
lemma scaledGuardTable_X (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (scaledGuardTable T s hs0 hs1).X = T.X := rfl
lemma scaledGuardTable_Q (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (scaledGuardTable T s hs0 hs1).Q = T.Q + 1 := rfl
lemma scaledGuardTable_A (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (scaledGuardTable T s hs0 hs1).A = max T.A (guardCols T).card := rfl
lemma scaledGuardTable_c_apply (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (x : Fin (scaledGuardTable T s hs0 hs1).X)
    (q : Fin (scaledGuardTable T s hs0 hs1).Q)
    (a : Fin (scaledGuardTable T s hs0 hs1).A) :
    (scaledGuardTable T s hs0 hs1).c x q a =
      let cols := guardCols T
      let hcols_pos : 0 < cols.card := Finset.card_pos.mpr (guardCols_nonempty T)
      let eCols : Fin cols.card ≃ cols :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe cols)).symm
      if hq : q.1 < T.Q then
        T.c (Fin.cast (scaledGuardTable_X T s hs0 hs1) x) ⟨q.1, hq⟩
          ⟨a.1 % T.A, Nat.mod_lt _ T.hA⟩
      else
        s * (eCols ⟨a.1 % cols.card, Nat.mod_lt _ hcols_pos⟩).1
          (Fin.cast (scaledGuardTable_X T s hs0 hs1) x) := rfl
private lemma scaledGuardTable_c_raw (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (x : Fin T.X) (q : Fin (T.Q + 1)) (a : Fin (max T.A (guardCols T).card)) :
    (scaledGuardTable T s hs0 hs1).c x q a =
      let cols := guardCols T
      let hcols_pos : 0 < cols.card := Finset.card_pos.mpr (guardCols_nonempty T)
      let eCols : Fin cols.card ≃ cols :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe cols)).symm
      if hq : q.1 < T.Q then
        T.c x ⟨q.1, hq⟩ ⟨a.1 % T.A, Nat.mod_lt _ T.hA⟩
      else
        s * (eCols ⟨a.1 % cols.card, Nat.mod_lt _ hcols_pos⟩).1 x := rfl
private lemma scaledGuard_g_formula (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (p : Fin T.X → ℝ) (hp : IsProbDist p) :
    g (scaledGuardTable T s hs0 hs1) p = max (g T p) ((s : ℝ) * gHat T p) := by
  have h_sup_T : ∀ q : Fin T.Q, h_q T p q ≤ g T p :=
    fun q => Finset.le_sup' (fun q' : Fin T.Q => h_q T p q') (Finset.mem_univ q)
  let Ts := scaledGuardTable T s hs0 hs1; let cols := guardCols T
  have hTsQ : Ts.Q = T.Q + 1 := rfl
  have hcols_pos : 0 < cols.card := Finset.card_pos.mpr (guardCols_nonempty T)
  let eCols : Fin cols.card ≃ cols :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe cols)).symm
  have hq_old : ∀ q : Fin T.Q,
      h_q Ts p ⟨q.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt q.2) hTsQ.symm⟩ = h_q T p q := by
    intro q; apply le_antisymm
    · refine Finset.le_inf' (fin_univ_nonempty T.hA) _ (fun a _ => ?_)
      let a' : Fin Ts.A := ⟨a.1, lt_of_lt_of_le a.2 (le_max_left _ _)⟩; have hle := Finset.inf'_le
        (fun act : Fin Ts.A => ∑ x : Fin T.X, p x *
          (Ts.c x ⟨q.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt q.2) hTsQ.symm⟩ act : ℝ))
        (Finset.mem_univ a')
      have heq : (∑ x : Fin T.X, p x *
            (Ts.c x ⟨q.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt q.2) hTsQ.symm⟩ a' : ℝ)) =
          ∑ x : Fin T.X, p x * (T.c x q a : ℝ) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        let xS : Fin (scaledGuardTable T s hs0 hs1).X := ⟨x.1, x.2⟩
        dsimp only [Ts]
        change p x * ((scaledGuardTable T s hs0 hs1).c xS ⟨q.1, Nat.lt_succ_of_lt q.2⟩
          ⟨a'.1, a'.2⟩ : ℝ) = _
        rw [scaledGuardTable_c_apply]; dsimp only; split_ifs with hq
        · have hmod : (⟨a'.1 % T.A, Nat.mod_lt _ T.hA⟩ : Fin T.A) = a := by
            ext; exact Nat.mod_eq_of_lt a.2
          rw [hmod]; rfl
        · exact absurd q.2 hq
      exact le_trans hle heq.le
    · refine Finset.le_inf' (fin_univ_nonempty Ts.hA) _ (fun a' _ => ?_)
      let a : Fin T.A := ⟨a'.1 % T.A, Nat.mod_lt _ T.hA⟩
      have hle := Finset.inf'_le (fun act : Fin T.A => ∑ x : Fin T.X, p x * (T.c x q act : ℝ))
        (Finset.mem_univ a)
      have heq : (∑ x : Fin T.X, p x *
            (Ts.c x ⟨q.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt q.2) hTsQ.symm⟩ a' : ℝ)) =
          ∑ x : Fin T.X, p x * (T.c x q a : ℝ) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        let xS : Fin (scaledGuardTable T s hs0 hs1).X := ⟨x.1, x.2⟩
        dsimp only [Ts]
        change p x * ((scaledGuardTable T s hs0 hs1).c xS ⟨q.1, Nat.lt_succ_of_lt q.2⟩
          ⟨a'.1, a'.2⟩ : ℝ) = _
        rw [scaledGuardTable_c_apply]; dsimp only; split_ifs with hq
        · rfl
        · exact absurd q.2 hq
      exact le_trans hle heq.symm.le
  have hq_guard : h_q Ts p ⟨T.Q, Nat.lt_of_lt_of_eq (Nat.lt_succ_self T.Q) hTsQ.symm⟩ =
      (s : ℝ) * gHat T p := by
    rw [gHat_eq_inf_guardCols T p hp]
    let hG_ne : (Finset.univ : Finset cols).Nonempty :=
      ⟨⟨fun _ => 1, one_mem_guardCols T⟩, Finset.mem_univ _⟩
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Rat.cast_nonneg.mpr hs0
    have hval_a : ∀ (a' : Fin Ts.A) (l : cols),
        eCols ⟨a'.1 % cols.card, Nat.mod_lt _ hcols_pos⟩ = l →
        (∑ x : Fin T.X, p x *
          (Ts.c x ⟨T.Q, Nat.lt_of_lt_of_eq (Nat.lt_succ_self T.Q) hTsQ.symm⟩ a' : ℝ)) =
          (s : ℝ) * ∑ x : Fin T.X, p x * (l.1 x : ℝ) := fun a' l hl => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
      let xS : Fin (scaledGuardTable T s hs0 hs1).X := ⟨x.1, x.2⟩
      dsimp only [Ts]
      change p x * ((scaledGuardTable T s hs0 hs1).c xS ⟨T.Q, Nat.lt_succ_self T.Q⟩
        ⟨a'.1, a'.2⟩ : ℝ) = _
      rw [scaledGuardTable_c_apply]; dsimp only; split_ifs with hq
      · exact absurd hq (Nat.lt_irrefl T.Q)
      · change p x * ((s * (eCols ⟨a'.1 % cols.card, Nat.mod_lt _ hcols_pos⟩).1 x : ℚ) : ℝ) = _
        rw [hl]; push_cast; ring
    apply le_antisymm
    · obtain ⟨l, _, hl_min⟩ := Finset.exists_mem_eq_inf' hG_ne
        (fun l : cols => ∑ x : Fin T.X, p x * (l.1 x : ℝ))
      rw [hl_min]; let k := eCols.symm l
      let a' : Fin Ts.A := ⟨k.1, lt_of_lt_of_le k.2 (le_max_right _ _)⟩; have hle := Finset.inf'_le
        (fun act : Fin Ts.A => ∑ x : Fin T.X, p x *
          (Ts.c x ⟨T.Q, Nat.lt_of_lt_of_eq (Nat.lt_succ_self T.Q) hTsQ.symm⟩ act : ℝ))
        (Finset.mem_univ a')
      have heq := hval_a a' l (by
        have hmod : (⟨a'.1 % cols.card, Nat.mod_lt _ hcols_pos⟩ : Fin cols.card) = k := by
          ext; exact Nat.mod_eq_of_lt k.2
        rw [hmod]; exact eCols.apply_symm_apply l)
      exact le_trans hle heq.le
    · refine Finset.le_inf' (fin_univ_nonempty Ts.hA) _ (fun a' _ => ?_)
      let l := eCols ⟨a'.1 % cols.card, Nat.mod_lt _ hcols_pos⟩
      have hle := Finset.inf'_le (fun l' : cols => ∑ x : Fin T.X, p x * (l'.1 x : ℝ))
        (Finset.mem_univ l)
      have hmul := mul_le_mul_of_nonneg_left hle hs_nn
      have hsum_x : (∑ x : Fin Ts.X, p x *
            (Ts.c x ⟨T.Q, Nat.lt_of_lt_of_eq (Nat.lt_succ_self T.Q) hTsQ.symm⟩ a' : ℝ)) =
          (s : ℝ) * ∑ x : Fin T.X, p x * (l.1 x : ℝ) := hval_a a' l rfl
      rw [hsum_x]; exact hmul
  have h_sup_Ts : ∀ q' : Fin Ts.Q, h_q Ts p q' ≤ g Ts p :=
    fun q' => Finset.le_sup' (fun q'' : Fin Ts.Q => h_q Ts p q'') (Finset.mem_univ q')
  change g Ts p = max (g T p) ((s : ℝ) * gHat T p)
  apply le_antisymm
  · refine Finset.sup'_le (fin_univ_nonempty Ts.hQ) _ (fun q' _ => ?_)
    by_cases hlt : q'.1 < T.Q
    · have hq_eq : q' = ⟨q'.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt hlt) hTsQ.symm⟩ := Fin.ext rfl
      rw [hq_eq, hq_old ⟨q'.1, hlt⟩]
      exact le_trans (h_sup_T ⟨q'.1, hlt⟩) (le_max_left _ _)
    · have hq_eq : q' = ⟨T.Q, Nat.lt_of_lt_of_eq (Nat.lt_succ_self T.Q) hTsQ.symm⟩ :=
        Fin.ext (Nat.le_antisymm
          (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_eq q'.2 hTsQ)) (Nat.not_lt.mp hlt))
      rw [hq_eq, hq_guard]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
      rw [← hq_old q]; exact h_sup_Ts _
    · rw [← hq_guard]; exact h_sup_Ts _

/-- Exact `(20.5)` invariance and rate transitions of the scaled guard table `T_s` (§20.8). -/
theorem scaled_guard_invariance (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let Ts := scaledGuardTable T s hs0 hs1
    (∀ p, IsProbDist p → g Ts p = max (g T p) ((s : ℝ) * gHat T p) ∧
      g T p ≤ gHat T p ∧ gHat T p ≤ (T.Q : ℝ) * g T p ∧ gHat Ts p = gHat T p) ∧
    ((s : ℝ) ≤ 1 / (T.Q : ℝ) → (∀ p, IsProbDist p → g Ts p = g T p) ∧
      ∀ (D : ℚ) (hD0 : 0 ≤ D) (_ : D ≤ 1), (∀ b : ℕ+, V_b Ts b = V_b T b ∧ R_b Ts b D = R_b T b D) ∧
        R_J Ts D hD0 = R_J T D hD0 ∧ R_C Ts D hD0 = R_C T D hD0 ∧ R_L Ts D hD0 = R_L T D hD0) ∧
    (s = 1 → (∀ p, IsProbDist p → g Ts p = gHat T p ∧ gHat Ts p = g Ts p) ∧
      ∀ (D : ℚ) (hD0 : 0 ≤ D) (_ : D ≤ 1),
        R_J Ts D hD0 = R_C Ts D hD0 ∧ R_C Ts D hD0 = R_C T D hD0) := by
  intro Ts; have hQ_pos : (0 : ℝ) < (T.Q : ℝ) := Nat.cast_pos.mpr T.hQ
  have hg_props : ∀ p, IsProbDist p → g Ts p = max (g T p) ((s : ℝ) * gHat T p) ∧
      g T p ≤ gHat T p ∧ gHat T p ≤ (T.Q : ℝ) * g T p ∧
      gHat Ts p = gHat T p := by
    intro p hp; have hgs := scaledGuard_g_formula T s hs0 hs1 p hp; have hle := g_le_gHat T hp
    have hQ_bound : gHat T p ≤ (T.Q : ℝ) * g T p := by
      refine csSup_le (by
        refine ⟨g T p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => p,
          ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp,
            fun _ => by simp⟩, by simp⟩) ?_
      rintro v ⟨n, hn, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
      have hhq_conc : ∀ q : Fin T.Q, ∑ i : Fin n, lam i * h_q T (ps i) q ≤ h_q T p q := by
        intro q; refine Finset.le_inf' (fin_univ_nonempty T.hA) _ (fun a _ => ?_)
        calc ∑ i : Fin n, lam i * h_q T (ps i) q
            ≤ ∑ i : Fin n, lam i * ∑ x : Fin T.X, ps i x * (T.c x q a : ℝ) :=
              Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
                (Finset.inf'_le _ (Finset.mem_univ a)) (hlam.1 i))
          _ = ∑ x : Fin T.X, (∑ i : Fin n, lam i * ps i x) * (T.c x q a : ℝ) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun i _ => by ring)
          _ = ∑ x : Fin T.X, p x * (T.c x q a : ℝ) := by
              refine Finset.sum_congr rfl (fun x _ => by rw [hsplit x])
      calc ∑ i : Fin n, lam i * g T (ps i)
          ≤ ∑ i : Fin n, lam i * ∑ q : Fin T.Q, h_q T (ps i) q := by
            refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hlam.1 i))
            refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
            exact Finset.single_le_sum (fun q' _ => h_q_nonneg T (hps i).1 q') (Finset.mem_univ q)
        _ = ∑ q : Fin T.Q, ∑ i : Fin n, lam i * h_q T (ps i) q := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ q : Fin T.Q, h_q T p q := Finset.sum_le_sum (fun q _ => hhq_conc q)
        _ ≤ ∑ _q : Fin T.Q, g T p := Finset.sum_le_sum (fun q _ =>
            Finset.le_sup' (fun q' => h_q T p q') (Finset.mem_univ q))
        _ = (T.Q : ℝ) * g T p := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hhat_eq : gHat Ts p = gHat T p := by
      apply le_antisymm
      · refine csSup_le (by
          refine ⟨g Ts p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1,
            fun _ => p, ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp,
              fun _ => by simp⟩, by simp⟩) ?_
        rintro v ⟨n, hn, hn_le, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
        have hstep : ∀ i, g Ts (ps i) ≤ gHat T (ps i) := fun i => by
          rw [scaledGuard_g_formula T s hs0 hs1 (ps i) (hps i)]
          refine max_le (g_le_gHat T (hps i)) ?_
          exact mul_le_of_le_one_left (gHat_nonneg T (hps i))
            (by exact_mod_cast hs1 : (s : ℝ) ≤ 1)
        have hconc := gHat_isConcave T hn ⟨hn, hlam, hps, hsplit⟩
        exact le_trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hstep i)
          (hlam.1 i))) hconc
      · refine csSup_le (by
          refine ⟨g T p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1,
            fun _ => p, ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp,
              fun _ => by simp⟩, by simp⟩) ?_
        rintro v ⟨n, hn, hn_le, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
        have hstep : ∀ i, g T (ps i) ≤ g Ts (ps i) := fun i => by
          rw [scaledGuard_g_formula T s hs0 hs1 (ps i) (hps i)]; exact le_max_left _ _
        have hle_sum : ∑ i : Fin n, lam i * g T (ps i) ≤ ∑ i : Fin n, lam i * g Ts (ps i) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hstep i) (hlam.1 i))
        exact le_trans hle_sum (sum_mul_g_le_gHat Ts n hn lam ps ⟨hn, hlam, hps, hsplit⟩)
    exact ⟨hgs, hle, hQ_bound, hhat_eq⟩
  have hUV_eq_1 : ∀ l, IsUpperVector Ts 1 l ↔ IsUpperVector T 1 l := fun l => by
    have hhat_g : ∀ (l' : Word T.X (1 : ℕ+).1 → ℝ),
        (∀ μ : Word T.X (1 : ℕ+).1 → ℝ, IsProbDist μ →
          g T (fun x => ∑ u, if u 0 = x then μ u else 0) ≤ ∑ u, μ u * l' u) →
        ∀ p, IsProbDist p → gHat T p ≤ ∑ x, p x * l' (fun _ => x) := by
      intro l' hμ p hp
      refine csSup_le (by
        refine ⟨g T p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => p,
          ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp,
            fun _ => by simp⟩, by simp⟩) ?_
      rintro v ⟨n, _, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
      have hstep : ∀ i, g T (ps i) ≤ ∑ x, ps i x * l' (fun _ => x) := fun i => by
        let μ : Word T.X (1 : ℕ+).1 → ℝ := fun w => ps i (w 0)
        let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X := ⟨fun w => w 0, fun x _ => x,
          fun w => funext fun t => by rw [word_pnat1_eq0 w t], fun _ => rfl⟩
        have hμi : IsProbDist μ := ⟨fun w => (hps i).1 (w 0),
          (Fintype.sum_equiv e1 _ (ps i) (fun _ => rfl)).trans (hps i).2⟩
        have h1 := hμ μ hμi
        have hmarg : (fun x => ∑ u : Word T.X (1 : ℕ+).1, if u 0 = x then μ u else 0) =
            ps i := by
          ext x; let wx : Word T.X (1 : ℕ+).1 := fun _ => x
          rw [Finset.sum_eq_single wx (fun w _ hw => by
            have : w 0 ≠ x := fun h => hw (funext fun t => by rw [word_pnat1_eq0 w t]; exact h)
            simp [this]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp [μ, wx]
        rw [hmarg] at h1
        have hrhs : ∑ u : Word T.X (1 : ℕ+).1, μ u * l' u = ∑ x, ps i x * l' (fun _ => x) :=
          Fintype.sum_equiv e1 _ _ (fun u => by
            congr 1; exact congrArg l' (funext fun t => by dsimp [e1]; rw [word_pnat1_eq0 u t]))
        linarith
      calc ∑ i, lam i * g T (ps i) ≤ ∑ i, lam i * ∑ x, ps i x * l' (fun _ => x) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hstep i) (hlam.1 i))
        _ = ∑ x, (∑ i, lam i * ps i x) * l' (fun _ => x) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ x, p x * l' (fun _ => x) := Finset.sum_congr rfl (fun x _ => by rw [hsplit x])
    constructor
    · rintro ⟨h0, h1, hμ⟩
      refine ⟨h0, h1, fun μ hμ_prob => ?_⟩
      have hμ_spec := hμ μ hμ_prob
      rw [ch05_fin_sum_pnat_one] at hμ_spec ⊢
      have hm := marginal_isProbDist hμ_prob 0
      have hg_m : g Ts (fun x => ∑ u, if u 0 = x then μ u else 0) =
          max (g T (fun x => ∑ u, if u 0 = x then μ u else 0))
            ((s : ℝ) * gHat T (fun x => ∑ u, if u 0 = x then μ u else 0)) := (hg_props _ hm).1
      exact le_trans (le_trans (le_max_left _ _) hg_m.symm.le) hμ_spec
    · rintro ⟨h0, h1, hμ⟩
      refine ⟨h0, h1, fun μ hμ_prob => ?_⟩; rw [ch05_fin_sum_pnat_one]
      have hm := marginal_isProbDist hμ_prob 0
      have hg_m : g Ts (fun x => ∑ u, if u 0 = x then μ u else 0) =
          max (g T (fun x => ∑ u, if u 0 = x then μ u else 0))
            ((s : ℝ) * gHat T (fun x => ∑ u, if u 0 = x then μ u else 0)) := (hg_props _ hm).1
      rw [hg_m]
      let μT : Word T.X (1 : ℕ+).1 → ℝ := μ
      let lT : Word T.X (1 : ℕ+).1 → ℝ := l
      let pT : Fin T.X → ℝ := fun x => ∑ u : Word T.X (1 : ℕ+).1, if u 0 = x then μT u else 0
      have hmT : IsProbDist pT := hm
      have hT_m := fun (μ' : Word T.X (1 : ℕ+).1 → ℝ) (hμ' : IsProbDist μ') => by
        have := hμ μ' hμ'; rw [ch05_fin_sum_pnat_one] at this; exact this
      have hhat := hhat_g lT hT_m pT hmT
      have hrhs_eq :
          ∑ x : Fin T.X, pT x * lT (fun _ => x) = ∑ u : Word T.X (1 : ℕ+).1, μT u * lT u := by
        let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X := ⟨fun w => w 0, fun x _ => x,
          fun w => funext fun t => by rw [word_pnat1_eq0 w t], fun _ => rfl⟩
        calc ∑ x : Fin T.X, pT x * lT (fun _ => x)
            = ∑ x : Fin T.X, μT (e1.symm x) * lT (e1.symm x) :=
                Finset.sum_congr rfl fun x _ => by
                  let wx : Word T.X (1 : ℕ+).1 := fun _ => x
                  dsimp [pT]
                  rw [Finset.sum_eq_single wx (fun w _ hw => by
                    have : w 0 ≠ x := fun h =>
                      hw (funext fun t => by rw [word_pnat1_eq0 w t]; exact h)
                    simp [this]) (fun h => (h (Finset.mem_univ _)).elim)]
                  simp [wx, e1]
          _ = ∑ u : Word T.X (1 : ℕ+).1, μT u * lT u :=
                (Fintype.sum_equiv e1 _ (fun x => μT (e1.symm x) * lT (e1.symm x)) (fun u =>
                  congrArg (fun w => μT w * lT w) (funext fun t => by
                    dsimp [e1]; rw [word_pnat1_eq0 u t]))).symm
      change max (g T pT) ((s : ℝ) * gHat T pT) ≤ ∑ u : Word T.X (1 : ℕ+).1, μT u * lT u
      refine max_le (hT_m μT hμ_prob) ?_
      exact le_trans
        (mul_le_of_le_one_left (gHat_nonneg T hmT) (by exact_mod_cast hs1 : (s : ℝ) ≤ 1))
        (by linarith [hhat, hrhs_eq])
  refine ⟨hg_props, ?_, ?_⟩
  · intro hsQ
    have hg_eq : ∀ p, IsProbDist p → g Ts p = g T p := fun p hp => by
      have ⟨h1, _, hQ_b, _⟩ := hg_props p hp; rw [h1, max_eq_left]; have hnn := gHat_nonneg T hp
      have hprod : (s : ℝ) * gHat T p ≤ (1 / (T.Q : ℝ)) * ((T.Q : ℝ) * g T p) :=
        mul_le_mul hsQ hQ_b hnn (div_nonneg zero_le_one hQ_pos.le)
      have hcancel : (1 / (T.Q : ℝ)) * ((T.Q : ℝ) * g T p) = g T p := by
        rw [← mul_assoc, one_div_mul_cancel hQ_pos.ne', one_mul]
      linarith
    have hUV_eq : ∀ (b : ℕ+) (l : Word T.X b.1 → ℝ), IsUpperVector Ts b l ↔ IsUpperVector T b l :=
      fun b l => by
      constructor <;> rintro ⟨h0, h1, hμ⟩ <;> refine ⟨h0, h1, fun μ hμ_prob => ?_⟩
      · have h1 := hμ μ hμ_prob
        have heq : ∑ i : Fin b.1, g Ts (fun x => ∑ u, if u i = x then μ u else 0) =
            ∑ i : Fin b.1, g T (fun x => ∑ u, if u i = x then μ u else 0) :=
          Finset.sum_congr rfl (fun i _ => hg_eq _ (marginal_isProbDist hμ_prob i))
        exact le_trans heq.symm.le h1
      · have h1 := hμ μ hμ_prob
        have heq : ∑ i : Fin b.1, g Ts (fun x => ∑ u, if u i = x then μ u else 0) =
            ∑ i : Fin b.1, g T (fun x => ∑ u, if u i = x then μ u else 0) :=
          Finset.sum_congr rfl (fun i _ => hg_eq _ (marginal_isProbDist hμ_prob i))
        exact le_trans heq.le h1
    have hRb_eq : ∀ (b : ℕ+) (D : ℚ), R_b Ts b D = R_b T b D ∧ V_b Ts b = V_b T b :=
      fun b D => by
      have hVb : V_b Ts b = V_b T b := by
        funext r; unfold V_b; congr 1; ext v; simp only [Set.mem_ofPred_eq]
        constructor <;> rintro ⟨P, hP, rfl⟩ <;> refine ⟨P, hP, congrArg sSup (Set.ext fun w => ?_)⟩
        · simp only [Set.mem_ofPred_eq]
          exact ⟨fun ⟨l, hl, h⟩ => ⟨l, (hUV_eq b l).mp hl, h⟩,
            fun ⟨l, hl, h⟩ => ⟨l, (hUV_eq b l).mpr hl, h⟩⟩
        · simp only [Set.mem_ofPred_eq]
          exact ⟨fun ⟨l, hl, h⟩ => ⟨l, (hUV_eq b l).mpr hl, h⟩,
            fun ⟨l, hl, h⟩ => ⟨l, (hUV_eq b l).mp hl, h⟩⟩
      have hCb : ∀ r, C_b Ts b r = C_b T b r := fun r => by unfold C_b; rw [hVb]
      exact ⟨by unfold R_b; simp_rw [hCb], hVb⟩
    refine ⟨hg_eq, fun D hD0 hD1 => ⟨fun b => ⟨(hRb_eq b D).2, (hRb_eq b D).1⟩, ?_, ?_, ?_⟩⟩
    · have hb := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
      have hbs := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1; rw [hbs.2.2, hb.2.2]
      exact congrArg iInf (funext fun b => by rw [(hRb_eq b D).1])
    · have hb := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
      have hbs := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1
      rw [hbs.1, hbs.2.1, hb.1, hb.2.1, (hRb_eq 1 D).1]
    · have hb := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
      have hbs := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1
      rw [hbs.2.1, hb.2.1, (hRb_eq 1 D).1]
  · rintro rfl
    have hg1 : ∀ p, IsProbDist p → g Ts p = gHat T p ∧ gHat Ts p = g Ts p := fun p hp => by
      have ⟨h1, h2, _, h4⟩ := hg_props p hp
      have hs1' : g Ts p = gHat T p := by rw [h1]; push_cast; rw [one_mul, max_eq_right h2]
      exact ⟨hs1', h4.trans hs1'.symm⟩
    refine ⟨hg1, fun D hD0 hD1 => ?_⟩
    have hadd := concave_g_implies_additivity Ts D hD0 hD1 (fun p hp => (hg1 p hp).2.symm)
    have hVb1 : V_b Ts 1 = V_b T 1 := by
      funext r; unfold V_b; congr 1; ext v; simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨P, hP, rfl⟩ <;> refine ⟨P, hP, congrArg sSup (Set.ext fun w => ?_)⟩
      · simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨l, hl, h⟩ => ⟨l, (hUV_eq_1 l).mp hl, h⟩,
          fun ⟨l, hl, h⟩ => ⟨l, (hUV_eq_1 l).mpr hl, h⟩⟩
      · simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨l, hl, h⟩ => ⟨l, (hUV_eq_1 l).mpr hl, h⟩,
          fun ⟨l, hl, h⟩ => ⟨l, (hUV_eq_1 l).mp hl, h⟩⟩
    have hRb1 : R_b Ts 1 D = R_b T 1 D := by
      unfold R_b; simp_rw [show ∀ r, C_b Ts 1 r = C_b T 1 r from fun r => by unfold C_b; rw [hVb1]]
    have hb := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
    have hbs := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1
    exact ⟨hadd, by rw [hbs.1, hbs.2.1, hb.1, hb.2.1, hRb1]⟩
end ScaledGuardAndMetric
section GuardPathAndThresholds
private lemma one_sub_pow_le_mul' {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (n : ℕ) :
    1 - z ^ n ≤ (n : ℝ) * (1 - z) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : z ^ k ≤ 1 := pow_le_one₀ hz0 hz1; have hpow : z ^ (k + 1) = z * z ^ k := by ring
    push_cast; nlinarith
private lemma scaledGuard_c_bounds (T : LossTable) {s1 s2 : ℚ} (hs10 : 0 ≤ s1) (hs11 : s1 ≤ 1)
    (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1) (hs12 : s1 ≤ s2)
    (x : Fin T.X) (q : Fin (T.Q + 1)) (a : Fin (max T.A (guardCols T).card)) :
    ((scaledGuardTable T s1 hs10 hs11).c x q a : ℝ) ≤
      ((scaledGuardTable T s2 hs20 hs21).c x q a : ℝ) ∧
    ((scaledGuardTable T s2 hs20 hs21).c x q a : ℝ) ≤
      ((scaledGuardTable T s1 hs10 hs11).c x q a : ℝ) + ((s2 - s1 : ℚ) : ℝ) := by
  rw [scaledGuardTable_c_raw, scaledGuardTable_c_raw]; dsimp only
  by_cases hq : q.1 < T.Q
  · split_ifs
    exact ⟨le_rfl, le_add_of_nonneg_right (Rat.cast_nonneg.mpr (sub_nonneg.mpr hs12))⟩
  · split_ifs
    have hcols_pos : 0 < (guardCols T).card := Finset.card_pos.mpr (guardCols_nonempty T)
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (guardCols T))).symm
      ⟨a.1 % (guardCols T).card, Nat.mod_lt _ hcols_pos⟩
    have hb := (guardCols_isUpperVector T e.1 e.2).1 x
    have hb0 : (0 : ℝ) ≤ (e.1 x : ℝ) := Rat.cast_nonneg.mpr hb.1
    have hb1 : (e.1 x : ℝ) ≤ 1 := by exact_mod_cast hb.2
    have hs12R : (s1 : ℝ) ≤ (s2 : ℝ) := Rat.cast_le.mpr hs12
    push_cast; exact ⟨mul_le_mul_of_nonneg_right hs12R hb0, by nlinarith⟩
lemma R_J_scaledGuard_le_log2 (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (D : ℚ) (hD0 : 0 ≤ D) :
    R_J (scaledGuardTable T s hs0 hs1) D hD0 ≤ log2 (T.X : ℝ) := by
  let Ts := scaledGuardTable T s hs0 hs1
  have hle : R_J Ts D hD0 ≤ log2 (K_J Ts 1 D hD0 : ℝ) / ((1 : ℕ+) : ℝ) :=
    ciInf_le ⟨0, by
      rintro _ ⟨b, rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one Ts b D hD0))
        (Nat.cast_nonneg _)⟩ 1
  have h1p : (((1 : ℕ+) : ℕ) : ℝ) = 1 := by norm_num
  rw [h1p, div_one] at hle
  have hk_ge : (1 : ℝ) ≤ (K_J Ts 1 D hD0 : ℝ) := by exact_mod_cast K_J_ge_one Ts 1 D hD0
  have hk_le : (K_J Ts 1 D hD0 : ℝ) ≤ (T.X : ℝ) := by
    have hsp := (K_J_spec Ts 1 D hD0).1; have hx : Ts.X = T.X := rfl
    rw [hx, ch05_pnat_one_val, pow_one] at hsp; exact_mod_cast hsp
  exact le_trans hle (log2_le_log2 (by positivity) hk_le)
private lemma scaledGuard_R_J_mono_and_step (T : LossTable) {D : ℚ} (hD0 : 0 ≤ D) (hD_pos : 0 < D)
    {s1 s2 : ℚ} (hs10 : 0 ≤ s1) (hs11 : s1 ≤ 1) (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1)
    (hs12 : s1 ≤ s2) (hstep : s2 - s1 ≤ D) :
    R_J (scaledGuardTable T s1 hs10 hs11) D hD0 ≤ R_J (scaledGuardTable T s2 hs20 hs21) D hD0 ∧
    R_J (scaledGuardTable T s2 hs20 hs21) D hD0 - R_J (scaledGuardTable T s1 hs10 hs11) D hD0 ≤
      (log2 (T.X : ℝ) / (D : ℝ)) * ((s2 - s1 : ℚ) : ℝ) := by
  classical
  let Ts1 := scaledGuardTable T s1 hs10 hs11; let Ts2 := scaledGuardTable T s2 hs20 hs21
  have hmono : R_J Ts1 D hD0 ≤ R_J Ts2 D hD0 := by
    refine le_ciInf fun b => ?_
    have hK_le : K_J Ts1 b D hD0 ≤ K_J Ts2 b D hD0 := Nat.find_le <| by
      refine ⟨(K_J_spec Ts2 b D hD0).1, ?_⟩
      obtain ⟨h1K, cover, hcov, hdec⟩ := (K_J_spec Ts2 b D hD0).2
      refine ⟨h1K, cover, hcov, fun k => ?_⟩; obtain ⟨dec, hfeas⟩ := hdec k
      refine ⟨dec, fun x hx q => le_trans (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (scaledGuard_c_bounds T hs10 hs11 hs20 hs21 hs12 (x i) (q i) a).1
          ((dec q i).nonneg a)) (hfeas x hx q)⟩
    refine le_trans (ciInf_le ⟨0, by
      rintro _ ⟨b', rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one Ts1 b' D hD0))
        (Nat.cast_nonneg _)⟩ b) ?_
    exact div_le_div_of_nonneg_right (log2_le_log2 (by exact_mod_cast K_J_ge_one Ts1 b D hD0)
      (by exact_mod_cast hK_le)) (Nat.cast_nonneg _)
  let δ : ℚ := s2 - s1; let D1 : ℚ := D - δ; have hD1 : 0 ≤ D1 := sub_nonneg.mpr hstep
  have hRJ_step : R_J Ts2 D hD0 ≤ R_J Ts1 D1 hD1 := by
    refine le_ciInf fun b => ?_
    have hK_le : K_J Ts2 b D hD0 ≤ K_J Ts1 b D1 hD1 := Nat.find_le <| by
      refine ⟨(K_J_spec Ts1 b D1 hD1).1, ?_⟩
      obtain ⟨h1K, cover, hcov, hdec⟩ := (K_J_spec Ts1 b D1 hD1).2
      refine ⟨h1K, cover, hcov, fun k => ?_⟩; obtain ⟨dec, hfeas⟩ := hdec k
      refine ⟨dec, fun x hx q => ?_⟩
      have hterm : ∀ i : Fin b.1, ∑ a : Fin Ts2.A, (dec q i).probs a * (Ts2.c (x i) (q i) a : ℝ) ≤
          (∑ a : Fin Ts1.A, (dec q i).probs a * (Ts1.c (x i) (q i) a : ℝ)) + (δ : ℝ) := fun i =>
        calc ∑ a, (dec q i).probs a * (Ts2.c (x i) (q i) a : ℝ)
            ≤ ∑ a, (dec q i).probs a * ((Ts1.c (x i) (q i) a : ℝ) + (δ : ℝ)) :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                (scaledGuard_c_bounds T hs10 hs11 hs20 hs21 hs12 (x i) (q i) a).2
                ((dec q i).nonneg a)
          _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
                (dec q i).sum_one, one_mul]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      have h1 := hfeas x hx q
      have hD_eq : (D1 : ℝ) + (δ : ℝ) = (D : ℝ) := by { dsimp [D1]; push_cast; ring }; nlinarith
    refine le_trans (ciInf_le ⟨0, by
      rintro _ ⟨b', rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one Ts2 b' D hD0))
        (Nat.cast_nonneg _)⟩ b) ?_
    exact div_le_div_of_nonneg_right (log2_le_log2 (by exact_mod_cast K_J_ge_one Ts2 b D hD0)
      (by exact_mod_cast hK_le)) (Nat.cast_nonneg _)
  let lam : ℚ := (D - δ) / D; have hlam0 : 0 ≤ lam := div_nonneg hD1 hD_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hD_pos).mpr (sub_le_self _ (sub_nonneg.mpr hs12))
  have hconv := R_J_time_sharing_convex Ts1 D 0 lam hD0 le_rfl hlam0 hlam1
  have hEq : ∀ {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b), a = b → R_J Ts1 a ha = R_J Ts1 b hb := by
    rintro a _ ha hb rfl; rfl
  rw [hEq _ hD1 (by dsimp [lam, D1]; rw [mul_zero, add_zero, div_mul_cancel₀ _ hD_pos.ne'])]
    at hconv
  have h0_ub := R_J_scaledGuard_le_log2 T s1 hs10 hs11 0 le_rfl
  have hlam_R : (lam : ℝ) * R_J Ts1 D hD0 ≤ R_J Ts1 D hD0 :=
    mul_le_of_le_one_left (R_J_nonneg Ts1 D hD0) (by exact_mod_cast hlam1 : (lam : ℝ) ≤ 1)
  have h1lam_nn : (0 : ℝ) ≤ ((1 - lam : ℚ) : ℝ) := Rat.cast_nonneg.mpr (sub_nonneg.mpr hlam1)
  have h1lam_eq : ((1 - lam : ℚ) : ℝ) = (δ : ℝ) / (D : ℝ) := by
    dsimp [lam]; push_cast; rw [one_sub_div (Rat.cast_pos.mpr hD_pos).ne']; ring
  have hcomb : R_J Ts2 D hD0 ≤ R_J Ts1 D hD0 + ((δ : ℝ) / (D : ℝ)) * log2 (T.X : ℝ) := by
    calc R_J Ts2 D hD0 ≤ R_J Ts1 D1 hD1 := hRJ_step
      _ ≤ (lam : ℝ) * R_J Ts1 D hD0 + ((1 - lam : ℚ) : ℝ) * R_J Ts1 0 le_rfl := hconv
      _ ≤ R_J Ts1 D hD0 + ((1 - lam : ℚ) : ℝ) * log2 (T.X : ℝ) :=
          add_le_add hlam_R (mul_le_mul_of_nonneg_left h0_ub h1lam_nn)
      _ = _ := by rw [h1lam_eq]
  exact ⟨hmono, by
    dsimp [δ] at hcomb
    rw [show (log2 (T.X : ℝ) / (D : ℝ)) * ((s2 - s1 : ℚ) : ℝ) =
      ((s2 - s1 : ℚ) : ℝ) / (D : ℝ) * log2 (T.X : ℝ) by ring]
    linarith⟩
lemma scaledGuard_R_J_lipschitz (T : LossTable) {D : ℚ} (hD0 : 0 ≤ D) (hD_pos : 0 < D)
    {s1 s2 : ℚ} (hs10 : 0 ≤ s1) (hs11 : s1 ≤ 1) (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1) (hs12 : s1 ≤ s2) :
    R_J (scaledGuardTable T s1 hs10 hs11) D hD0 ≤ R_J (scaledGuardTable T s2 hs20 hs21) D hD0 ∧
    R_J (scaledGuardTable T s2 hs20 hs21) D hD0 - R_J (scaledGuardTable T s1 hs10 hs11) D hD0 ≤
      (log2 (T.X : ℝ) / (D : ℝ)) * ((s2 - s1 : ℚ) : ℝ) := by
  let n : ℕ := Nat.ceil ((s2 - s1) / D) + 1; have hn_pos : (0 : ℚ) < n := by positivity
  let sk : ℕ → ℚ := fun k => s1 + ((k : ℚ) / (n : ℚ)) * (s2 - s1)
  have hsk_bounds : ∀ k ≤ n, 0 ≤ sk k ∧ sk k ≤ 1 := fun k hk => by
    have hk0 : (0 : ℚ) ≤ (k : ℚ) / (n : ℚ) := div_nonneg (Nat.cast_nonneg k) hn_pos.le
    have hk1 : (k : ℚ) / (n : ℚ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
    dsimp [sk]; exact ⟨add_nonneg hs10 (mul_nonneg hk0 (sub_nonneg.mpr hs12)), by nlinarith⟩
  have hstep_le : (s2 - s1) / (n : ℚ) ≤ D := by
    have hdiv_le : (s2 - s1) / D ≤ (n : ℚ) :=
      le_trans (Nat.le_ceil _) (by dsimp [n]; push_cast; linarith)
    rw [div_le_iff₀ hn_pos]; rw [div_le_iff₀ hD_pos] at hdiv_le; linarith
  have hind : ∀ k (hk : k ≤ n),
      R_J (scaledGuardTable T (sk 0) (hsk_bounds 0 (Nat.zero_le n)).1
        (hsk_bounds 0 (Nat.zero_le n)).2) D hD0 ≤
        R_J (scaledGuardTable T (sk k) (hsk_bounds k hk).1 (hsk_bounds k hk).2) D hD0 ∧
      R_J (scaledGuardTable T (sk k) (hsk_bounds k hk).1 (hsk_bounds k hk).2) D hD0 -
        R_J (scaledGuardTable T (sk 0) (hsk_bounds 0 (Nat.zero_le n)).1
          (hsk_bounds 0 (Nat.zero_le n)).2) D hD0 ≤
        (log2 (T.X : ℝ) / (D : ℝ)) * ((sk k - sk 0 : ℚ) : ℝ) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; have hm_le : m ≤ n := Nat.le_of_succ_le hm; obtain ⟨ih1, ih2⟩ := ih hm_le
      have hdiff : sk (m + 1) - sk m = (s2 - s1) / (n : ℚ) := by
        dsimp [sk]; push_cast; field_simp [hn_pos.ne']; ring
      have hst := scaledGuard_R_J_mono_and_step T hD0 hD_pos (hsk_bounds m hm_le).1
        (hsk_bounds m hm_le).2 (hsk_bounds (m + 1) hm).1 (hsk_bounds (m + 1) hm).2
        (by rw [← sub_nonneg, hdiff]; exact div_nonneg (sub_nonneg.mpr hs12) hn_pos.le)
        (by rw [hdiff]; exact hstep_le)
      have hadd : ((sk (m + 1) - sk 0 : ℚ) : ℝ) =
          ((sk (m + 1) - sk m : ℚ) : ℝ) + ((sk m - sk 0 : ℚ) : ℝ) := by push_cast; ring
      rw [hadd, mul_add]; exact ⟨le_trans ih1 hst.1, by linarith [ih2, hst.2]⟩
  obtain ⟨h0, h1⟩ := hind n le_rfl; have hsk0 : sk 0 = s1 := by dsimp [sk]; simp
  have hskn : sk n = s2 := by dsimp [sk]; rw [div_self hn_pos.ne', one_mul, add_sub_cancel]
  have heq : ∀ (a b : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1), a = b →
      R_J (scaledGuardTable T a ha0 ha1) D hD0 = R_J (scaledGuardTable T b hb0 hb1) D hD0 := by
    rintro a _ ha0 ha1 hb0 hb1 rfl; rfl
  rw [heq (sk 0) s1 _ _ hs10 hs11 hsk0, heq (sk n) s2 _ _ hs20 hs21 hskn] at h0 h1
  rw [hsk0, hskn] at h1
  exact ⟨h0, h1⟩
noncomputable def R_J_guard (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) (t : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
    (s : ℝ) ≤ t ∧ r = R_J (scaledGuardTable T s hs0 hs1) D hD0 }
lemma R_J_guard_eq_rat (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) (hD_pos : 0 < D)
    {s : ℚ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    R_J_guard T D hD0 (s : ℝ) = R_J (scaledGuardTable T s hs0 hs1) D hD0 :=
  le_antisymm (csSup_le ⟨_, s, hs0, hs1, le_rfl, rfl⟩ fun _ ⟨_s', hs'0, hs'1, hs'le, hr⟩ =>
    hr ▸ (scaledGuard_R_J_lipschitz T hD0 hD_pos hs'0 hs'1 hs0 hs1 (Rat.cast_le.mp hs'le)).1)
    (le_csSup ⟨log2 (T.X : ℝ), fun _ ⟨_s', hs'0, hs'1, _, hr⟩ =>
      hr ▸ R_J_scaledGuard_le_log2 T _s' hs'0 hs'1 D hD0⟩ ⟨s, hs0, hs1, le_rfl, rfl⟩)
lemma R_J_guard_mono_and_lip (T : LossTable) {D : ℚ} (hD0 : 0 ≤ D) (hD_pos : 0 < D)
    {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht12 : t1 ≤ t2) (ht2 : t2 ≤ 1) :
    R_J_guard T D hD0 t1 ≤ R_J_guard T D hD0 t2 ∧
    R_J_guard T D hD0 t2 - R_J_guard T D hD0 t1 ≤ (log2 (T.X : ℝ) / (D : ℝ)) * (t2 - t1) := by
  have hne : ∀ t, 0 ≤ t → { r : ℝ | ∃ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
      (s : ℝ) ≤ t ∧ r = R_J (scaledGuardTable T s hs0 hs1) D hD0 }.Nonempty := fun t ht =>
    ⟨_, 0, le_rfl, zero_le_one, by simpa using ht, rfl⟩
  have hbdd : ∀ t, BddAbove { r : ℝ | ∃ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
      (s : ℝ) ≤ t ∧ r = R_J (scaledGuardTable T s hs0 hs1) D hD0 } := fun _ =>
    ⟨log2 (T.X : ℝ), fun _ ⟨s', hs'0, hs'1, _, hr⟩ =>
      hr ▸ R_J_scaledGuard_le_log2 T s' hs'0 hs'1 D hD0⟩
  have hmono : R_J_guard T D hD0 t1 ≤ R_J_guard T D hD0 t2 :=
    csSup_le (hne t1 ht1) fun r ⟨s, hs0, hs1, hle, hr⟩ =>
      le_csSup (hbdd t2) ⟨s, hs0, hs1, le_trans hle ht12, hr⟩
  let L : ℝ := log2 (T.X : ℝ) / (D : ℝ)
  have hL_nn : 0 ≤ L := div_nonneg (log2_nonneg (by exact_mod_cast T.hX)) (Rat.cast_nonneg.mpr hD0)
  have hlip : R_J_guard T D hD0 t2 - R_J_guard T D hD0 t1 ≤ L * (t2 - t1) := by
    by_contra hgt
    have hgt' : L * (t2 - t1) < R_J_guard T D hD0 t2 - R_J_guard T D hD0 t1 := lt_of_not_ge hgt
    let ε : ℝ := (R_J_guard T D hD0 t2 - R_J_guard T D hD0 t1 - L * (t2 - t1)) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hub : R_J_guard T D hD0 t2 ≤ R_J_guard T D hD0 t1 + L * (t2 - t1) + ε := by
      refine csSup_le (hne t2 (le_trans ht1 ht12)) ?_; rintro _ ⟨s2, hs20, hs21, hs2_le, rfl⟩
      by_cases hs2_t1 : (s2 : ℝ) ≤ t1
      · have hmem : R_J (scaledGuardTable T s2 hs20 hs21) D hD0 ≤ R_J_guard T D hD0 t1 :=
          le_csSup (hbdd t1) ⟨s2, hs20, hs21, hs2_t1, rfl⟩
        have h1 : 0 ≤ L * (t2 - t1) := mul_nonneg hL_nn (sub_nonneg.mpr ht12); linarith
      · have ht1_lt : t1 < (s2 : ℝ) := lt_of_not_ge hs2_t1
        obtain ⟨s1, hs10, hs11, hs1_le, hs1_diff⟩ :
            ∃ s1 : ℚ, 0 ≤ s1 ∧ s1 ≤ 1 ∧ (s1 : ℝ) ≤ t1 ∧
              L * ((s2 : ℝ) - (s1 : ℝ)) ≤ L * (t2 - t1) + ε := by
          by_cases ht10 : t1 = 0
          · refine ⟨0, le_rfl, zero_le_one, by rw [ht10, Rat.cast_zero], ?_⟩
            rw [ht10]; simp only [Rat.cast_zero, sub_zero]
            exact le_trans (mul_le_mul_of_nonneg_left hs2_le hL_nn) (by linarith)
          · let δ := min t1 (ε / (L + 1))
            have hδ_pos : 0 < δ := lt_min (lt_of_le_of_ne ht1 (Ne.symm ht10))
              (div_pos hε_pos (by linarith))
            obtain ⟨s1, hs1_lo, hs1_hi⟩ := exists_rat_btwn (sub_lt_self t1 hδ_pos)
            refine ⟨s1, Rat.cast_nonneg.mp (le_trans (sub_nonneg.mpr (min_le_left _ _))
              hs1_lo.le), by exact_mod_cast le_trans hs1_hi.le (le_trans ht12 ht2), hs1_hi.le, ?_⟩
            have hdiff_le : (s2 : ℝ) - (s1 : ℝ) ≤ (t2 - t1) + ε / (L + 1) := by
              have : δ ≤ ε / (L + 1) := min_le_right _ _; linarith
            calc L * ((s2 : ℝ) - (s1 : ℝ)) ≤ L * ((t2 - t1) + ε / (L + 1)) :=
                  mul_le_mul_of_nonneg_left hdiff_le hL_nn
              _ = L * (t2 - t1) + (L / (L + 1)) * ε := by ring
              _ ≤ L * (t2 - t1) + 1 * ε := by gcongr; rw [div_le_one (by linarith)]; linarith
              _ = L * (t2 - t1) + ε := by ring
        have hstep := (scaledGuard_R_J_lipschitz T hD0 hD_pos hs10 hs11 hs20 hs21
          (Rat.cast_le.mp (le_trans hs1_le ht1_lt.le))).2
        have hmem : R_J (scaledGuardTable T s1 hs10 hs11) D hD0 ≤ R_J_guard T D hD0 t1 :=
          le_csSup (hbdd t1) ⟨s1, hs10, hs11, hs1_le, rfl⟩
        push_cast at hstep; linarith
    dsimp [ε] at hub; linarith
  exact ⟨hmono, hlip⟩
noncomputable def sCrit (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ R_J_guard T D hD0 t = R_C T D hD0 }
lemma sCrit_spec (T : LossTable) {D : ℚ} (hD0 : 0 ≤ D) (hD_pos : 0 < D) (hD1 : D ≤ 1) :
    (0 ≤ sCrit T D hD0 ∧ sCrit T D hD0 ≤ 1) ∧
    (R_J T D hD0 = R_C T D hD0 → sCrit T D hD0 = 0) ∧
    (R_J T D hD0 < R_C T D hD0 → R_J_guard T D hD0 (sCrit T D hD0) = R_C T D hD0 ∧
      ∀ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
        R_J (scaledGuardTable T s hs0 hs1) D hD0 < R_C T D hD0 → (s : ℝ) < sCrit T D hD0) := by
  let S := { t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ R_J_guard T D hD0 t = R_C T D hD0 }
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨zero_le_one, le_rfl, ?_⟩
    rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num,
      R_J_guard_eq_rat T D hD0 hD_pos zero_le_one le_rfl]
    have hinv := ((scaled_guard_invariance T 1 zero_le_one le_rfl).2.2 rfl).2 D hD0 hD1
    linarith [hinv.1, hinv.2]
  have hbdd : BddBelow S := ⟨0, fun _ ht => ht.1⟩
  have h01 : 0 ≤ sCrit T D hD0 ∧ sCrit T D hD0 ≤ 1 :=
    ⟨le_csInf ⟨1, h1_mem⟩ fun _ ht => ht.1, csInf_le hbdd h1_mem⟩
  have heq_add : R_J T D hD0 = R_C T D hD0 → sCrit T D hD0 = 0 := fun heq => by
    have h0_mem : (0 : ℝ) ∈ S := by
      refine ⟨le_rfl, zero_le_one, ?_⟩
      rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num,
        R_J_guard_eq_rat T D hD0 hD_pos le_rfl zero_le_one]
      have hinv := ((scaled_guard_invariance T 0 le_rfl zero_le_one).2.1
        (by rw [Rat.cast_zero]; positivity : ((0 : ℚ) : ℝ) ≤ 1 / (T.Q : ℝ))).2 D hD0 hD1
      linarith [hinv.2.1, heq]
    exact le_antisymm (csInf_le hbdd h0_mem) h01.1
  have hstrict : R_J T D hD0 < R_C T D hD0 → R_J_guard T D hD0 (sCrit T D hD0) = R_C T D hD0 ∧
      ∀ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
        R_J (scaledGuardTable T s hs0 hs1) D hD0 < R_C T D hD0 →
          (s : ℝ) < sCrit T D hD0 := fun _ => by
    have ha_le_RC : R_J_guard T D hD0 (sCrit T D hD0) ≤ R_C T D hD0 := by
      have hm := (R_J_guard_mono_and_lip T hD0 hD_pos h01.1 h01.2 le_rfl).1; linarith [h1_mem.2.2]
    have ha_eq_RC : R_J_guard T D hD0 (sCrit T D hD0) = R_C T D hD0 := by
      by_contra hne; have ha_lt := lt_of_le_of_ne ha_le_RC hne
      let L : ℝ := log2 (T.X : ℝ) / (D : ℝ)
      have hL_nn : 0 ≤ L := div_nonneg (log2_nonneg (by exact_mod_cast T.hX))
        (Rat.cast_nonneg.mpr hD0)
      have ha_lt1 : sCrit T D hD0 < 1 := by
        by_contra hge
        rw [le_antisymm h01.2 (le_of_not_gt hge), h1_mem.2.2] at ha_lt; exact lt_irrefl _ ha_lt
      let δ := min ((1 - sCrit T D hD0) / 2)
        ((R_C T D hD0 - R_J_guard T D hD0 (sCrit T D hD0)) / (2 * (L + 1)))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
      have hlb : sCrit T D hD0 + δ ≤ sCrit T D hD0 := by
        refine le_csInf ⟨1, h1_mem⟩ fun t ht => ?_; by_contra htl
        have htl' : t < sCrit T D hD0 + δ := lt_of_not_ge htl
        have hlip := (R_J_guard_mono_and_lip T hD0 hD_pos h01.1 (csInf_le hbdd ht) ht.2.1).2
        have hL_mul : L * (t - sCrit T D hD0) ≤
            (R_C T D hD0 - R_J_guard T D hD0 (sCrit T D hD0)) / 2 := by
          calc L * (t - sCrit T D hD0) ≤ L * δ := mul_le_mul_of_nonneg_left (by linarith) hL_nn
            _ ≤ (L + 1) * ((R_C T D hD0 - R_J_guard T D hD0 (sCrit T D hD0)) /
                (2 * (L + 1))) := mul_le_mul (by linarith) (min_le_right _ _) hδ_pos.le
                (by linarith)
            _ = _ := by field_simp [show L + 1 ≠ 0 by linarith]
        rw [ht.2.2] at hlip; linarith
      linarith
    refine ⟨ha_eq_RC, fun s hs0 hs1 hs_lt => ?_⟩; by_contra hle
    have hm := (R_J_guard_mono_and_lip T hD0 hD_pos h01.1 (le_of_not_gt hle)
      (by exact_mod_cast hs1 : (s : ℝ) ≤ 1)).1
    rw [ha_eq_RC, R_J_guard_eq_rat T D hD0 hD_pos hs0 hs1] at hm; linarith
  exact ⟨h01, heq_add, hstrict⟩
def v323Cols : Fin 6 → Fin 3 → ℚ :=
  ![![0, (H323 : ℚ), (H323 : ℚ)], ![9 * ((H323 : ℚ) - 10) / (H323 : ℚ), 10, 10],
    ![9 * ((H323 : ℚ) - 9) / (H323 : ℚ), 12, 9],
    ![9 * ((H323 : ℚ) - 12) / ((H323 : ℚ) - 6), 6 * (H323 : ℚ) / ((H323 : ℚ) - 6),
      (12 * (H323 : ℚ) - 90) / ((H323 : ℚ) - 6)], ![9, (H323 : ℚ), 0], ![18, 0, 15]]
lemma v323Cols_bounds (k : Fin 6) (x : Fin 3) : 0 ≤ v323Cols k x ∧ v323Cols k x ≤ H323 := by
  fin_cases k <;> fin_cases x <;> norm_num [v323Cols, H323]
def guardPath323 (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : LossTable where
  X := 3; Q := 3; A := 6; hX := by decide
  hQ := by decide
  hA := by decide
  c x q a :=
    if hq : q.1 < 2 then
      table323.c (Fin.cast (show 3 = table323.X from rfl) x)
        (Fin.cast (show 2 = table323.Q from rfl) ⟨q.1, hq⟩)
        (Fin.cast (show 3 = table323.A from rfl) ⟨a.1 % 3, Nat.mod_lt _ (by decide)⟩)
    else s * (v323Cols a x / H323)
  h_bounds x q a := by
    dsimp; split_ifs with hq
    · exact table323.h_bounds (Fin.cast (show 3 = table323.X from rfl) x)
        (Fin.cast (show 2 = table323.Q from rfl) ⟨q.1, hq⟩)
        (Fin.cast (show 3 = table323.A from rfl) ⟨a.1 % 3, Nat.mod_lt _ (by decide)⟩)
    · have hb := v323Cols_bounds a x; have hH : (0 : ℚ) < H323 := by norm_num [H323]
      exact ⟨mul_nonneg hs0 (div_nonneg hb.1 hH.le),
        le_trans (mul_le_of_le_one_right hs0 ((div_le_one hH).mpr hb.2)) hs1⟩
  h_row_min x q := by
    by_cases hq : q.1 < 2
    · obtain ⟨a0, ha0⟩ := table323.h_row_min (Fin.cast (show 3 = table323.X from rfl) x)
        (Fin.cast (show 2 = table323.Q from rfl) ⟨q.1, hq⟩)
      refine ⟨⟨a0.1, by have : a0.1 < 3 := a0.2; omega⟩, ?_⟩
      dsimp; simp only [hq, ↓reduceDIte]
      have hmod : (⟨a0.1 % 3, by have : a0.1 < table323.A := a0.2; omega⟩ : Fin table323.A) =
          a0 := Fin.ext (Nat.mod_eq_of_lt a0.2)
      exact (congrArg (table323.c _ _) hmod).trans ha0
    · fin_cases x <;> [exact ⟨0, by dsimp; simp [hq, v323Cols]⟩;
        exact ⟨5, by dsimp; simp [hq, v323Cols]⟩; exact ⟨4, by dsimp; simp [hq, v323Cols]⟩]
lemma guardPath323_X (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (guardPath323 s hs0 hs1).X = 3 := rfl
lemma guardPath323_Q (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (guardPath323 s hs0 hs1).Q = 3 := rfl
lemma guardPath323_A (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (guardPath323 s hs0 hs1).A = 6 := rfl
lemma guardPath323_c_apply (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (x : Fin (guardPath323 s hs0 hs1).X)
    (q : Fin (guardPath323 s hs0 hs1).Q)
    (a : Fin (guardPath323 s hs0 hs1).A) :
    (guardPath323 s hs0 hs1).c x q a =
      if _hq : q.1 < 2 then
        (rawLoss323 x.1 q.1 (a.1 % 3) : ℚ) / H323
      else
        s * (v323Cols (Fin.cast (guardPath323_A s hs0 hs1) a)
          (Fin.cast (guardPath323_X s hs0 hs1) x) / H323) := rfl
private lemma guardPath323_c_raw (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (x : Fin 3) (q : Fin 3) (a : Fin 6) :
    (guardPath323 s hs0 hs1).c x q a =
      if _hq : q.1 < 2 then (rawLoss323 x.1 q.1 (a.1 % 3) : ℚ) / H323
      else s * (v323Cols a x / H323) := rfl
def P323 (l : Fin 3 → ℝ) : Prop :=
  (∀ x, 0 ≤ l x) ∧
  9 * (H323 : ℝ) ≤ (H323 : ℝ) * l 0 + 9 * l 1 ∧
  9 * (H323 : ℝ) ≤ (H323 : ℝ) * l 0 + 9 * l 2 ∧
  36 ≤ 2 * l 0 + 3 * l 1 ∧
  30 ≤ l 1 + 2 * l 2 ∧
  9 * (H323 : ℝ) ≤ 9 * l 1 + ((H323 : ℝ) - 12) * l 2
def sL323 : ℚ := (67 * (H323 : ℚ) - 252) / (105 * (H323 : ℚ) - 810)
private lemma sL323_bounds : 0 ≤ sL323 ∧ sL323 ≤ 1 := by norm_num [sL323, H323]
private lemma table323_uv_in_P323 (l : Word table323.X (1 : ℕ+).1 → ℝ)
    (hl : IsUpperVector table323 1 l) :
    P323 (fun x => (H323 : ℝ) * l (fun _ => Fin.cast table323_X.symm x)) := by
  let lF : Fin table323.X → ℝ := fun x => l (fun _ => x)
  have hlF : IsUpperVector table323 1 (fun w => lF (w 0)) := by
    rw [show (fun w : Word table323.X (1 : ℕ+).1 => lF (w 0)) = l from funext fun w =>
      congrArg l (funext fun i => (word_pnat1_eq0 w i).symm)]
    exact hl
  have hm := (isUpperVector_one_iff table323 lF).mp hlF
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have hH_gt : (30 : ℝ) < H323 := by norm_num [H323]
  have hHp9 : (0 : ℝ) < (H323 : ℝ) + 9 := by positivity
  have hHm3 : (0 : ℝ) < (H323 : ℝ) - 3 := by linarith
  have htest : ∀ (p : Fin 3 → ℝ) (q : Fin 2) (b sc : ℝ), 0 ≤ sc → IsProbDist p →
      (∀ a : Fin 3, b ≤ ∑ x : Fin 3, p x * (table323.c (Fin.cast table323_X.symm x)
        (Fin.cast table323_Q.symm q) (Fin.cast table323_A.symm a) : ℝ)) →
      sc * b ≤ ∑ x : Fin 3, (sc * p x) * l (fun _ => Fin.cast table323_X.symm x) :=
      fun p q b sc hsc hp ha => by
    let pT : Fin table323.X → ℝ := fun x => p (Fin.cast table323_X x)
    have hpT : IsProbDist pT := ⟨fun x => hp.1 _,
      (Fintype.sum_equiv (Fin.castOrderIso table323_X).toEquiv _ p (fun _ => rfl)).trans hp.2⟩
    have haT : ∀ a : Fin table323.A, b ≤ ∑ x : Fin table323.X, pT x *
        (table323.c x (Fin.cast table323_Q.symm q) a : ℝ) := fun a => by
      refine le_trans (ha (Fin.cast table323_A a)) (le_of_eq ?_)
      exact (Fintype.sum_equiv (Fin.castOrderIso table323_X).toEquiv _ _ (fun _ => rfl)).symm
    have hle := le_trans (le_trans (Finset.le_inf' (fin_univ_nonempty table323.hA) _ fun a _ =>
      haT a) (Finset.le_sup' (fun q' => h_q table323 pT q')
        (Finset.mem_univ (Fin.cast table323_Q.symm q)))) (hm.2 pT hpT)
    have hsum_eq : ∑ x : Fin table323.X, pT x * lF x =
        ∑ x : Fin 3, p x * l (fun _ => Fin.cast table323_X.symm x) :=
      Fintype.sum_equiv (Fin.castOrderIso table323_X).toEquiv _ _ (fun _ => rfl)
    rw [hsum_eq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hsc; rw [Finset.mul_sum] at hmul
    exact le_trans hmul (le_of_eq (Finset.sum_congr rfl fun x _ => by ring))
  refine ⟨fun x => mul_nonneg hH_pos.le (hm.1 (Fin.cast table323_X.symm x)).1, ?_, ?_, ?_, ?_, ?_⟩
  · have h := htest ![(H323 : ℝ) / ((H323 : ℝ) + 9), 9 / ((H323 : ℝ) + 9), 0] 0
      (9 / ((H323 : ℝ) + 9)) ((H323 : ℝ) * ((H323 : ℝ) + 9)) (by positivity)
      ⟨fun x => by
        fin_cases x <;>
          [exact div_nonneg hH_pos.le hHp9.le;
            exact div_nonneg (by norm_num) hHp9.le; exact le_rfl],
        by
          rw [Fin.sum_univ_three]
          change (H323 : ℝ) / ((H323 : ℝ) + 9) + 9 / ((H323 : ℝ) + 9) + 0 = 1
          rw [add_zero, ← add_div, div_self hHp9.ne']⟩ fun a => by
      fin_cases a <;> simp [Fin.sum_univ_three, table323_c_apply, rawLoss323] <;>
        field_simp [hH_pos.ne', hHp9.ne'] <;> nlinarith [hH_gt]
    rw [Fin.sum_univ_three] at h; dsimp at h ⊢
    simp only [zero_mul, mul_zero, add_zero] at h
    field_simp [hHp9.ne'] at h; nlinarith [hH_pos.le]
  · have h := htest ![(H323 : ℝ) / ((H323 : ℝ) + 9), 0, 9 / ((H323 : ℝ) + 9)] 0
      (9 / ((H323 : ℝ) + 9)) ((H323 : ℝ) * ((H323 : ℝ) + 9)) (by positivity)
      ⟨fun x => by
        fin_cases x <;>
          [exact div_nonneg hH_pos.le hHp9.le;
            exact le_rfl; exact div_nonneg (by norm_num) hHp9.le],
        by
          rw [Fin.sum_univ_three]
          change (H323 : ℝ) / ((H323 : ℝ) + 9) + 0 + 9 / ((H323 : ℝ) + 9) = 1
          rw [add_zero, ← add_div, div_self hHp9.ne']⟩ fun a => by
      fin_cases a <;> simp [Fin.sum_univ_three, table323_c_apply, rawLoss323] <;>
        field_simp [hH_pos.ne', hHp9.ne'] <;> nlinarith [hH_gt]
    rw [Fin.sum_univ_three] at h; dsimp at h ⊢
    simp only [zero_mul, mul_zero, add_zero] at h
    field_simp [hHp9.ne'] at h; nlinarith [hH_pos.le]
  · have h := htest ![2 / 5, 3 / 5, 0] 1 (36 / (5 * (H323 : ℝ))) (5 * (H323 : ℝ)) (by positivity)
      ⟨fun x => by fin_cases x <;> [norm_num; norm_num; exact le_rfl],
        by rw [Fin.sum_univ_three]; change (2 / 5 : ℝ) + 3 / 5 + 0 = 1; norm_num⟩
      fun a => by
      fin_cases a <;> simp [Fin.sum_univ_three, table323_c_apply, rawLoss323] <;>
        field_simp [hH_pos.ne'] <;> nlinarith [hH_gt]
    rw [Fin.sum_univ_three] at h; dsimp at h ⊢
    simp only [zero_mul, mul_zero, add_zero] at h
    field_simp [hH_pos.ne'] at h; linarith
  · have h := htest ![0, 1 / 3, 2 / 3] 1 (10 / (H323 : ℝ)) (3 * (H323 : ℝ)) (by positivity)
      ⟨fun x => by fin_cases x <;> [exact le_rfl; norm_num; norm_num],
        by rw [Fin.sum_univ_three]; change (0 : ℝ) + 1 / 3 + 2 / 3 = 1; norm_num⟩
      fun a => by
      fin_cases a <;> simp [Fin.sum_univ_three, table323_c_apply, rawLoss323] <;>
        field_simp [hH_pos.ne'] <;> nlinarith [hH_gt]
    rw [Fin.sum_univ_three] at h; dsimp at h ⊢
    simp only [zero_mul, mul_zero, zero_add] at h
    field_simp [hH_pos.ne'] at h; linarith
  · have h := htest ![0, 9 / ((H323 : ℝ) - 3), ((H323 : ℝ) - 12) / ((H323 : ℝ) - 3)] 1
      (9 / ((H323 : ℝ) - 3)) ((H323 : ℝ) * ((H323 : ℝ) - 3)) (by positivity)
      ⟨fun x => by
        fin_cases x <;> [exact le_rfl; exact div_nonneg (by norm_num) hHm3.le;
          exact div_nonneg (by linarith [hH_gt]) hHm3.le],
        by
          rw [Fin.sum_univ_three]
          change (0 : ℝ) + 9 / ((H323 : ℝ) - 3) + ((H323 : ℝ) - 12) / ((H323 : ℝ) - 3) = 1
          rw [zero_add, ← add_div,
            show (9 : ℝ) + ((H323 : ℝ) - 12) = (H323 : ℝ) - 3 by ring, div_self hHm3.ne']⟩
      fun a => by
      fin_cases a <;> simp [Fin.sum_univ_three, table323_c_apply, rawLoss323] <;>
        field_simp [hH_pos.ne', hHm3.ne'] <;> nlinarith [hH_gt]
    rw [Fin.sum_univ_three] at h; dsimp at h ⊢
    simp only [zero_mul, mul_zero, zero_add] at h
    field_simp [hHm3.ne'] at h; nlinarith [hH_pos.le]
private lemma v323Cols_uv (k : Fin 6) :
    IsUpperVector table323 1 (fun w => (v323Cols k (w 0) : ℝ) / H323) := by
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have hH_m6 : (0 : ℝ) < (H323 : ℝ) - 6 := by norm_num [H323]
  refine (isUpperVector_one_iff table323 _).mpr ⟨fun x => ⟨div_nonneg (Rat.cast_nonneg.mpr
    (v323Cols_bounds k (Fin.cast table323_X x)).1) hH_pos.le, (div_le_one hH_pos).mpr
    (Rat.cast_le.mpr (v323Cols_bounds k (Fin.cast table323_X x)).2)⟩,
    fun p hp => Finset.sup'_le (fin_univ_nonempty table323.hQ) _ fun q _ => ?_⟩
  have hq_rew : q = Fin.cast table323_Q.symm (Fin.cast table323_Q q) := Fin.ext rfl
  rw [hq_rew]; generalize Fin.cast table323_Q q = q2
  have h_of_mix : ∀ (μ : Fin 3 → ℝ), IsProbDist μ →
      (∀ x : Fin 3, ∑ a : Fin 3, μ a * (table323.c (Fin.cast table323_X.symm x)
        (Fin.cast table323_Q.symm q2) (Fin.cast table323_A.symm a) : ℝ) ≤
        (v323Cols k x : ℝ) / H323) →
      h_q table323 p (Fin.cast table323_Q.symm q2) ≤ ∑ x : Fin table323.X,
        p x * ((v323Cols k (Fin.cast table323_X x) : ℝ) / H323) := fun μ hμ hrow => by
    let S : ℝ := ∑ x : Fin table323.X, p x * ∑ a : Fin 3,
      μ a * (table323.c x (Fin.cast table323_Q.symm q2) (Fin.cast table323_A.symm a) : ℝ)
    have hswap : S = ∑ a : Fin 3, μ a * ∑ x : Fin table323.X,
        p x * (table323.c x (Fin.cast table323_Q.symm q2) (Fin.cast table323_A.symm a) : ℝ) := by
      dsimp [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring
    have hle_S : h_q table323 p (Fin.cast table323_Q.symm q2) ≤ S := by
      rw [hswap]
      calc ∑ a, μ a * ∑ x, p x * (table323.c x (Fin.cast table323_Q.symm q2)
            (Fin.cast table323_A.symm a) : ℝ)
          ≥ ∑ a, μ a * h_q table323 p (Fin.cast table323_Q.symm q2) := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left
              (Finset.inf'_le _ (Finset.mem_univ (Fin.cast table323_A.symm a))) (hμ.1 a)
        _ = h_q table323 p (Fin.cast table323_Q.symm q2) := by rw [← Finset.sum_mul, hμ.2, one_mul]
    exact le_trans hle_S (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hrow (Fin.cast table323_X x)) (hp.1 x))
  fin_cases q2
  · let lam0 : ℝ := match k.1 with
      | 0 => 0 | 1 => 1 - 10 / (H323 : ℝ) | 2 => 1 - 9 / (H323 : ℝ)
      | 3 => 1 - 6 / ((H323 : ℝ) - 6) | _ => 1
    refine h_of_mix ![lam0, 1 - lam0, 0] ⟨fun a => by
      fin_cases k <;> fin_cases a <;> simp [lam0] <;> norm_num [H323],
      by rw [Fin.sum_univ_three]; simp⟩ fun x => by
      fin_cases k <;> fin_cases x <;>
        simp [Fin.sum_univ_three, lam0, v323Cols, table323_c_apply, rawLoss323] <;>
        field_simp [hH_pos.ne', hH_m6.ne'] <;> norm_num [H323]
  · let w : Fin 3 → ℝ := match k.1 with
      | 1 => ![1 / 6, 5 / 6, 0]
      | 3 => ![((H323 : ℝ) - 12) / (2 * ((H323 : ℝ) - 6)), (H323 : ℝ) / (2 * ((H323 : ℝ) - 6)), 0]
      | 4 => ![0, 0, 1] | 5 => ![1, 0, 0] | _ => ![0, 1, 0]
    refine h_of_mix w ⟨fun a => by
      fin_cases k <;> fin_cases a <;> (dsimp [w]; simp) <;> norm_num [H323],
      by fin_cases k <;> (rw [Fin.sum_univ_three]; dsimp [w]; simp) <;>
        field_simp [hH_m6.ne'] <;> ring⟩ fun x => by
      fin_cases k <;> fin_cases x <;>
        simp [Fin.sum_univ_three, w, v323Cols, table323_c_apply, rawLoss323] <;>
        field_simp [hH_pos.ne', hH_m6.ne'] <;> norm_num [H323]
private lemma P323_dominates (l : Fin 3 → ℝ) (hl : P323 l) :
    ∃ μ : Fin 6 → ℝ, IsProbDist μ ∧ ∀ x : Fin 3, ∑ k : Fin 6, μ k * (v323Cols k x : ℝ) ≤ l x := by
  refine polytope_dominates_of_dual_min (by decide) (by decide) (fun k x => (v323Cols k x : ℝ)) l
    fun p hp => ?_
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ _⟩
    (fun j : Fin 6 => ∑ x : Fin 3, p x * (v323Cols j x : ℝ))
  refine ⟨k, ?_⟩; have hmin : ∀ j : Fin 6, ∑ x : Fin 3, p x * (v323Cols k x : ℝ) ≤
      ∑ x : Fin 3, p x * (v323Cols j x : ℝ) := fun j =>
    hk.symm ▸ Finset.inf'_le (fun m : Fin 6 => ∑ x : Fin 3, p x * (v323Cols m x : ℝ))
      (Finset.mem_univ j)
  let H : ℝ := H323; have hH_gt : 30 < H := by dsimp [H]; norm_num [H323]
  have hH_pos : 0 < H := by linarith
  have hH6 : 0 < H - 6 := by linarith
  have hH10 : 0 < H - 10 := by linarith
  have hH15 : 0 < H - 15 := by linarith
  have hH30 : 0 < H - 30 := by linarith
  have hp0 := hp.1 0; have hp1 := hp.1 1; have hp2 := hp.1 2
  have hl0 := hl.1 0; have hl1 := hl.1 1; have hl2 := hl.1 2
  have hC0 : 0 ≤ H * l 0 + 9 * l 1 - 9 * H := sub_nonneg.mpr hl.2.1
  have hC1 : 0 ≤ H * l 0 + 9 * l 2 - 9 * H := sub_nonneg.mpr hl.2.2.1
  have hC2 : 0 ≤ 2 * l 0 + 3 * l 1 - 36 := sub_nonneg.mpr hl.2.2.2.1
  have hC3 : 0 ≤ l 1 + 2 * l 2 - 30 := sub_nonneg.mpr hl.2.2.2.2.1
  have hC4 : 0 ≤ 9 * l 1 + (H - 12) * l 2 - 9 * H := sub_nonneg.mpr hl.2.2.2.2.2
  let D := fun j : Fin 6 => ∑ x : Fin 3, p x * (v323Cols j x : ℝ)
  have hd : ∀ j : Fin 6, 0 ≤ D j - D k := fun j => sub_nonneg.mpr (hmin j)
  have hHn : (H323 : ℝ) ≠ 0 := hH_pos.ne'
  have hH6n : (H323 : ℝ) - 6 ≠ 0 := hH6.ne'
  have hH10n : (H323 : ℝ) - 10 ≠ 0 := hH10.ne'
  have hH15n : (H323 : ℝ) - 15 ≠ 0 := hH15.ne'
  have hH30n : (H323 : ℝ) - 30 ≠ 0 := hH30.ne'
  fin_cases k <;> dsimp only
  · rw [← sub_nonneg]; change 0 ≤ (∑ x, p x * l x) - D 0
    have hid : (∑ x, p x * l x) - D 0 = (H / (9 * (H - 10)) * (D 1 - D 0)) * l 0 +
        (p 1 / 9) * (H * l 0 + 9 * l 1 - 9 * H) + (p 2 / 9) * (H * l 0 + 9 * l 2 - 9 * H) := by
      simp [Fin.sum_univ_three, D, H, v323Cols]
      field_simp [hHn, hH10n]; ring
    rw [hid]; have hd1 : 0 ≤ D 1 - D 0 := hd 1; positivity
  · rw [← sub_nonneg]; change 0 ≤ (∑ x, p x * l x) - D 1
    have hid : (∑ x, p x * l x) - D 1 = (1 / 27 * (D 2 - D 1)) * (H * l 0 + 9 * l 1 - 9 * H) +
        ((H - 6) / (54 * (H - 15)) * (D 3 - D 1)) * (H * l 0 + 9 * l 2 - 9 * H) +
        (1 / (3 * (H - 10)) * (D 0 - D 1)) * (l 1 + 2 * l 2 - 30) := by
      simp [Fin.sum_univ_three, D, H, v323Cols]
      field_simp [hHn, hH6n, hH10n, hH15n]; ring
    rw [hid]; have hd0 : 0 ≤ D 0 - D 1 := hd 0; have hd2 : 0 ≤ D 2 - D 1 := hd 2
    have hd3 : 0 ≤ D 3 - D 1 := hd 3; positivity
  · rw [← sub_nonneg]; change 0 ≤ (∑ x, p x * l x) - D 2
    have hid : (∑ x, p x * l x) - D 2 = (p 0 / H) * (H * l 0 + 9 * l 2 - 9 * H) +
        (1 / (H - 30) * (D 4 - D 2)) * (l 1 + 2 * l 2 - 30) +
        (1 / (H - 30) * (D 1 - D 2)) * (9 * l 1 + (H - 12) * l 2 - 9 * H) := by
      simp [Fin.sum_univ_three, D, H, v323Cols]
      field_simp [hHn, hH30n]; ring
    rw [hid]; have hd1 : 0 ≤ D 1 - D 2 := hd 1; have hd4 : 0 ≤ D 4 - D 2 := hd 4; positivity
  · rw [← sub_nonneg]; change 0 ≤ (∑ x, p x * l x) - D 3
    have hid : (∑ x, p x * l x) - D 3 = (1 / (9 * H) * (D 5 - D 3)) * (H * l 0 + 9 * l 1 - 9 * H) +
        (H / (12 * (H - 15)) * (D 1 - D 3)) * (2 * l 0 + 3 * l 1 - 36) +
        (p 2 / 2) * (l 1 + 2 * l 2 - 30) := by
      simp [Fin.sum_univ_three, D, H, v323Cols]
      field_simp [hHn, hH6n, hH15n]; ring
    rw [hid]; have hd1 : 0 ≤ D 1 - D 3 := hd 1; have hd5 : 0 ≤ D 5 - D 3 := hd 5; positivity
  · rw [← sub_nonneg]; change 0 ≤ (∑ x, p x * l x) - D 4
    have hid : (∑ x, p x * l x) - D 4 = (1 / 9 * (D 2 - D 4)) * l 2 +
        (p 0 / H) * (H * l 0 + 9 * l 2 - 9 * H) +
        (p 1 / 9) * (9 * l 1 + (H - 12) * l 2 - 9 * H) := by
      simp [Fin.sum_univ_three, D, H, v323Cols]; field_simp [hHn]; ring
    rw [hid]; have hd2 : 0 ≤ D 2 - D 4 := hd 2; positivity
  · rw [← sub_nonneg]; change 0 ≤ (∑ x, p x * l x) - D 5
    have hid : (∑ x, p x * l x) - D 5 = ((H - 6) / (6 * H) * (D 3 - D 5)) * l 1 +
        (p 0 / 2) * (2 * l 0 + 3 * l 1 - 36) + (p 2 / 2) * (l 1 + 2 * l 2 - 30) := by
      simp [Fin.sum_univ_three, D, H, v323Cols]
      field_simp [hHn, hH6n]; ring
    rw [hid]; have hd3 : 0 ≤ D 3 - D 5 := hd 3; positivity
private lemma table323_gHat_le_uv1 {l : Fin 3 → ℝ}
    (hl : IsUpperVector table323 1 (fun w => l (w 0)))
    {p : Fin 3 → ℝ} (hp : IsProbDist p) : gHat table323 p ≤ ∑ x : Fin 3, p x * l x := by
  refine csSup_le ⟨g table323 p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _),
    fun _ => 1, fun _ => p, ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp,
      fun _ => by simp⟩, by simp⟩ ?_
  rintro _ ⟨n, _, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
  have hm := ((isUpperVector_one_iff table323 _).mp hl).2
  calc ∑ i, lam i * g table323 (ps i)
      ≤ ∑ i, lam i * ∑ x, ps i x * l x := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hm (ps i) (hps i)) (hlam.1 i)
    _ = ∑ x, (∑ i, lam i * ps i x) * l x := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ x, p x * l x := Finset.sum_congr rfl fun x _ => by rw [hsplit x]
private lemma guardPath323_hq_old (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (p : Fin (guardPath323 s hs0 hs1).X → ℝ) (q : Fin 2) :
    h_q (guardPath323 s hs0 hs1) p ⟨q.1, by rw [guardPath323_Q]; exact Nat.lt_succ_of_lt q.2⟩ =
      h_q table323 (fun x => p ⟨x.1, x.2⟩) (Fin.cast table323_Q.symm q) := by
  let G := guardPath323 s hs0 hs1; let pT : Fin table323.X → ℝ := fun x => p ⟨x.1, x.2⟩
  refine le_antisymm (Finset.le_inf' (fin_univ_nonempty table323.hA) _ fun a _ =>
    le_trans (Finset.inf'_le _ (Finset.mem_univ
      (⟨a.1, by
        rw [guardPath323_A]
        exact lt_trans (Nat.lt_of_lt_of_eq a.2 table323_A) (by decide)⟩ : Fin G.A)))
      (le_of_eq <| Fintype.sum_equiv (Fin.castOrderIso
        ((guardPath323_X s hs0 hs1).trans table323_X.symm)).toEquiv _ _ fun x => by
        dsimp only [G, pT]
        refine congrArg₂ (· * ·) (congrArg p (Fin.ext rfl)) ?_
        rw [guardPath323_c_apply, table323_c_apply]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true q.2)]
        have ha_mod : a.1 % 3 = a.1 :=
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq a.2 table323_A)
        have hx_eq : x.1 = ((Fin.castOrderIso
            ((guardPath323_X s hs0 hs1).trans table323_X.symm)).toEquiv x).1 := rfl
        rw [ha_mod, ← hx_eq]; rfl))
    (Finset.le_inf' (fin_univ_nonempty G.hA) _ fun a _ =>
      le_trans (Finset.inf'_le _ (Finset.mem_univ (Fin.cast table323_A.symm
        ⟨(Fin.cast (guardPath323_A s hs0 hs1) a).1 % 3, Nat.mod_lt _ (by decide)⟩)))
        (le_of_eq <| Fintype.sum_equiv (Fin.castOrderIso
          (table323_X.trans (guardPath323_X s hs0 hs1).symm)).toEquiv _ _ fun x => by
          dsimp only [G, pT]
          refine congrArg₂ (· * ·) (congrArg p (Fin.ext rfl)) ?_
          rw [table323_c_apply, guardPath323_c_apply]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true q.2)]
          have hx_eq : x.1 = ((Fin.castOrderIso
              (table323_X.trans (guardPath323_X s hs0 hs1).symm)).toEquiv x).1 := rfl
          rw [← hx_eq]; rfl))

private lemma guardPath323_hq2 (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (p : Fin (guardPath323 s hs0 hs1).X → ℝ) (hp : IsProbDist p) :
    h_q (guardPath323 s hs0 hs1) p ⟨2, by rw [guardPath323_Q]; decide⟩ =
      (s : ℝ) * gHat table323 (fun x => p ⟨x.1, x.2⟩) := by
  let G := guardPath323 s hs0 hs1; let pT : Fin table323.X → ℝ := fun x => p ⟨x.1, x.2⟩
  have hpT : IsProbDist pT := ⟨fun x => hp.1 _, hp.2⟩
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  rw [gHat_eq_inf_guardCols table323 pT hpT]
  have hG_ne : (Finset.univ : Finset (guardCols table323)).Nonempty :=
    ⟨⟨fun _ => 1, one_mem_guardCols table323⟩, Finset.mem_univ _⟩
  let p3 : Fin 3 → ℝ := fun x => p (Fin.cast (guardPath323_X s hs0 hs1).symm x)
  have hp3_nn : ∀ x : Fin 3, 0 ≤ p3 x := fun x => hp.1 _
  have hval : ∀ a : Fin 6,
      (∑ x : Fin 3, p3 x * (G.c (Fin.cast (guardPath323_X s hs0 hs1).symm x)
        ⟨2, by rw [guardPath323_Q]; decide⟩
        (Fin.cast (guardPath323_A s hs0 hs1).symm a) : ℝ)) =
      (s : ℝ) * ∑ x : Fin 3, p3 x * ((v323Cols a x : ℝ) / H323) := fun a => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [G]; rw [guardPath323_c_apply]; dsimp only
    simp only [show ¬ (2 : ℕ) < 2 by decide, ↓reduceDIte]
    have ha_c : Fin.cast (guardPath323_A s hs0 hs1)
        (Fin.cast (guardPath323_A s hs0 hs1).symm a) = a := Fin.ext rfl
    have hx_c : Fin.cast (guardPath323_X s hs0 hs1)
        (Fin.cast (guardPath323_X s hs0 hs1).symm x) = x := Fin.ext rfl
    rw [ha_c, hx_c]; push_cast; ring
  apply le_antisymm
  · obtain ⟨c, _, hc_min⟩ := Finset.exists_mem_eq_inf' hG_ne
      (fun c : guardCols table323 => ∑ x : Fin 3, p3 x * (c.1 x : ℝ))
    have hc_minT : (Finset.univ.inf' hG_ne
        (fun l : guardCols table323 => ∑ x : Fin table323.X, pT x * (l.1 x : ℝ))) =
        ∑ x : Fin 3, p3 x * (c.1 x : ℝ) := by
      have hinf : (Finset.univ.inf' hG_ne
          (fun l : guardCols table323 => ∑ x : Fin table323.X, pT x * (l.1 x : ℝ))) =
          Finset.univ.inf' hG_ne
            (fun l : guardCols table323 => ∑ x : Fin 3, p3 x * (l.1 x : ℝ)) :=
        congrArg (Finset.univ.inf' hG_ne) (funext fun l =>
          Fintype.sum_equiv (Fin.castOrderIso table323_X).toEquiv _ _ fun x =>
            congrArg₂ (· * ·) (congrArg p (Fin.ext rfl)) rfl)
      exact hinf.trans hc_min
    rw [hc_minT]; obtain ⟨μ, hμ, hdom⟩ := P323_dominates
      (fun x => (H323 : ℝ) * (c.1 (Fin.cast table323_X.symm x) : ℝ))
      (table323_uv_in_P323 (fun w => (c.1 (w 0) : ℝ))
        (guardCols_isUpperVector table323 c.1 c.2).2)
    have hdot_le : ∑ a : Fin 6, μ a * ∑ x : Fin 3, p3 x * ((v323Cols a x : ℝ) / H323) ≤
        ∑ x : Fin 3, p3 x * (c.1 x : ℝ) := by
      calc ∑ a, μ a * ∑ x, p3 x * ((v323Cols a x : ℝ) / H323)
          = ∑ x, p3 x * ((∑ a, μ a * (v323Cols a x : ℝ)) / H323) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_div, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            ((div_le_iff₀ hH_pos).mpr (by
              have hdx := hdom x
              rw [show c.1 (Fin.cast table323_X.symm x) = c.1 x from
                congrArg c.1 (Fin.ext rfl)] at hdx
              linarith [hdx])) (hp3_nn x)
    calc h_q G p ⟨2, by rw [guardPath323_Q]; decide⟩ =
          ∑ a : Fin 6, μ a * h_q G p ⟨2, by rw [guardPath323_Q]; decide⟩ := by
          rw [← Finset.sum_mul, hμ.2, one_mul]
      _ ≤ ∑ a : Fin 6, μ a * ∑ x : Fin 3, p3 x *
            (G.c (Fin.cast (guardPath323_X s hs0 hs1).symm x)
              ⟨2, by rw [guardPath323_Q]; decide⟩
              (Fin.cast (guardPath323_A s hs0 hs1).symm a) : ℝ) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (Finset.mem_univ
              (Fin.cast (guardPath323_A s hs0 hs1).symm a))) (hμ.1 a)
      _ = (s : ℝ) * ∑ a : Fin 6, μ a *
            ∑ x : Fin 3, p3 x * ((v323Cols a x : ℝ) / H323) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hval a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdot_le (Rat.cast_nonneg.mpr hs0)
  · refine Finset.le_inf' (fin_univ_nonempty G.hA) _ fun a _ => ?_
    let a6 : Fin 6 := Fin.cast (guardPath323_A s hs0 hs1) a
    change (s : ℝ) * Finset.univ.inf' hG_ne (fun l =>
      ∑ x : Fin table323.X, pT x * (l.1 x : ℝ)) ≤
      ∑ x : Fin 3, p3 x * (G.c (Fin.cast (guardPath323_X s hs0 hs1).symm x)
        ⟨2, by rw [guardPath323_Q]; decide⟩
        (Fin.cast (guardPath323_A s hs0 hs1).symm a6) : ℝ)
    rw [hval a6, ← gHat_eq_inf_guardCols table323 pT hpT]
    exact mul_le_mul_of_nonneg_left (table323_gHat_le_uv1 (v323Cols_uv a6) hpT)
      (Rat.cast_nonneg.mpr hs0)

private lemma guardPath323_g_eq (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (p : Fin (guardPath323 s hs0 hs1).X → ℝ) (hp : IsProbDist p) :
    g (guardPath323 s hs0 hs1) p = g (scaledGuardTable table323 s hs0 hs1) p := by
  let G := guardPath323 s hs0 hs1; let pT : Fin table323.X → ℝ := fun x => p ⟨x.1, x.2⟩
  rw [scaledGuard_g_formula table323 s hs0 hs1 p hp]
  change g G p = max (g table323 pT) ((s : ℝ) * gHat table323 pT)
  have hq_old := guardPath323_hq_old s hs0 hs1 p
  have hq2 := guardPath323_hq2 s hs0 hs1 p hp
  refine le_antisymm (Finset.sup'_le (fin_univ_nonempty G.hQ) _ fun q _ => ?_)
    (max_le (Finset.sup'_le (fin_univ_nonempty table323.hQ) _ fun q _ => by
      rw [show q = Fin.cast table323_Q.symm (Fin.cast table323_Q q) from Fin.ext rfl,
        ← hq_old (Fin.cast table323_Q q)]
      unfold g
      exact Finset.le_sup' (fun q' : Fin G.Q => h_q G p q') (Finset.mem_univ _))
    (by
      rw [← hq2]; unfold g
      exact Finset.le_sup' (fun q' : Fin G.Q => h_q G p q') (Finset.mem_univ _)))
  have hq_rew : q = Fin.cast (guardPath323_Q s hs0 hs1).symm
      (Fin.cast (guardPath323_Q s hs0 hs1) q) := Fin.ext rfl
  rw [hq_rew]; generalize Fin.cast (guardPath323_Q s hs0 hs1) q = q3
  fin_cases q3
  · dsimp only
    have hq0 : Fin.cast (guardPath323_Q s hs0 hs1).symm ⟨0, by decide⟩ =
        ⟨0, by rw [guardPath323_Q]; decide⟩ := Fin.ext rfl
    rw [hq0, hq_old ⟨0, by decide⟩]
    refine le_trans ?_ (le_max_left _ _)
    unfold g
    exact Finset.le_sup' (fun q' : Fin table323.Q => h_q table323 pT q')
      (Finset.mem_univ (Fin.cast table323_Q.symm 0))
  · dsimp only
    have hq1 : Fin.cast (guardPath323_Q s hs0 hs1).symm ⟨1, by decide⟩ =
        ⟨1, by rw [guardPath323_Q]; decide⟩ := Fin.ext rfl
    rw [hq1, hq_old ⟨1, by decide⟩]
    refine le_trans ?_ (le_max_left _ _)
    unfold g
    exact Finset.le_sup' (fun q' : Fin table323.Q => h_q table323 pT q')
      (Finset.mem_univ (Fin.cast table323_Q.symm 1))
  · dsimp only
    have hq2' : Fin.cast (guardPath323_Q s hs0 hs1).symm ⟨2, by decide⟩ =
        ⟨2, by rw [guardPath323_Q]; decide⟩ := Fin.ext rfl
    rw [hq2', hq2]; exact le_max_right _ _

private lemma lossTable_uv_le_of_g_le (T1 T2 : LossTable) (e12 : Fin T1.X ≃ Fin T2.X)
    (hg : ∀ p : Fin T1.X → ℝ, IsProbDist p → g T1 p ≤ g T2 (fun y => p (e12.symm y)))
    (b : ℕ+) (l : Word T2.X b.1 → ℝ) (hl : IsUpperVector T2 b l) :
    IsUpperVector T1 b (fun w => l (fun i => e12 (w i))) := by
  refine ⟨fun w => hl.1 _, fun w => hl.2.1 _, fun μ hμ_p => ?_⟩
  let eW : Word T1.X b.1 ≃ Word T2.X b.1 :=
    { toFun := fun w i => e12 (w i)
      invFun := fun w i => e12.symm (w i)
      left_inv := fun w => funext fun i => e12.left_inv (w i)
      right_inv := fun w => funext fun i => e12.right_inv (w i) }
  let μ2 : Word T2.X b.1 → ℝ := fun w => μ (eW.symm w)
  have hμ2_p : IsProbDist μ2 := ⟨fun w => hμ_p.1 _,
    (Fintype.sum_equiv eW.symm μ2 μ fun _ => rfl).trans hμ_p.2⟩
  have h1 := hl.2.2 μ2 hμ2_p
  have hsum_le : ∑ i : Fin b.1, g T1 (fun x => ∑ u, if u i = x then μ u else 0) ≤
      ∑ i : Fin b.1, g T2 (fun y => ∑ v, if v i = y then μ2 v else 0) :=
    Finset.sum_le_sum fun i _ => by
      have hg_i := hg (fun x => ∑ u, if u i = x then μ u else 0) (marginal_isProbDist hμ_p i)
      refine le_trans hg_i (le_of_eq (congrArg (g T2) (funext fun y => ?_)))
      exact (Fintype.sum_equiv eW.symm _ _ fun v => by
        dsimp [μ2, eW]
        by_cases h : v i = y
        · have h' : e12.symm (v i) = e12.symm y := congrArg e12.symm h
          simp only [h, h', ↓reduceIte]
        · have h' : e12.symm (v i) ≠ e12.symm y := fun hc => h (e12.symm.injective hc)
          simp only [h, h', ↓reduceIte]).symm
  have hrhs : ∑ u : Word T2.X b.1, μ2 u * l u =
      ∑ u : Word T1.X b.1, μ u * l (fun i => e12 (u i)) :=
    Fintype.sum_equiv eW.symm _ _ fun v =>
      congrArg (fun z => μ2 v * l z) (funext fun i => (e12.right_inv (v i)).symm)
  exact le_trans hsum_le (h1.trans_eq hrhs)

private lemma lossTable_eq_bridge (T1 T2 : LossTable) (e12 : Fin T1.X ≃ Fin T2.X)
    (hg : ∀ p : Fin T1.X → ℝ, IsProbDist p → g T1 p = g T2 (fun y => p (e12.symm y))) :
    (∀ b : ℕ+, V_b T1 b = V_b T2 b ∧ ∀ D : ℚ, R_b T1 b D = R_b T2 b D) ∧
    (∀ (D : ℚ) (hD0 : 0 ≤ D) (_ : D ≤ 1),
      R_J T1 D hD0 = R_J T2 D hD0 ∧ R_C T1 D hD0 = R_C T2 D hD0) := by
  have hg_rev : ∀ p : Fin T2.X → ℝ, IsProbDist p → g T2 p = g T1 (fun x => p (e12 x)) :=
    fun p hp => by
    let q : Fin T1.X → ℝ := fun x => p (e12 x)
    have hq : IsProbDist q := ⟨fun _ => hp.1 _, (Fintype.sum_equiv e12 _ p fun _ => rfl).trans hp.2⟩
    have h1 := hg q hq
    have hq_id : (fun y : Fin T2.X => q (e12.symm y)) = p :=
      funext fun y => congrArg p (e12.right_inv y)
    rw [hq_id] at h1; exact h1.symm
  have hRb : ∀ (D : ℚ) (b : ℕ+), V_b T1 b = V_b T2 b ∧ R_b T1 b D = R_b T2 b D := fun D b => by
    let eW : Word T1.X b.1 ≃ Word T2.X b.1 :=
      { toFun := fun w i => e12 (w i)
        invFun := fun w i => e12.symm (w i)
        left_inv := fun w => funext fun i => e12.left_inv (w i)
        right_inv := fun w => funext fun i => e12.right_inv (w i) }
    have hV : V_b T1 b = V_b T2 b := by
      funext r; unfold V_b
      refine congrArg sInf (Set.ext fun v => ?_)
      simp only [Set.mem_ofPred_eq]; constructor
      · rintro ⟨P1, hP1, rfl⟩
        let P2 : Word T2.X b.1 → ℝ := fun w => P1 (eW.symm w)
        refine ⟨P2, ⟨fun _ => hP1.1 _,
          (Fintype.sum_equiv eW.symm P2 P1 fun _ => rfl).trans hP1.2⟩, congrArg sSup ?_⟩
        refine Set.ext fun z => ?_; simp only [Set.mem_ofPred_eq]; constructor
        · rintro ⟨l1, hl1, rfl⟩
          refine ⟨fun w => l1 (eW.symm w), lossTable_uv_le_of_g_le T2 T1 e12.symm
            (fun p hp => (hg_rev p hp).le) b l1 hl1, ?_⟩
          exact Fintype.sum_equiv eW _ _ fun _ => by dsimp [P2]; simp
        · rintro ⟨l2, hl2, rfl⟩
          refine ⟨fun w => l2 (eW w), lossTable_uv_le_of_g_le T1 T2 e12
            (fun p hp => (hg p hp).le) b l2 hl2, ?_⟩
          exact (Fintype.sum_equiv eW _ _ fun _ => by dsimp [P2]; simp).symm
      · rintro ⟨P2, hP2, rfl⟩
        let P1 : Word T1.X b.1 → ℝ := fun w => P2 (eW w)
        refine ⟨P1, ⟨fun _ => hP2.1 _,
          (Fintype.sum_equiv eW P1 P2 fun _ => rfl).trans hP2.2⟩, congrArg sSup ?_⟩
        refine Set.ext fun z => ?_; simp only [Set.mem_ofPred_eq]; constructor
        · rintro ⟨l2, hl2, rfl⟩
          refine ⟨fun w => l2 (eW w), lossTable_uv_le_of_g_le T1 T2 e12
            (fun p hp => (hg p hp).le) b l2 hl2, ?_⟩
          exact Fintype.sum_equiv eW.symm _ _ fun _ => by dsimp [P1]; simp
        · rintro ⟨l1, hl1, rfl⟩
          refine ⟨fun w => l1 (eW.symm w), lossTable_uv_le_of_g_le T2 T1 e12.symm
            (fun p hp => (hg_rev p hp).le) b l1 hl1, ?_⟩
          exact (Fintype.sum_equiv eW.symm _ _ fun _ => by dsimp [P1]; simp).symm
    exact ⟨hV, by unfold R_b; simp_rw [show ∀ r, C_b T1 b r = C_b T2 b r from fun r => by
      unfold C_b; rw [hV]]⟩
  refine ⟨fun b => ⟨(hRb D323 b).1, fun D => (hRb D b).2⟩, fun D hD0 hD1 => ?_⟩
  have hb1 := operational_bridge_R_C_eq_R_L_eq_R_1 T1 D hD0 hD1
  have hb2 := operational_bridge_R_C_eq_R_L_eq_R_1 T2 D hD0 hD1
  exact ⟨by rw [hb1.2.2, hb2.2.2]; exact iInf_congr fun b => by rw [(hRb D b).2],
    by rw [hb1.1, hb1.2.1, hb2.1, hb2.2.1, (hRb D 1).2]⟩

private lemma guardPath323_eq_scaledGuard (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∀ p, IsProbDist p → g (guardPath323 s hs0 hs1) p = g (scaledGuardTable table323 s hs0 hs1) p) ∧
    (∀ b : ℕ+, V_b (guardPath323 s hs0 hs1) b = V_b (scaledGuardTable table323 s hs0 hs1) b ∧
      R_b (guardPath323 s hs0 hs1) b D323 = R_b (scaledGuardTable table323 s hs0 hs1) b D323) ∧
    (∀ (D : ℚ) (hD0 : 0 ≤ D) (_ : D ≤ 1),
      R_J (guardPath323 s hs0 hs1) D hD0 = R_J (scaledGuardTable table323 s hs0 hs1) D hD0 ∧
      R_C (guardPath323 s hs0 hs1) D hD0 = R_C (scaledGuardTable table323 s hs0 hs1) D hD0) := by
  have hg_eq := guardPath323_g_eq s hs0 hs1
  have hbr := lossTable_eq_bridge (guardPath323 s hs0 hs1) (scaledGuardTable table323 s hs0 hs1)
    (Fin.castOrderIso (guardPath323_X s hs0 hs1)).toEquiv fun p hp => by
      exact (hg_eq p hp).trans (congrArg (g (scaledGuardTable table323 s hs0 hs1))
        (funext fun y => congrArg p (Fin.ext rfl)))
  exact ⟨hg_eq, fun b => ⟨(hbr.1 b).1, (hbr.1 b).2 D323⟩, hbr.2⟩
private lemma table323_uv1_to_guard {s : ℚ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {l : Word 3 (1 : ℕ+).1 → ℝ} (hl : IsUpperVector table323 1 l) :
    IsUpperVector (guardPath323 s hs0 hs1) 1 l := by
  let lF : Fin table323.X → ℝ := fun x => l (fun _ => x)
  have heqF : (fun w : Word table323.X (1 : ℕ+).1 => lF (w 0)) = l :=
    funext fun w => congrArg l (funext fun i => (word_pnat1_eq0 w i).symm)
  have hlF : IsUpperVector table323 1 (fun w => lF (w 0)) := by rw [heqF]; exact hl
  have hmT := (isUpperVector_one_iff table323 lF).mp hlF
  let lG : Fin (guardPath323 s hs0 hs1).X → ℝ := lF
  have hlG : IsUpperVector (guardPath323 s hs0 hs1) 1 (fun w => lG (w 0)) :=
    (isUpperVector_one_iff (guardPath323 s hs0 hs1) lG).mpr ⟨hmT.1, fun p hp => by
      rw [(guardPath323_eq_scaledGuard s hs0 hs1).1 p hp,
        scaledGuard_g_formula table323 s hs0 hs1 p hp]
      exact max_le (hmT.2 p hp)
        (le_trans (mul_le_mul_of_nonneg_left (table323_gHat_le_uv1 hlF hp)
          (Rat.cast_nonneg.mpr hs0))
          (mul_le_of_le_one_left (Finset.sum_nonneg fun x _ =>
            mul_nonneg (hp.1 x) (hmT.1 x).1) (by exact_mod_cast hs1 : (s : ℝ) ≤ 1)))⟩
  have heqG : (fun w : Word (guardPath323 s hs0 hs1).X (1 : ℕ+).1 => lG (w 0)) = l :=
    funext fun w => congrArg l (funext fun i => (word_pnat1_eq0 w i).symm)
  rw [← heqG]; exact hlG
def L323Mat (i j : Fin 3) : ℕ :=
  match i.1, j.1 with
  | 0, 0 => 21 | 0, 1 => 13 | 0, 2 => 22
  | 1, 0 => 13 | 1, 1 => 24 | 1, 2 => 21
  | 2, 0 => 22 | 2, 1 => 21 | _, _ => 18
private lemma L323Mat_le_24 (a b : Fin 3) : L323Mat a b ≤ 24 := by
  fin_cases a <;> fin_cases b <;> decide
private lemma cap_pair_le_L323Mat (sL t : ℝ) (_hsL0 : 0 ≤ sL) (hsL1 : sL ≤ 13 / 20)
    (ht0 : 7 / 20 ≤ t) (ht1 : t ≤ 11 / 25) (q0 q1 u0 u1 : Fin 3) :
    let cap : Fin 3 → Fin 3 → Fin 3 → ℝ := fun qme qoth x =>
      if qme.1 = 0 then if x.1 = 0 then 9 else 0
      else if qme.1 = 1 then
        if qoth.1 = 0 then (![12, 4, 13] x) else if qoth.1 = 1 then (![0, 12, 9] x)
        else (![18 * t, 12 * (1 - t), 15 * t + 9 * (1 - t)] x)
      else if qoth.1 = 0 then sL * (![12, 4, 13] x)
      else if qoth.1 = 1 then (![1 + 12 * t, 13 - 18 * t, 9 - 6 * t] x)
      else sL * (![9, 6, 12] x)
    cap q0 q1 u0 + cap q1 q0 u1 ≤ (L323Mat u0 u1 : ℝ) := by
  dsimp only; fin_cases q0 <;> fin_cases q1 <;> fin_cases u0 <;> fin_cases u1 <;>
    simp [L323Mat] <;> linarith
private lemma guardPath323_L323_iff (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsUpperVector (guardPath323 s hs0 hs1) 2 (fun u => (L323Mat (u 0) (u 1) : ℝ) / H323) ↔
      s ≤ sL323 := by
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have hsL_bounds : 0 ≤ sL323 ∧ sL323 ≤ 1 := sL323_bounds
  constructor
  · rintro ⟨_, _, hμ⟩
    let den : ℝ := 11 * (H323 : ℝ) - 36; have hden_pos : 0 < den := by dsimp [den]; norm_num [H323]
    let fPair : Fin 3 × Fin 3 → ℝ := fun p =>
      if p.1.1 = 0 ∧ p.2.1 = 1 then 5 * (H323 : ℝ) / den
      else if p.1.1 = 1 ∧ p.2.1 = 0 then (2 * (H323 : ℝ) + 18) / den
      else if p.1.1 = 2 ∧ p.2.1 = 2 then (4 * (H323 : ℝ) - 54) / den else 0
    let μ : Word 3 2 → ℝ := fun u => fPair (word2Equiv 3 u)
    have hμ_prob : IsProbDist μ := ⟨fun u => by
      dsimp [μ, fPair, word2Equiv]; have h100 : (100 : ℝ) ≤ H323 := by norm_num [H323]
      split_ifs <;> [exact div_nonneg (by positivity) hden_pos.le;
        exact div_nonneg (by positivity) hden_pos.le;
        exact div_nonneg (by linarith) hden_pos.le; exact le_rfl], by
      change (∑ u : Word 3 2, fPair (word2Equiv 3 u)) = 1
      rw [Fintype.sum_equiv (word2Equiv 3) _ fPair (fun _ => rfl), Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, fPair]; field_simp [hden_pos.ne']; dsimp [den]; ring⟩
    have hL_ineq := hμ μ hμ_prob; rw [ch05_fin_sum_pnat_two] at hL_ineq
    let m0 := fun x => ∑ u : Word 3 2, if u 0 = x then μ u else 0
    let m1 := fun x => ∑ u : Word 3 2, if u 1 = x then μ u else 0
    have hL_ineq' : g (guardPath323 s hs0 hs1) m0 + g (guardPath323 s hs0 hs1) m1 ≤
        ∑ u : Word 3 2, μ u * ((L323Mat (u 0) (u 1) : ℝ) / H323) := hL_ineq
    have hm0_val : m0 = ![5 * (H323 : ℝ) / den, (2 * (H323 : ℝ) + 18) / den,
        (4 * (H323 : ℝ) - 54) / den] := by
      ext x; dsimp [m0, μ]
      change (∑ u : Word 3 2, if (word2Equiv 3 u).1 = x then fPair (word2Equiv 3 u) else 0) = _
      rw [Fintype.sum_equiv (word2Equiv 3) _ (fun p => if p.1 = x then fPair p else 0)
        (fun _ => rfl), Fintype.sum_prod_type]
      fin_cases x <;> simp [Fin.sum_univ_three, fPair]
    have hm1_val : m1 = ![(2 * (H323 : ℝ) + 18) / den, 5 * (H323 : ℝ) / den,
        (4 * (H323 : ℝ) - 54) / den] := by
      ext x; dsimp [m1, μ]
      change (∑ u : Word 3 2, if (word2Equiv 3 u).2 = x then fPair (word2Equiv 3 u) else 0) = _
      rw [Fintype.sum_equiv (word2Equiv 3) _ (fun p => if p.2 = x then fPair p else 0)
        (fun _ => rfl), Fintype.sum_prod_type]
      fin_cases x <;> simp [Fin.sum_univ_three, fPair]
    have hq2_lb : (s : ℝ) * (105 * (H323 : ℝ) - 810) / ((H323 : ℝ) * den) ≤
        g (guardPath323 s hs0 hs1) m0 := by
      unfold g
      refine le_trans (Finset.le_inf' (fin_univ_nonempty (guardPath323 s hs0 hs1).hA) _
          fun a _ => by
        have hsum_cast : (∑ x : Fin (guardPath323 s hs0 hs1).X,
            m0 x * ((guardPath323 s hs0 hs1).c x
              ⟨2, by rw [guardPath323_Q]; decide⟩ a : ℝ)) =
            ∑ x : Fin 3, m0 x *
              (((s * (v323Cols (Fin.cast (guardPath323_A s hs0 hs1) a) x / H323) : ℚ) : ℝ)) := by
          refine Fintype.sum_equiv (Fin.castOrderIso (guardPath323_X s hs0 hs1)).toEquiv
            _ _ (fun x => ?_)
          refine congrArg₂ (· * ·) (congrArg m0 (Fin.ext rfl)) ?_
          rw [guardPath323_c_apply]; dsimp only
          simp only [show ¬ (2 : ℕ) < 2 by decide, ↓reduceDIte]
          rw [show Fin.cast (guardPath323_X s hs0 hs1) x =
            (Fin.castOrderIso (guardPath323_X s hs0 hs1)).toEquiv x from Fin.ext rfl]
        rw [hsum_cast, Fin.sum_univ_three, hm0_val]
        generalize Fin.cast (guardPath323_A s hs0 hs1) a = a6
        have hH_val : (H323 : ℝ) = 10 ^ 16 := by norm_num [H323]
        fin_cases a6 <;> simp [v323Cols] <;>
          field_simp [hH_pos.ne', hden_pos.ne', show (H323 : ℝ) - 6 ≠ 0 by norm_num [H323]] <;>
          (have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Rat.cast_nonneg.mpr hs0
           simp only [hH_val]; linarith))
        (Finset.le_sup' (fun q' => h_q (guardPath323 s hs0 hs1) m0 q')
          (Finset.mem_univ ⟨2, by rw [guardPath323_Q]; decide⟩))
    have hq1_lb : (96 * (H323 : ℝ) - 486) / ((H323 : ℝ) * den) ≤
        g (guardPath323 s hs0 hs1) m1 := by
      unfold g
      refine le_trans (Finset.le_inf' (fin_univ_nonempty (guardPath323 s hs0 hs1).hA) _
          fun a _ => by
        have hsum_cast : (∑ x : Fin (guardPath323 s hs0 hs1).X,
            m1 x * ((guardPath323 s hs0 hs1).c x
              ⟨1, by rw [guardPath323_Q]; decide⟩ a : ℝ)) =
            ∑ x : Fin 3, m1 x *
              (((rawLoss323 x.1 1 ((Fin.cast (guardPath323_A s hs0 hs1) a).1 % 3) : ℚ) /
                H323 : ℚ) : ℝ) := by
          refine Fintype.sum_equiv (Fin.castOrderIso (guardPath323_X s hs0 hs1)).toEquiv
            _ _ (fun x => ?_)
          refine congrArg₂ (· * ·) (congrArg m1 (Fin.ext rfl)) ?_
          rw [guardPath323_c_apply]; dsimp only
          simp only [show (1 : ℕ) < 2 by decide, ↓reduceDIte]
          rw [show x.1 = ((Fin.castOrderIso (guardPath323_X s hs0 hs1)).toEquiv x).1 from rfl,
            show (Fin.cast (guardPath323_A s hs0 hs1) a).1 = a.1 from rfl]
        rw [hsum_cast, Fin.sum_univ_three, hm1_val]
        generalize Fin.cast (guardPath323_A s hs0 hs1) a = a6
        fin_cases a6 <;> simp [rawLoss323] <;>
          field_simp [hH_pos.ne', hden_pos.ne'] <;>
          nlinarith [show (10 : ℝ) ^ 15 ≤ (H323 : ℝ) by norm_num [H323]])
        (Finset.le_sup' (fun q' => h_q (guardPath323 s hs0 hs1) m1 q')
          (Finset.mem_univ ⟨1, by rw [guardPath323_Q]; decide⟩))
    have hrhs_eq : ∑ u : Word 3 2, μ u * ((L323Mat (u 0) (u 1) : ℝ) / H323) =
        (163 * (H323 : ℝ) - 738) / ((H323 : ℝ) * den) := by
      change (∑ u : Word 3 2, fPair (word2Equiv 3 u) *
        ((L323Mat (word2Equiv 3 u).1 (word2Equiv 3 u).2 : ℝ) / H323)) = _
      rw [Fintype.sum_equiv (word2Equiv 3) _ (fun p => fPair p * ((L323Mat p.1 p.2 : ℝ) / H323))
        (fun _ => rfl), Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, fPair, L323Mat]
      field_simp [hH_pos.ne', show (11 * (H323 : ℝ) - 36) ≠ 0 by
        dsimp [den] at hden_pos; exact hden_pos.ne']; ring
    have hsum_ineq : (s : ℝ) * (105 * (H323 : ℝ) - 810) / ((H323 : ℝ) * den) +
        (96 * (H323 : ℝ) - 486) / ((H323 : ℝ) * den) ≤
        (163 * (H323 : ℝ) - 738) / ((H323 : ℝ) * den) := by
      linarith [hq2_lb, hq1_lb, hL_ineq', hrhs_eq]
    have hmul := mul_le_mul_of_nonneg_left hsum_ineq (by positivity : 0 ≤ (H323 : ℝ) * den)
    field_simp [hH_pos.ne', hden_pos.ne'] at hmul
    have hsL_eq : (sL323 : ℝ) = (67 * (H323 : ℝ) - 252) / (105 * (H323 : ℝ) - 810) := by
      dsimp [sL323]; rw [Rat.cast_div]; push_cast; rfl
    exact Rat.cast_le.mp (by rw [hsL_eq, le_div_iff₀ (by norm_num [H323])]; linarith)
  · intro hs_le
    have hG_sL : IsUpperVector (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2) 2
        (fun u => (L323Mat (u 0) (u 1) : ℝ) / H323) := by
      let t : ℝ := 31 / 30 - (sL323 : ℝ)
      have ht_bounds : 0 ≤ t ∧ t ≤ 1 := by dsimp [t, sL323]; norm_num [H323]
      have hsL_posR : (0 : ℝ) < (sL323 : ℝ) := by dsimp [sL323]; norm_num [H323]
      let tgt : Fin 3 → Fin 3 → ℝ := ![ ![12, 4, 13],
        ![(1 + 12 * t) / (sL323 : ℝ), (13 - 18 * t) / (sL323 : ℝ), (9 - 6 * t) / (sL323 : ℝ)],
        ![9, 6, 12]]
      have hP_tgt : ∀ j : Fin 3, P323 (tgt j) := fun j => by
        fin_cases j <;> refine ⟨fun x => by
          fin_cases x <;> simp [tgt, t, sL323] <;> norm_num [H323],
          ?_, ?_, ?_, ?_, ?_⟩ <;> simp [tgt, t, sL323] <;> norm_num [H323]
      let μG : Fin 3 → Simplex 6 (by decide) := fun j =>
        let h := P323_dominates (tgt j) (hP_tgt j); ⟨h.choose, h.choose_spec.1.1, h.choose_spec.1.2⟩
      have hdomG : ∀ (j x : Fin 3), ∑ a : Fin 6, (μG j).probs a * (v323Cols a x : ℝ) ≤
          tgt j x := fun j x => (P323_dominates (tgt j) (hP_tgt j)).choose_spec.2 x
      let s_q0 : Simplex 6 (by decide) := ⟨fun a => if a.1 = 0 then 1 else 0,
        fun a => by split_ifs <;> norm_num, by simp⟩
      let s_q1_0 : Simplex 6 (by decide) :=
        ⟨fun a => if a.1 = 0 then 2 / 3 else if a.1 = 1 then 1 / 3 else 0,
          fun a => by fin_cases a <;> norm_num, by rw [ch05_fin_sum_univ_six]; norm_num⟩
      let s_q1_1 : Simplex 6 (by decide) := ⟨fun a => if a.1 = 1 then 1 else 0,
        fun a => by split_ifs <;> norm_num, by rw [ch05_fin_sum_univ_six]; norm_num⟩
      let s_q1_2 : Simplex 6 (by decide) :=
        ⟨fun a => if a.1 = 0 then t else if a.1 = 1 then 1 - t else 0,
          fun a => by fin_cases a <;> simp [ht_bounds.1, ht_bounds.2],
          by rw [ch05_fin_sum_univ_six]; simp⟩
      let strat : Fin 3 → Fin 3 → Simplex 6 (by decide) := fun qme qoth =>
        if qme.1 = 0 then s_q0
        else if qme.1 = 1 then if qoth.1 = 0 then s_q1_0 else if qoth.1 = 1 then s_q1_1 else s_q1_2
        else μG qoth
      let cap : Fin 3 → Fin 3 → Fin 3 → ℝ := fun qme qoth x =>
        if qme.1 = 0 then if x.1 = 0 then 9 else 0
        else if qme.1 = 1 then
          if qoth.1 = 0 then (![12, 4, 13] x) else if qoth.1 = 1 then (![0, 12, 9] x)
          else (![18 * t, 12 * (1 - t), 15 * t + 9 * (1 - t)] x)
        else (sL323 : ℝ) * tgt qoth x
      have hpos_cap : ∀ qme qoth x : Fin 3,
          ∑ a : Fin 6, (strat qme qoth).probs a *
            ((guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).c x qme a : ℝ) ≤
          cap qme qoth x / H323 := fun qme qoth x => by
        fin_cases qme
        · fin_cases x <;>
            simp [strat, s_q0, cap, guardPath323_c_raw, rawLoss323]
        · refine le_of_eq ?_
          fin_cases qoth <;> fin_cases x <;>
            simp [strat, s_q1_0, s_q1_1, s_q1_2, cap, guardPath323_c_raw, rawLoss323,
              ch05_fin_sum_univ_six] <;> field_simp [hH_pos.ne'] <;> ring
        · let q2 : Fin 3 := 2
          change ∑ a : Fin 6, (strat q2 qoth).probs a *
              ((guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).c x q2 a : ℝ) ≤ cap q2 qoth x / H323
          have hrow : ∀ a : Fin 6,
              ((guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).c x q2 a : ℝ) =
              (sL323 : ℝ) * (v323Cols a x : ℝ) / H323 := fun a => by
            rw [guardPath323_c_raw]; dsimp only [q2]
            rw [dite_eq_right_of_eq_false (eq_false (by decide))]; push_cast; ring
          simp_rw [hrow, ← mul_div_assoc, ← umt2_sum_div]
          refine div_le_div_of_nonneg_right ?_ hH_pos.le
          calc ∑ a : Fin 6, (strat 2 qoth).probs a * ((sL323 : ℝ) * (v323Cols a x : ℝ))
              = (sL323 : ℝ) * ∑ a : Fin 6, (μG qoth).probs a * (v323Cols a x : ℝ) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by dsimp [strat]; ring
            _ ≤ (sL323 : ℝ) * tgt qoth x := mul_le_mul_of_nonneg_left (hdomG qoth x) hsL_posR.le
            _ = cap 2 qoth x := by simp [cap]
      let liftS6 : Simplex 6 (by decide) →
          Simplex (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).A
            (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).hA := fun σ =>
        ⟨fun a => σ.probs (Fin.cast (guardPath323_A sL323 hsL_bounds.1 hsL_bounds.2) a),
          fun a => σ.nonneg _,
          (Fintype.sum_equiv
            (Fin.castOrderIso (guardPath323_A sL323 hsL_bounds.1 hsL_bounds.2)).toEquiv
            _ σ.probs (fun _ => rfl)).trans σ.sum_one⟩
      refine (upperVector_duality (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2) 2
        (fun u => (L323Mat (u 0) (u 1) : ℝ) / H323)).mpr
        ⟨fun _ => by positivity, fun u => by
          have h24 : L323Mat (u 0) (u 1) ≤ 24 := L323Mat_le_24 (u 0) (u 1)
          have h2_ge : (24 : ℝ) / H323 ≤ 2 := by rw [div_le_iff₀ hH_pos]; norm_num [H323]
          simpa [ch05_pnat_two_val] using le_trans (div_le_div_of_nonneg_right
            (show (L323Mat (u 0) (u 1) : ℝ) ≤ 24 by exact_mod_cast h24) hH_pos.le) h2_ge,
          fun q pos => liftS6 (strat
            (Fin.cast (guardPath323_Q sL323 hsL_bounds.1 hsL_bounds.2) (q pos))
            (Fin.cast (guardPath323_Q sL323 hsL_bounds.1 hsL_bounds.2) (q (1 - pos)))),
          fun u q => ?_⟩
      have hcap_sum : cap (q 0) (q 1) (u 0) + cap (q 1) (q 0) (u 1) ≤
          (L323Mat (u 0) (u 1) : ℝ) := by
        have hsL_lo : (3 / 5 : ℝ) ≤ (sL323 : ℝ) := by dsimp [sL323]; norm_num [H323]
        have hsL_hi : (sL323 : ℝ) ≤ 13 / 20 := by dsimp [sL323]; norm_num [H323]
        have ht_lo : 7 / 20 ≤ t := by dsimp [t]; linarith
        have ht_hi : t ≤ 11 / 25 := by dsimp [t]; linarith
        have hcap_eq : ∀ qme qoth x : Fin 3, cap qme qoth x =
            (if qme.1 = 0 then if x.1 = 0 then 9 else 0
             else if qme.1 = 1 then
               if qoth.1 = 0 then (![12, 4, 13] x) else if qoth.1 = 1 then (![0, 12, 9] x)
               else (![18 * t, 12 * (1 - t), 15 * t + 9 * (1 - t)] x)
             else if qoth.1 = 0 then (sL323 : ℝ) * (![12, 4, 13] x)
             else if qoth.1 = 1 then (![1 + 12 * t, 13 - 18 * t, 9 - 6 * t] x)
             else (sL323 : ℝ) * (![9, 6, 12] x)) := fun qme qoth x => by
          fin_cases qme <;> fin_cases qoth <;> fin_cases x <;> simp [cap, tgt] <;>
            field_simp [hsL_posR.ne']
        rw [hcap_eq (q 0) (q 1) (u 0), hcap_eq (q 1) (q 0) (u 1)]
        exact cap_pair_le_L323Mat (sL323 : ℝ) t hsL_posR.le hsL_hi ht_lo ht_hi
          (q 0) (q 1) (u 0) (u 1)
      rw [ch05_fin_sum_pnat_two]; dsimp only
      rw [show (1 - (0 : Fin (2 : ℕ+).1)) = 1 from Fin.ext (by simp [ch05_pnat_two_val]),
        show (1 - (1 : Fin (2 : ℕ+).1)) = 0 from Fin.ext (by simp [ch05_pnat_two_val])]
      have hsum_eq := add_le_add
        (hpos_cap (Fin.cast (guardPath323_Q sL323 hsL_bounds.1 hsL_bounds.2) (q 0))
          (Fin.cast (guardPath323_Q sL323 hsL_bounds.1 hsL_bounds.2) (q 1))
          (Fin.cast (guardPath323_X sL323 hsL_bounds.1 hsL_bounds.2) (u 0)))
        (hpos_cap (Fin.cast (guardPath323_Q sL323 hsL_bounds.1 hsL_bounds.2) (q 1))
          (Fin.cast (guardPath323_Q sL323 hsL_bounds.1 hsL_bounds.2) (q 0))
          (Fin.cast (guardPath323_X sL323 hsL_bounds.1 hsL_bounds.2) (u 1)))
      rw [← add_div] at hsum_eq
      exact le_trans hsum_eq (div_le_div_of_nonneg_right hcap_sum hH_pos.le)
    rcases hG_sL with ⟨h0, h1, hμ⟩
    have hc_le : ∀ (q : Fin 3) (a : Fin 6) (x : Fin 3),
        ((guardPath323 s hs0 hs1).c x q a : ℝ) ≤
        ((guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).c x q a : ℝ) := fun q a x => by
      rw [guardPath323_c_raw, guardPath323_c_raw]; split_ifs with hq
      · exact le_rfl
      · exact Rat.cast_le.mpr (mul_le_mul_of_nonneg_right hs_le
          (div_nonneg (v323Cols_bounds a x).1 (by norm_num [H323])))
    refine ⟨h0, h1, fun μ hμ_p => le_trans (Finset.sum_le_sum fun i _ => ?_) (hμ μ hμ_p)⟩
    refine Finset.sup'_le (fin_univ_nonempty (guardPath323 s hs0 hs1).hQ) _ fun q _ => ?_
    have hq_sL : q.1 < (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).Q := by
      rw [guardPath323_Q sL323 hsL_bounds.1 hsL_bounds.2]
      exact Nat.lt_of_lt_of_eq q.2 (guardPath323_Q s hs0 hs1)
    have hq_le : h_q (guardPath323 s hs0 hs1) (fun x => ∑ u, if u i = x then μ u else 0) q ≤
        h_q (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2)
          (fun x => ∑ u, if u i = x then μ u else 0) ⟨q.1, hq_sL⟩ :=
      Finset.le_inf' (fin_univ_nonempty (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).hA) _
        fun a _ => le_trans (Finset.inf'_le _ (Finset.mem_univ (⟨a.1, a.2⟩ :
          Fin (guardPath323 s hs0 hs1).A))) (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hc_le ⟨q.1, q.2⟩ ⟨a.1, a.2⟩ ⟨x.1, x.2⟩)
            (Finset.sum_nonneg fun u _ => by split_ifs <;> simp [hμ_p.1]))
    refine le_trans hq_le ?_; unfold g; exact Finset.le_sup' _ (Finset.mem_univ _)
private noncomputable def v323Fn (t : ℝ) : ℝ :=
  let z := t⁻¹; let p := z ^ 3; p ^ 3 - p ^ 6 * (1 - p) / (1 + 2 * p ^ 3)
private noncomputable def w323P (t : ℝ) : Fin 3 → ℝ :=
  let z := t⁻¹
  ![(1 - z ^ 6) / (2 * z ^ 9 + 1), z ^ 9 / (2 * z ^ 9 + 1), z ^ 6 * (1 + z ^ 3) / (2 * z ^ 9 + 1)]
private noncomputable def M323G (z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![z ^ 18, z ^ 9, z ^ 9], ![1, z ^ 6, z ^ 12], ![z ^ 15, z ^ 12, z ^ 9]]
private noncomputable def adjM323G (z : ℝ) (k i : Fin 3) : ℝ :=
  let a : Fin 3 := ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let b : Fin 3 := ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
  let r : Fin 3 := ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let s : Fin 3 := ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
  M323G z a r * M323G z b s - M323G z a s * M323G z b r
private noncomputable def detM323G (z : ℝ) : ℝ :=
  -z ^ 18 * (z - 1) ^ 2 * (z ^ 2 + z + 1) ^ 2 * (z ^ 6 + z ^ 3 + 1) * (z ^ 12 + z ^ 9 + 1)
private noncomputable def theta323P (t : ℝ) : Fin 3 → ℝ :=
  let z := t⁻¹; let d := (2 * z ^ 9 + 1) * (z ^ 6 + z ^ 3 + 1)
  ![z ^ 9 / d, z ^ 15 / d, (z ^ 15 + 2 * z ^ 12 + z ^ 9 + z ^ 6 + z ^ 3 + 1) / d]
private lemma v323Fn_ge_quarter {t : ℝ} (ht1 : 1 ≤ t) (ht_hi : t ≤ 41 / 40) :
    (1 / 4 : ℝ) ≤ v323Fn t := by
  have ht_pos : 0 < t := by { linarith }; let z := t⁻¹
  have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [le_inv_comm₀ (by norm_num) ht_pos, show ((40 / 41 : ℝ)⁻¹) = 41 / 40 by norm_num]
    exact ht_hi
  have hz_le1 : z ≤ 1 := by dsimp [z]; exact inv_le_one_of_one_le₀ ht1
  have h2z9 : 0 < 2 * z ^ 9 + 1 := by positivity
  have hv_rew : v323Fn t = z ^ 9 * (z ^ 12 + z ^ 9 + 1) / (2 * z ^ 9 + 1) := by
    dsimp [v323Fn, z]; field_simp [h2z9.ne']; ring
  rw [hv_rew, le_div_iff₀ h2z9]
  have hz9 : (3 / 4 : ℝ) ≤ z ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hz_lo 9)
  have hz9_1 : z ^ 9 ≤ 1 := pow_le_one₀ (by positivity) hz_le1
  nlinarith [show (0 : ℝ) ≤ z ^ 12 by positivity]
private lemma table323_V1_ub_via_P323 {t : ℝ} (ht_lo : 251 / 250 ≤ t) (ht_hi : t ≤ 41 / 40) :
    V_b table323 1 ((H323 : ℝ) * log2 t) ≤ v323Fn t + 90 / (H323 : ℝ) := by
  have ht_pos : 0 < t := by { linarith }; have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  let z := t⁻¹; have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [le_inv_comm₀ (by norm_num) ht_pos, show ((40 / 41 : ℝ)⁻¹) = 41 / 40 by norm_num]
    exact ht_hi
  have hz_hi : z ≤ 250 / 251 := by
    dsimp [z]; rw [inv_le_comm₀ ht_pos (by norm_num)]
    rw [show ((250 / 251 : ℝ)⁻¹) = 251 / 250 by norm_num]; exact ht_lo
  have hz_lt1 : z < 1 := lt_of_le_of_lt hz_hi (by norm_num)
  have h2z9 : 0 < 2 * z ^ 9 + 1 := by positivity
  have hw_prob : IsProbDist (w323P t) := ⟨fun x => by
    fin_cases x
    · change 0 ≤ (1 - z ^ 6) / (2 * z ^ 9 + 1)
      exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)) h2z9.le
    · change 0 ≤ z ^ 9 / (2 * z ^ 9 + 1); positivity
    · change 0 ≤ z ^ 6 * (1 + z ^ 3) / (2 * z ^ 9 + 1); positivity,
    by
      rw [Fin.sum_univ_three]
      change (1 - z ^ 6) / (2 * z ^ 9 + 1) + z ^ 9 / (2 * z ^ 9 + 1) +
        z ^ 6 * (1 + z ^ 3) / (2 * z ^ 9 + 1) = 1
      field_simp [h2z9.ne']; ring⟩
  let P : Word table323.X (1 : ℕ+).1 → ℝ := fun w0 => w323P t (Fin.cast table323_X (w0 0))
  let e1 : Word table323.X (1 : ℕ+).1 ≃ Fin 3 :=
    ⟨fun w => Fin.cast table323_X (w 0), fun x _ => Fin.cast table323_X.symm x,
      fun w => funext fun i => by rw [word_pnat1_eq0 w i]; exact Fin.ext rfl,
      fun _ => Fin.ext rfl⟩
  have hP_prob : IsProbDist P := ⟨fun w0 => hw_prob.1 (Fin.cast table323_X (w0 0)),
    (Fintype.sum_equiv e1 _ (w323P t) (fun _ => rfl)).trans hw_prob.2⟩
  let u := (H323 : ℝ) * log2 t
  have hu_nn : 0 ≤ u := mul_nonneg hH_pos.le (log2_nonneg (by linarith))
  refine le_trans (csInf_le (outer_Vb_bddBelow' table323 1 hu_nn) ⟨P, hP_prob, rfl⟩)
    (csSup_le ⟨_, fun _ => 1, by
      rw [show (1 : ℝ) = ((1 : ℕ+).1 : ℝ) by simp [ch05_pnat_one_val]]
      exact const_upperVector table323 1, rfl⟩ ?_)
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨μ, hμ, hdom⟩ := P323_dominates
    (fun x => (H323 : ℝ) * l (fun _ => Fin.cast table323_X.symm x)) (table323_uv_in_P323 l hl)
  have hrpow_t : ∀ r : ℝ, (2 : ℝ) ^ (-u * r) = t ^ (-(H323 : ℝ) * r) := fun r => by
    dsimp [u]; rw [show -((H323 : ℝ) * log2 t) * r = log2 t * (-(H323 : ℝ) * r) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), two_rpow_log2 ht_pos]
  have hconv : ∀ x : Fin 3, t ^ (-(H323 : ℝ) * l (fun _ => Fin.cast table323_X.symm x)) ≤
      ∑ k : Fin 6, μ k * t ^ (-(v323Cols k x : ℝ)) := fun x => by
    have hmono := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ t)
      (by linarith [hdom x] :
        -(H323 : ℝ) * l (fun _ => Fin.cast table323_X.symm x) ≤
          -∑ k : Fin 6, μ k * (v323Cols k x : ℝ))
    have hj := (convexOn_rpow_left ht_pos).map_sum_le (fun k _ => hμ.1 k) hμ.2
      (f := fun y : ℝ => t ^ y) (fun k _ => Set.mem_univ (-(v323Cols k x : ℝ)))
    simp only [smul_eq_mul] at hj
    rw [show ∑ k : Fin 6, μ k * (-(v323Cols k x : ℝ)) = -∑ k : Fin 6, μ k * (v323Cols k x : ℝ)
      by rw [← Finset.sum_neg_distrib]; congr; ext k; ring] at hj
    exact le_trans hmono hj
  have ht90 : t ^ (90 / (H323 : ℝ)) ≤ 1 + 10 / (H323 : ℝ) := by
    let r : ℝ := t ^ (90 / (H323 : ℝ)); have hrH : r ^ H323 = t ^ 90 := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
        show 90 / (H323 : ℝ) * (H323 : ℝ) = ((90 : ℕ) : ℝ) by
          field_simp [hH_pos.ne']; norm_num,
        Real.rpow_natCast]
    have hr1 : (1 : ℝ) ≤ r := Real.one_le_rpow (by linarith) (by positivity)
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) H323
    rw [show (1 : ℝ) + (r - 1) = r by ring, hrH] at hbern
    have ht90_ub : t ^ 90 ≤ 10 := by
      have sq_u : ∀ {n : ℕ} {a b : ℝ}, 0 ≤ a → (41 / 40 : ℝ) ^ n ≤ a → a ^ 2 ≤ b →
          (41 / 40 : ℝ) ^ (2 * n) ≤ b := fun {n a b} ha h1 h2 => by
        rw [mul_comm, pow_mul]; exact le_trans (pow_le_pow_left₀ (by positivity) h1 2) h2
      have hp2 : (41 / 40 : ℝ) ^ 2 ≤ 1051 / 1000 := by norm_num
      have hp4 := sq_u (by norm_num) hp2 (by norm_num : (1051 / 1000 : ℝ) ^ 2 ≤ 1105 / 1000)
      have hp8 := sq_u (by norm_num) hp4 (by norm_num : (1105 / 1000 : ℝ) ^ 2 ≤ 1222 / 1000)
      have hp16 := sq_u (by norm_num) hp8 (by norm_num : (1222 / 1000 : ℝ) ^ 2 ≤ 1494 / 1000)
      have hp32 := sq_u (by norm_num) hp16 (by norm_num : (1494 / 1000 : ℝ) ^ 2 ≤ 2233 / 1000)
      have hp64 := sq_u (by norm_num) hp32 (by norm_num : (2233 / 1000 : ℝ) ^ 2 ≤ 4987 / 1000)
      have h90 : (41 / 40 : ℝ) ^ 90 ≤ 10 := by
        rw [show (41 / 40 : ℝ) ^ 90 = (41 / 40 : ℝ) ^ 64 * (41 / 40 : ℝ) ^ 16 *
          (41 / 40 : ℝ) ^ 8 * (41 / 40 : ℝ) ^ 2 by ring]
        nlinarith [(by positivity : (0 : ℝ) ≤ (41 / 40 : ℝ) ^ 64)]
      exact le_trans (pow_le_pow_left₀ ht_pos.le ht_hi 90) h90
    have hmul : (H323 : ℝ) * (r - 1) ≤ 10 := by linarith
    rw [mul_comm, ← le_div_iff₀ hH_pos] at hmul; dsimp [r] at hmul; linarith
  have ht_nat : ∀ n : ℕ, t ^ (-(n : ℝ)) = z ^ n := fun n => by
    dsimp [z]; rw [Real.rpow_neg ht_pos.le, Real.rpow_natCast, inv_pow]
  have hz_inv : ∀ n : ℕ, (t ^ n)⁻¹ = z ^ n := fun n => by dsimp [z]; rw [inv_pow]
  have ht_shift : ∀ (n : ℕ) {a : ℝ}, (n : ℝ) - 90 / (H323 : ℝ) ≤ a →
      t ^ (-a) ≤ z ^ n + 10 / (H323 : ℝ) := fun n {a} ha => by
    have hm := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ t)
      (by linarith : -a ≤ -(n : ℝ) + 90 / (H323 : ℝ))
    rw [Real.rpow_add ht_pos, ht_nat n] at hm; have hz1 := pow_le_one₀ hz_pos.le hz_lt1.le (n := n)
    have hmul_le : z ^ n * t ^ (90 / (H323 : ℝ)) ≤ z ^ n * (1 + 10 / (H323 : ℝ)) :=
      mul_le_mul_of_nonneg_left ht90 (by positivity)
    have h10 : (0 : ℝ) ≤ 10 / (H323 : ℝ) := by positivity
    have hle : z ^ n * (1 + 10 / (H323 : ℝ)) ≤ z ^ n + 10 / (H323 : ℝ) := by
      rw [mul_add, mul_one]; linarith [mul_le_of_le_one_left h10 hz1]
    linarith [hm, hmul_le, hle]
  have hzH : z ^ H323 ≤ 250 / (H323 : ℝ) := by
    have ht_bern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 250) H323
    have hpow := pow_le_pow_left₀ (by norm_num) ht_lo H323
    rw [show (1 + 1 / 250 : ℝ) = 251 / 250 by norm_num] at ht_bern
    rw [show z ^ H323 = 1 / t ^ H323 from by dsimp [z]; rw [inv_pow, inv_eq_one_div],
      div_le_iff₀ (pow_pos ht_pos _)]
    have hpos : (H323 : ℝ) / 250 ≤ t ^ H323 := by linarith
    calc 1 = (250 / (H323 : ℝ)) * ((H323 : ℝ) / 250) := by field_simp [hH_pos.ne']
      _ ≤ (250 / (H323 : ℝ)) * t ^ H323 := mul_le_mul_of_nonneg_left hpos (by positivity)
  have hv_exact : w323P t 0 * z ^ 9 + w323P t 1 * z ^ 12 + w323P t 2 * z ^ 9 = v323Fn t ∧
      w323P t 0 * z ^ 9 + w323P t 1 * z ^ 6 + w323P t 2 * z ^ 12 = v323Fn t ∧
      w323P t 0 * z ^ 18 + w323P t 1 * 1 + w323P t 2 * z ^ 15 = v323Fn t := by
    have hw0 : w323P t 0 = (1 - t⁻¹ ^ 6) / (2 * t⁻¹ ^ 9 + 1) := rfl
    have hw1 : w323P t 1 = t⁻¹ ^ 9 / (2 * t⁻¹ ^ 9 + 1) := rfl
    have hw2 : w323P t 2 = t⁻¹ ^ 6 * (1 + t⁻¹ ^ 3) / (2 * t⁻¹ ^ 9 + 1) := rfl
    refine ⟨?_, ?_, ?_⟩ <;>
      [rw [hw0, hw1, hw2]; rw [hw0, hw1, hw2]; rw [hw0, hw1, hw2]] <;>
      dsimp [v323Fn, z] <;> field_simp [ht_pos.ne', h2z9.ne'] <;> ring
  have hw_sum : w323P t 0 + w323P t 1 + w323P t 2 = 1 := by
    simpa [Fin.sum_univ_three] using hw_prob.2
  have hcol_le : ∀ k : Fin 6, ∑ x : Fin 3, w323P t x * t ^ (-(v323Cols k x : ℝ)) ≤
      v323Fn t + 90 / (H323 : ℝ) := fun k => by
    have hH6 : (0 : ℝ) < (H323 : ℝ) - 6 := by { norm_num [H323] }; rw [Fin.sum_univ_three]
    have hw0 : w323P t 0 = (1 - t⁻¹ ^ 6) / (2 * t⁻¹ ^ 9 + 1) := rfl
    have hw1 : w323P t 1 = t⁻¹ ^ 9 / (2 * t⁻¹ ^ 9 + 1) := rfl
    have hw2 : w323P t 2 = t⁻¹ ^ 6 * (1 + t⁻¹ ^ 3) / (2 * t⁻¹ ^ 9 + 1) := rfl
    fin_cases k
    · change w323P t 0 * t ^ (-(v323Cols 0 0 : ℝ)) + w323P t 1 * t ^ (-(v323Cols 0 1 : ℝ)) +
          w323P t 2 * t ^ (-(v323Cols 0 2 : ℝ)) ≤ v323Fn t + 90 / (H323 : ℝ)
      have hc0 : (v323Cols 0 0 : ℝ) = 0 := by dsimp [v323Cols]; norm_num
      have hc1 : (v323Cols 0 1 : ℝ) = (H323 : ℕ) := by
        dsimp [v323Cols]; exact Rat.cast_natCast H323
      have hc2 : (v323Cols 0 2 : ℝ) = (H323 : ℕ) := by
        dsimp [v323Cols]; exact Rat.cast_natCast H323
      rw [hc0, hc1, hc2, neg_zero, Real.rpow_zero, ht_nat H323]
      have hw0_le : w323P t 0 ≤ 1 - (40 / 41 : ℝ) ^ 6 := by
        dsimp [w323P]; have h1 : (40 / 41 : ℝ) ^ 6 ≤ z ^ 6 := pow_le_pow_left₀ (by norm_num) hz_lo 6
        have h1_2z9 : 1 ≤ 2 * z ^ 9 + 1 := by linarith [show (0 : ℝ) ≤ 2 * z ^ 9 by positivity]
        exact le_trans (div_le_self (sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)) h1_2z9)
          (by linarith)
      have hv_ge := v323Fn_ge_quarter (by linarith : 1 ≤ t) ht_hi
      have h12_le : w323P t 1 * z ^ H323 + w323P t 2 * z ^ H323 ≤ 250 / (H323 : ℝ) := by
        have hw12 : w323P t 1 + w323P t 2 ≤ 1 := by linarith [hw_prob.1 0, hw_sum]
        have hmul := mul_le_mul_of_nonneg_left hzH (add_nonneg (hw_prob.1 1) (hw_prob.1 2))
        have hmul1 : (w323P t 1 + w323P t 2) * (250 / (H323 : ℝ)) ≤ 250 / (H323 : ℝ) :=
          mul_le_of_le_one_left (by positivity) hw12
        linarith
      linarith [hw0_le, hv_ge, h12_le,
        show (1 - (40 / 41 : ℝ) ^ 6) + 250 / (H323 : ℝ) ≤ 1 / 4 by norm_num [H323],
        show (0 : ℝ) ≤ 90 / (H323 : ℝ) by positivity]
    · change w323P t 0 * t ^ (-(v323Cols 1 0 : ℝ)) + w323P t 1 * t ^ (-(v323Cols 1 1 : ℝ)) +
          w323P t 2 * t ^ (-(v323Cols 1 2 : ℝ)) ≤ v323Fn t + 90 / (H323 : ℝ)
      have hc0 : (v323Cols 1 0 : ℝ) = 9 * ((H323 : ℝ) - 10) / (H323 : ℝ) := by
        dsimp [v323Cols]; push_cast; rfl
      have hc1 : (v323Cols 1 1 : ℝ) = ((10 : ℕ) : ℝ) := by dsimp [v323Cols]; norm_num
      have hc2 : (v323Cols 1 2 : ℝ) = ((10 : ℕ) : ℝ) := by dsimp [v323Cols]; norm_num
      rw [hc0, hc1, hc2, ht_nat 10]
      have ht0_arg : (9 : ℝ) - 90 / H323 ≤ 9 * ((H323 : ℝ) - 10) / H323 := by
        field_simp [hH_pos.ne']; linarith
      have ht0 := ht_shift 9 ht0_arg
      have hid : v323Fn t - (w323P t 0 * z ^ 9 + w323P t 1 * z ^ 10 + w323P t 2 * z ^ 10) =
          z ^ 15 * (1 - z) ^ 2 * (1 + z) * (z ^ 3 + z ^ 2 + 1) / (2 * z ^ 9 + 1) := by
        rw [hw0, hw1, hw2]; dsimp [v323Fn, z]; field_simp [ht_pos.ne', h2z9.ne']; ring
      have hnn : 0 ≤ v323Fn t - (w323P t 0 * z ^ 9 + w323P t 1 * z ^ 10 + w323P t 2 * z ^ 10) := by
        rw [hid]; positivity
      have hw0_le1 : w323P t 0 ≤ 1 := by linarith [hw_prob.1 1, hw_prob.1 2, hw_sum]
      have hmul0 := mul_le_mul_of_nonneg_left ht0 (hw_prob.1 0)
      rw [mul_add] at hmul0
      have h0 : w323P t 0 * (10 / (H323 : ℝ)) ≤ 10 / (H323 : ℝ) :=
        mul_le_of_le_one_left (by positivity) hw0_le1
      linarith [hmul0, h0, hnn, show (10 : ℝ) / (H323 : ℝ) ≤ 90 / (H323 : ℝ) by norm_num [H323]]
    · change w323P t 0 * t ^ (-(v323Cols 2 0 : ℝ)) + w323P t 1 * t ^ (-(v323Cols 2 1 : ℝ)) +
          w323P t 2 * t ^ (-(v323Cols 2 2 : ℝ)) ≤ v323Fn t + 90 / (H323 : ℝ)
      have hc0 : (v323Cols 2 0 : ℝ) = 9 * ((H323 : ℝ) - 9) / (H323 : ℝ) := by
        dsimp [v323Cols]; push_cast; rfl
      have hc1 : (v323Cols 2 1 : ℝ) = ((12 : ℕ) : ℝ) := by dsimp [v323Cols]; norm_num
      have hc2 : (v323Cols 2 2 : ℝ) = ((9 : ℕ) : ℝ) := by dsimp [v323Cols]; norm_num
      rw [hc0, hc1, hc2, ht_nat 12, ht_nat 9]
      have ht0_arg : (9 : ℝ) - 90 / H323 ≤ 9 * ((H323 : ℝ) - 9) / H323 := by
        field_simp [hH_pos.ne']; linarith
      have ht0 := ht_shift 9 ht0_arg
      have hw0_le1 : w323P t 0 ≤ 1 := by linarith [hw_prob.1 1, hw_prob.1 2, hw_sum]
      have hmul0 := mul_le_mul_of_nonneg_left ht0 (hw_prob.1 0)
      rw [mul_add] at hmul0
      have h0 : w323P t 0 * (10 / (H323 : ℝ)) ≤ 10 / (H323 : ℝ) :=
        mul_le_of_le_one_left (by positivity) hw0_le1
      linarith [hmul0, h0, hv_exact.1,
        show (10 : ℝ) / (H323 : ℝ) ≤ 90 / (H323 : ℝ) by norm_num [H323]]
    · change w323P t 0 * t ^ (-(v323Cols 3 0 : ℝ)) + w323P t 1 * t ^ (-(v323Cols 3 1 : ℝ)) +
          w323P t 2 * t ^ (-(v323Cols 3 2 : ℝ)) ≤ v323Fn t + 90 / (H323 : ℝ)
      have hc0 : (v323Cols 3 0 : ℝ) = 9 * ((H323 : ℝ) - 12) / ((H323 : ℝ) - 6) := by
        dsimp [v323Cols]; push_cast; rfl
      have hc1 : (v323Cols 3 1 : ℝ) = 6 * (H323 : ℝ) / ((H323 : ℝ) - 6) := by
        dsimp [v323Cols]; push_cast; rfl
      have hc2 : (v323Cols 3 2 : ℝ) = (12 * (H323 : ℝ) - 90) / ((H323 : ℝ) - 6) := by
        dsimp [v323Cols]; push_cast; rfl
      rw [hc0, hc1, hc2]
      have h100 : (100 : ℝ) ≤ H323 := by norm_num [H323]
      have ht0_arg : (9 : ℝ) - 90 / H323 ≤ 9 * ((H323 : ℝ) - 12) / ((H323 : ℝ) - 6) := by
        rw [le_div_iff₀ hH6]; field_simp [hH_pos.ne']; nlinarith
      have ht0 := ht_shift 9 ht0_arg
      have ht1 : t ^ (-(6 * (H323 : ℝ) / ((H323 : ℝ) - 6))) ≤ z ^ 6 := by
        have hexp : -(6 * (H323 : ℝ) / ((H323 : ℝ) - 6)) ≤ -(6 : ℝ) := by
          rw [neg_le_neg_iff, le_div_iff₀ hH6]; linarith
        exact le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ t) hexp)
          (le_of_eq (ht_nat 6))
      have ht2_arg : (12 : ℝ) - 90 / H323 ≤ (12 * (H323 : ℝ) - 90) / ((H323 : ℝ) - 6) := by
        rw [le_div_iff₀ hH6]; field_simp [hH_pos.ne']; nlinarith
      have ht2 := ht_shift 12 ht2_arg
      have hw02_le1 : w323P t 0 + w323P t 2 ≤ 1 := by linarith [hw_prob.1 1, hw_sum]
      have hmul0 := mul_le_mul_of_nonneg_left ht0 (hw_prob.1 0)
      have hmul1 := mul_le_mul_of_nonneg_left ht1 (hw_prob.1 1)
      have hmul2 := mul_le_mul_of_nonneg_left ht2 (hw_prob.1 2)
      rw [mul_add] at hmul0 hmul2
      have h02 : w323P t 0 * (10 / (H323 : ℝ)) + w323P t 2 * (10 / (H323 : ℝ)) ≤
          10 / (H323 : ℝ) := by
        rw [← add_mul]; exact mul_le_of_le_one_left (by positivity) hw02_le1
      linarith [hmul0, hmul1, hmul2, h02, hv_exact.2.1,
        show (10 : ℝ) / (H323 : ℝ) ≤ 90 / (H323 : ℝ) by norm_num [H323]]
    · change w323P t 0 * t ^ (-(v323Cols 4 0 : ℝ)) + w323P t 1 * t ^ (-(v323Cols 4 1 : ℝ)) +
          w323P t 2 * t ^ (-(v323Cols 4 2 : ℝ)) ≤ v323Fn t + 90 / (H323 : ℝ)
      have hc0 : (v323Cols 4 0 : ℝ) = ((9 : ℕ) : ℝ) := by dsimp [v323Cols]; norm_num
      have hc1 : (v323Cols 4 1 : ℝ) = (H323 : ℕ) := by
        dsimp [v323Cols]; exact Rat.cast_natCast H323
      have hc2 : (v323Cols 4 2 : ℝ) = 0 := by dsimp [v323Cols]; norm_num
      rw [hc0, hc1, hc2, neg_zero, Real.rpow_zero, ht_nat 9, ht_nat H323]
      have hdiff : v323Fn t - (w323P t 0 * z ^ 9 + w323P t 2) =
          z ^ 6 * (z ^ 15 + z ^ 12 + z ^ 9 - z ^ 3 - 1) / (2 * z ^ 9 + 1) := by
        rw [hw0, hw2]; dsimp [v323Fn, z]; field_simp [ht_pos.ne', h2z9.ne']; ring
      have hzp : ∀ n : ℕ, ∀ c : ℝ, c ≤ (40 / 41 : ℝ) ^ n → c ≤ z ^ n := fun n c hc =>
        le_trans hc (pow_le_pow_left₀ (by norm_num) hz_lo n)
      have hpoly : 1 / 5 ≤ z ^ 15 + z ^ 12 + z ^ 9 - z ^ 3 - 1 := by
        have h1 := hzp 15 (69 / 100) (by norm_num); have h2 := hzp 12 (74 / 100) (by norm_num)
        have h3 := hzp 9 (79 / 100) (by norm_num)
        linarith [pow_le_one₀ hz_pos.le hz_lt1.le (n := 3)]
      have hgap : (1 / 20 : ℝ) ≤ v323Fn t - (w323P t 0 * z ^ 9 + w323P t 2) := by
        rw [hdiff, le_div_iff₀ h2z9]; have hz6 := hzp 6 (4 / 5) (by norm_num)
        nlinarith [pow_le_one₀ hz_pos.le hz_lt1.le (n := 9)]
      have hw1_le1 : w323P t 1 ≤ 1 := by linarith [hw_prob.1 0, hw_prob.1 2, hw_sum]
      have hmul1 := mul_le_mul_of_nonneg_left hzH (hw_prob.1 1)
      have hmul1' : w323P t 1 * z ^ H323 ≤ 250 / (H323 : ℝ) :=
        le_trans hmul1 (mul_le_of_le_one_left (by positivity) hw1_le1)
      linarith [hmul1', hgap,
        show (250 : ℝ) / (H323 : ℝ) ≤ (1 / 20 : ℝ) + 90 / (H323 : ℝ) by norm_num [H323]]
    · change w323P t 0 * t ^ (-(v323Cols 5 0 : ℝ)) + w323P t 1 * t ^ (-(v323Cols 5 1 : ℝ)) +
          w323P t 2 * t ^ (-(v323Cols 5 2 : ℝ)) ≤ v323Fn t + 90 / (H323 : ℝ)
      have hc0 : (v323Cols 5 0 : ℝ) = ((18 : ℕ) : ℝ) := by dsimp [v323Cols]; norm_num
      have hc1 : (v323Cols 5 1 : ℝ) = 0 := by dsimp [v323Cols]; norm_num
      have hc2 : (v323Cols 5 2 : ℝ) = ((15 : ℕ) : ℝ) := by dsimp [v323Cols]; norm_num
      rw [hc0, hc1, hc2, neg_zero, Real.rpow_zero, ht_nat 18, ht_nat 15]
      linarith [hv_exact.2.2, show (0 : ℝ) ≤ 90 / (H323 : ℝ) by positivity]
  calc ∑ w0 : Word table323.X (1 : ℕ+).1, P w0 * (2 : ℝ) ^ (-u * l w0)
      = ∑ x : Fin 3, w323P t x * t ^ (-(H323 : ℝ) * l (fun _ => Fin.cast table323_X.symm x)) :=
        Fintype.sum_equiv e1 _ (fun x => w323P t x *
          t ^ (-(H323 : ℝ) * l (fun _ => Fin.cast table323_X.symm x))) fun w0 => by
            dsimp [P, e1]; rw [hrpow_t (l w0)]
            rw [show w0 = fun _ => Fin.cast table323_X.symm (Fin.cast table323_X (w0 0)) from
              funext fun i => by rw [word_pnat1_eq0 w0 i]; rfl]
    _ ≤ ∑ x : Fin 3, w323P t x * ∑ k : Fin 6, μ k * t ^ (-(v323Cols k x : ℝ)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hconv x) (hw_prob.1 x)
    _ = ∑ k : Fin 6, μ k * ∑ x : Fin 3, w323P t x * t ^ (-(v323Cols k x : ℝ)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ k : Fin 6, μ k * (v323Fn t + 90 / (H323 : ℝ)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcol_le k) (hμ.1 k)
    _ = v323Fn t + 90 / (H323 : ℝ) := by rw [← Finset.sum_mul, hμ.2, one_mul]
private lemma uv1_add_uv1_is_uv2 (T : LossTable) {f1 f2 : Fin T.X → ℝ}
    (hf1 : IsUpperVector T 1 (fun w => f1 (w 0))) (hf2 : IsUpperVector T 1 (fun w => f2 (w 0))) :
    IsUpperVector T 2 (fun w => f1 (w 0) + f2 (w 1)) := by
  have h1 := (isUpperVector_one_iff T _).mp hf1; have h2 := (isUpperVector_one_iff T _).mp hf2
  refine ⟨fun w => add_nonneg (h1.1 (w 0)).1 (h2.1 (w 1)).1,
    fun w => le_trans (add_le_add (h1.1 (w 0)).2 (h2.1 (w 1)).2) (by norm_num [ch05_pnat_two_val]),
    fun μ hμ => ?_⟩
  rw [ch05_fin_sum_pnat_two]; simp_rw [mul_add, Finset.sum_add_distrib]
  linarith [h1.2 _ (marginal_isProbDist hμ 0), h2.2 _ (marginal_isProbDist hμ 1),
    sum_marginal_mul μ (fun w : Word T.X (2 : ℕ+).1 => w 0) f1,
    sum_marginal_mul μ (fun w : Word T.X (2 : ℕ+).1 => w 1) f2]
private lemma M323G_adj_id (z : ℝ) (i k : Fin 3) :
    ∑ j : Fin 3, M323G z i j * adjM323G z k j = if i = k then detM323G z else 0 := by
  rw [Fin.sum_univ_three]; fin_cases i <;> fin_cases k <;> simp [M323G, adjM323G, detM323G] <;> ring
private lemma M323G_pow_diff {z : ℝ} (hz_pos : 0 < z) (hz_lt1 : z < 1) {m n : ℕ}
    (hmn : m ≤ n) : |z ^ m - z ^ n| ≤ ((n - m : ℕ) : ℝ) * (1 - z) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hz_pos.le hz_lt1.le hmn)),
    show z ^ m - z ^ n = z ^ m * (1 - z ^ (n - m)) by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hmn]]
  have hb := one_sub_pow_le_mul' hz_pos.le hz_lt1.le (n - m)
  have hzm : z ^ m ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
  have h1m : 0 ≤ 1 - z ^ (n - m) := sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)
  nlinarith [sub_nonneg.mpr hz_lt1.le]
private lemma M323G_hadj_ub {z : ℝ} (hz_pos : 0 < z) (hz_lt1 : z < 1) (a i : Fin 3) :
    |adjM323G z a i| ≤ 21 * (1 - z) := by
  have hsub : ∀ {u v : ℕ}, (u ≤ v ∧ v - u ≤ 21 ∨ v ≤ u ∧ u - v ≤ 21) →
      |z ^ u - z ^ v| ≤ 21 * (1 - z) := fun huv => by
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact le_trans (M323G_pow_diff hz_pos hz_lt1 h1)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by linarith))
    · rw [abs_sub_comm]
      exact le_trans (M323G_pow_diff hz_pos hz_lt1 h1)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by linarith))
  fin_cases a <;> fin_cases i
  · change |z ^ 6 * z ^ 9 - z ^ 12 * z ^ 12| ≤ _; rw [← pow_add, ← pow_add]
    exact hsub (Or.inl ⟨by decide, by decide⟩)
  · change |z ^ 12 * z ^ 15 - 1 * z ^ 9| ≤ _; rw [← pow_add, one_mul]
    exact hsub (Or.inr ⟨by decide, by decide⟩)
  · change |1 * z ^ 12 - z ^ 6 * z ^ 15| ≤ _; rw [one_mul, ← pow_add]
    exact hsub (Or.inl ⟨by decide, by decide⟩)
  · change |z ^ 12 * z ^ 9 - z ^ 9 * z ^ 9| ≤ _; rw [← pow_add, ← pow_add]
    exact hsub (Or.inr ⟨by decide, by decide⟩)
  · change |z ^ 9 * z ^ 18 - z ^ 15 * z ^ 9| ≤ _; rw [← pow_add, ← pow_add]
    exact hsub (Or.inr ⟨by decide, by decide⟩)
  · change |z ^ 15 * z ^ 9 - z ^ 12 * z ^ 18| ≤ _; rw [← pow_add, ← pow_add]
    exact hsub (Or.inl ⟨by decide, by decide⟩)
  · change |z ^ 9 * z ^ 12 - z ^ 9 * z ^ 6| ≤ _; rw [← pow_add, ← pow_add]
    exact hsub (Or.inr ⟨by decide, by decide⟩)
  · change |z ^ 9 * 1 - z ^ 18 * z ^ 12| ≤ _; rw [mul_one, ← pow_add]
    exact hsub (Or.inl ⟨by decide, by decide⟩)
  · change |z ^ 18 * z ^ 6 - z ^ 9 * 1| ≤ _; rw [← pow_add, mul_one]
    exact hsub (Or.inr ⟨by decide, by decide⟩)
private lemma guardPath_V2_gain_lb {t : ℝ} (ht_lo : 251 / 250 ≤ t) (ht_hi : t ≤ 41 / 40) :
    let z := t⁻¹
    (1 / (16 * 10 ^ 6 : ℝ)) <
      (∑ i : Fin 3, ∑ j : Fin 3, w323P t i * w323P t j * z ^ (L323Mat i j)) - v323Fn t ^ 2 := by
  intro z; have ht_pos : 0 < t := by linarith
  have hz_pos : 0 < z := inv_pos.mpr ht_pos; have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [le_inv_comm₀ (by norm_num) ht_pos, show ((40 / 41 : ℝ)⁻¹) = 41 / 40 by norm_num]
    exact ht_hi
  have hz_hi : z ≤ 250 / 251 := by
    dsimp [z]; rw [inv_le_comm₀ ht_pos (by norm_num)]
    rw [show ((250 / 251 : ℝ)⁻¹) = 251 / 250 by norm_num]; exact ht_lo
  have hz_lt1 : z < 1 := lt_of_le_of_lt hz_hi (by norm_num)
  have h1mz : (1 / 251 : ℝ) ≤ 1 - z := by linarith
  have hgain_eq : (∑ i : Fin 3, ∑ j : Fin 3, w323P t i * w323P t j * z ^ (L323Mat i j)) -
      v323Fn t ^ 2 = z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) /
        (2 * z ^ 9 + 1) ^ 2 * (2 * z ^ 10 + 2 * z ^ 8 + 2 * z ^ 7 + z ^ 6 + z ^ 5 -
          z ^ 3 - 2 * z ^ 2 - z - 1) := by
    simp [Fin.sum_univ_three, L323Mat]; dsimp [w323P, v323Fn, z]
    field_simp [show (2 : ℝ) * (t⁻¹) ^ 9 + 1 ≠ 0 by positivity]; ring
  rw [hgain_eq]; have hzp : ∀ n : ℕ, ∀ c : ℝ, c ≤ (40 / 41 : ℝ) ^ n → c ≤ z ^ n := fun n c hc =>
    le_trans hc (pow_le_pow_left₀ (by norm_num) hz_lo n)
  have hz18 := hzp 18 (64 / 100) (by norm_num); have hz10 := hzp 10 (78 / 100) (by norm_num)
  have hz8 := hzp 8 (82 / 100) (by norm_num); have hz7 := hzp 7 (84 / 100) (by norm_num)
  have hz6 := hzp 6 (86 / 100) (by norm_num); have hz5 := hzp 5 (88 / 100) (by norm_num)
  have hz2 := pow_le_one₀ hz_pos.le hz_lt1.le (n := 2)
  have hz3 := pow_le_one₀ hz_pos.le hz_lt1.le (n := 3)
  have hpoly : (15 / 10 : ℝ) ≤ 2 * z ^ 10 + 2 * z ^ 8 + 2 * z ^ 7 + z ^ 6 + z ^ 5 -
      z ^ 3 - 2 * z ^ 2 - z - 1 := by linarith
  have h1mz3 : (1 / 251 : ℝ) ^ 3 ≤ (1 - z) ^ 3 := pow_le_pow_left₀ (by positivity) h1mz 3
  have hp1z2 : (38 / 10 : ℝ) ≤ (1 + z) ^ 2 := by nlinarith
  have hz2_lo := hzp 2 (95 / 100) (by norm_num)
  have hq1 : (9 / 10 : ℝ) ≤ z ^ 2 - z + 1 := by linarith
  have hq2 : (29 / 10 : ℝ) ≤ z ^ 2 + z + 1 := by linarith
  have hden : (2 * z ^ 9 + 1) ^ 2 ≤ 9 := by
    have hz9 := pow_le_one₀ hz_pos.le hz_lt1.le (n := 9)
    calc (2 * z ^ 9 + 1) ^ 2 ≤ (2 * 1 + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hz9]) 2
      _ = 9 := by norm_num
  have hdiv : (2 / 3 : ℝ) * (1 / 251 : ℝ) ^ 3 ≤ z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 *
      (z ^ 2 - z + 1) * (z ^ 2 + z + 1) / (2 * z ^ 9 + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hq12 : (261 / 100 : ℝ) ≤ (z ^ 2 - z + 1) * (z ^ 2 + z + 1) := by nlinarith only [hq1, hq2]
    have h6 : (6 : ℝ) ≤ z ^ 18 * (1 + z) ^ 2 * ((z ^ 2 - z + 1) * (z ^ 2 + z + 1)) := by
      have h18p : (0 : ℝ) ≤ z ^ 18 := by positivity
      have h1p2 : (0 : ℝ) ≤ (1 + z) ^ 2 := by positivity
      have hprod1 : (64 / 100 : ℝ) * (38 / 10) ≤ z ^ 18 * (1 + z) ^ 2 :=
        mul_le_mul hz18 hp1z2 (by norm_num) h18p
      have hprod2 : (6 : ℝ) ≤ ((64 / 100 : ℝ) * (38 / 10)) * (261 / 100) := by norm_num
      have hprod3 : ((64 / 100 : ℝ) * (38 / 10)) * (261 / 100) ≤
          (z ^ 18 * (1 + z) ^ 2) * ((z ^ 2 - z + 1) * (z ^ 2 + z + 1)) :=
        mul_le_mul hprod1 hq12 (by norm_num) (mul_nonneg h18p h1p2)
      exact le_trans hprod2 hprod3
    have h1mz3_nn : (0 : ℝ) ≤ (1 - z) ^ 3 := pow_nonneg (by linarith only [h1mz]) 3
    have hlhs : (2 / 3 : ℝ) * (1 / 251 : ℝ) ^ 3 * (2 * z ^ 9 + 1) ^ 2 ≤
        6 * (1 - z) ^ 3 := by nlinarith only [hden, h1mz3]
    have hrhs : 6 * (1 - z) ^ 3 ≤
        z ^ 18 * (1 + z) ^ 2 * ((z ^ 2 - z + 1) * (z ^ 2 + z + 1)) * (1 - z) ^ 3 :=
      mul_le_mul_of_nonneg_right h6 h1mz3_nn
    calc (2 / 3 : ℝ) * (1 / 251 : ℝ) ^ 3 * (2 * z ^ 9 + 1) ^ 2 ≤ 6 * (1 - z) ^ 3 := hlhs
      _ ≤ z ^ 18 * (1 + z) ^ 2 * ((z ^ 2 - z + 1) * (z ^ 2 + z + 1)) * (1 - z) ^ 3 := hrhs
      _ = z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) := by ring
  have hmul := mul_le_mul hdiv hpoly (by norm_num) (le_trans (by positivity) hdiv)
  have hnum : (1 / (16 * 10 ^ 6 : ℝ)) < (2 / 3 : ℝ) * (1 / 251 : ℝ) ^ 3 * (15 / 10) := by
    norm_num
  linarith
private lemma guardPath_V2_weights {t : ℝ} (ht_lo : 251 / 250 ≤ t) (ht_hi : t ≤ 41 / 40) :
    ∃ wt : Fin 3 → Fin 3 → ℝ,
      let z := t⁻¹; let eta : ℝ := 18 / 10000000; let tot := (∑ a, ∑ b, wt a b) + eta
      (∀ a b, 0 ≤ wt a b) ∧ tot < 1 - (10 : ℝ) ^ (-13 : ℤ) ∧ 0 < tot ∧
      ∀ u0 u1 : Fin 3,
        ∑ a, ∑ b, wt a b * (M323G z u0 a * M323G z u1 b) + eta * z ^ (L323Mat u0 u1) =
          v323Fn t ^ 2 := by
  have ht_pos : 0 < t := by linarith
  let z := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos; have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [le_inv_comm₀ (by norm_num) ht_pos, show ((40 / 41 : ℝ)⁻¹) = 41 / 40 by norm_num]
    exact ht_hi
  have hz_hi : z ≤ 250 / 251 := by
    dsimp [z]; rw [inv_le_comm₀ ht_pos (by norm_num)]
    rw [show ((250 / 251 : ℝ)⁻¹) = 251 / 250 by norm_num]; exact ht_lo
  have hz_lt1 : z < 1 := lt_of_le_of_lt hz_hi (by norm_num)
  have h1mz : (1 / 251 : ℝ) ≤ 1 - z := by linarith
  have h2z9 : (0 : ℝ) < 2 * z ^ 9 + 1 := by positivity
  have hdet_ne : detM323G z ≠ 0 := by
    dsimp [detM323G]; have h1 : z ≠ 0 := hz_pos.ne'; have h2 : z - 1 ≠ 0 := by linarith
    have h3 : (0 : ℝ) < z ^ 2 + z + 1 := by positivity
    have h4 : (0 : ℝ) < z ^ 6 + z ^ 3 + 1 := by positivity
    have h5 : (0 : ℝ) < z ^ 12 + z ^ 9 + 1 := by positivity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (pow_ne_zero 18 h1)) (pow_ne_zero 2 h2)) (pow_ne_zero 2 h3.ne'))
      h4.ne') h5.ne'
  have hadj_ub : ∀ a i : Fin 3, |adjM323G z a i| ≤ 21 * (1 - z) :=
    M323G_hadj_ub hz_pos hz_lt1
  have hdet_lb : 35 * (1 - z) ^ 2 ≤ |detM323G z| := by
    have hz18 : (64 / 100 : ℝ) ≤ z ^ 18 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hz_lo 18)
    have hz2p : (29 / 10 : ℝ) ≤ z ^ 2 + z + 1 := by
      have : (40 / 41 : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) hz_lo 2; linarith
    have hz6p : (27 / 10 : ℝ) ≤ z ^ 6 + z ^ 3 + 1 := by
      have h1 : (40 / 41 : ℝ) ^ 6 ≤ z ^ 6 := pow_le_pow_left₀ (by norm_num) hz_lo 6
      have h2 : (40 / 41 : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hz_lo 3; linarith
    have hz12p : (25 / 10 : ℝ) ≤ z ^ 12 + z ^ 9 + 1 := by
      have h1 : (40 / 41 : ℝ) ^ 12 ≤ z ^ 12 := pow_le_pow_left₀ (by norm_num) hz_lo 12
      have h2 : (40 / 41 : ℝ) ^ 9 ≤ z ^ 9 := pow_le_pow_left₀ (by norm_num) hz_lo 9; linarith
    have hneg : detM323G z ≤ -(35 * (1 - z) ^ 2) := by
      dsimp [detM323G]; rw [show (z - 1) ^ 2 = (1 - z) ^ 2 by ring]
      have hprod : 35 ≤ z ^ 18 * (z ^ 2 + z + 1) ^ 2 * (z ^ 6 + z ^ 3 + 1) *
          (z ^ 12 + z ^ 9 + 1) := by
        have hp1 : (35 : ℝ) ≤ (64 / 100) * (29 / 10) ^ 2 * (27 / 10) * (25 / 10) := by norm_num
        have hz2sq : (29 / 10 : ℝ) ^ 2 ≤ (z ^ 2 + z + 1) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hz2p 2
        have h12 := mul_le_mul hz18 hz2sq (by positivity) (by positivity)
        have h123 := mul_le_mul h12 hz6p (by positivity) (by positivity)
        have h1234 := mul_le_mul h123 hz12p (by positivity) (by positivity)
        linarith
      nlinarith [sq_nonneg (1 - z)]
    rw [abs_of_nonpos (by linarith [sq_nonneg (1 - z)])]; linarith
  let Minv : Fin 3 → Fin 3 → ℝ := fun a i => adjM323G z i a / detM323G z
  have hMinv_ub : ∀ a i : Fin 3, |Minv a i| ≤ (3 / 5 : ℝ) / (1 - z) := fun a i => by
    dsimp [Minv]; rw [abs_div, div_le_div_iff₀ (abs_pos.mpr hdet_ne) (by linarith)]
    calc |adjM323G z i a| * (1 - z) ≤ 21 * (1 - z) * (1 - z) :=
          mul_le_mul_of_nonneg_right (hadj_ub i a) (by linarith)
      _ = (3 / 5 : ℝ) * (35 * (1 - z) ^ 2) := by ring
      _ ≤ (3 / 5 : ℝ) * |detM323G z| := mul_le_mul_of_nonneg_left hdet_lb (by norm_num)
  let gamma : Fin 3 → Fin 3 → ℝ := fun a b =>
    ∑ i : Fin 3, ∑ j : Fin 3, Minv a i * Minv b j * z ^ (L323Mat i j)
  let Cvec : Fin 3 → ℕ := ![9, 12, 9]
  let R : Fin 3 → Fin 3 → ℝ := fun i j => z ^ (L323Mat i j) - z ^ (Cvec i + Cvec j)
  have hgamma_eq : ∀ a b : Fin 3, gamma a b =
      (if a = 2 then (1 : ℝ) else 0) * (if b = 2 then 1 else 0) +
        ∑ i : Fin 3, ∑ j : Fin 3, Minv a i * Minv b j * R i j := fun a b => by
    have hvan : ∀ x : Fin 3, ∑ i : Fin 3, Minv x i * z ^ (Cvec i) =
        if x = 2 then 1 else 0 := fun x => by
      dsimp [Minv]
      rw [show (∑ i : Fin 3, (adjM323G z i x / detM323G z) * z ^ (Cvec i)) =
        (∑ i : Fin 3, adjM323G z i x * z ^ (Cvec i)) / detM323G z from by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring]
      have hnum : ∑ i : Fin 3, adjM323G z i x * z ^ (Cvec i) =
          if x = 2 then detM323G z else 0 := by
        rw [Fin.sum_univ_three]; fin_cases x <;>
          simp [adjM323G, M323G, Cvec, detM323G] <;> ring
      rw [hnum]; split_ifs <;> [exact div_self hdet_ne; exact zero_div _]
    calc gamma a b = ∑ i, ∑ j, Minv a i * Minv b j * (R i j + z ^ (Cvec i) * z ^ (Cvec j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            dsimp [R]; rw [← pow_add]; ring
      _ = (∑ i, ∑ j, Minv a i * Minv b j * R i j) +
          (∑ i, Minv a i * z ^ (Cvec i)) * (∑ j, Minv b j * z ^ (Cvec j)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hvan a, hvan b, add_comm]
  have hR_sum : ∑ i : Fin 3, ∑ j : Fin 3, |R i j| ≤ 27 * (1 - z) := by
    let B : Fin 3 → Fin 3 → ℝ := ![![3, 8, 4], ![8, 0, 0], ![4, 0, 0]]
    have h1 : ∀ i j : Fin 3, |R i j| ≤ B i j * (1 - z) := by
      intro i j
      have h00 : |z ^ 21 - z ^ 18| ≤ 3 * (1 - z) := by
        rw [abs_sub_comm]; simpa using M323G_pow_diff hz_pos hz_lt1 (by decide : 18 ≤ 21)
      have h01 : |z ^ 13 - z ^ 21| ≤ 8 * (1 - z) := by
        simpa using M323G_pow_diff hz_pos hz_lt1 (by decide : 13 ≤ 21)
      have h02 : |z ^ 22 - z ^ 18| ≤ 4 * (1 - z) := by
        rw [abs_sub_comm]; simpa using M323G_pow_diff hz_pos hz_lt1 (by decide : 18 ≤ 22)
      fin_cases i <;> fin_cases j
      · simpa [B, R, L323Mat, Cvec] using h00
      · simpa [B, R, L323Mat, Cvec] using h01
      · simpa [B, R, L323Mat, Cvec] using h02
      · simpa [B, R, L323Mat, Cvec] using h01
      · simp [B, R, L323Mat, Cvec]
      · simp [B, R, L323Mat, Cvec]
      · simpa [B, R, L323Mat, Cvec] using h02
      · simp [B, R, L323Mat, Cvec]
      · simp [B, R, L323Mat, Cvec]
    calc ∑ i : Fin 3, ∑ j : Fin 3, |R i j|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, B i j * (1 - z) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = 27 * (1 - z) := by
          simp only [Fin.sum_univ_three, B, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          ring
  have hgamma_ub : ∀ a b : Fin 3, |gamma a b| ≤ 3000 := fun a b => by
    rw [hgamma_eq a b]; have hrem : |∑ i, ∑ j, Minv a i * Minv b j * R i j| ≤
        ((3 / 5 : ℝ) / (1 - z)) ^ 2 * (27 * (1 - z)) := by
      calc |∑ i, ∑ j, Minv a i * Minv b j * R i j|
          ≤ ∑ i, ∑ j, |Minv a i * Minv b j * R i j| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, ((3 / 5 : ℝ) / (1 - z)) ^ 2 * |R i j| :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right
                (by
                  rw [sq]; exact mul_le_mul (hMinv_ub a i) (hMinv_ub b j)
                    (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ = ((3 / 5 : ℝ) / (1 - z)) ^ 2 * ∑ i, ∑ j, |R i j| := by simp_rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hR_sum (by positivity)
    have hinv_z : (1 - z)⁻¹ ≤ 251 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hsimp : ((3 / 5 : ℝ) / (1 - z)) ^ 2 * (27 * (1 - z)) = 243 / 25 * (1 - z)⁻¹ := by
      field_simp [show (1 - z) ≠ 0 by linarith]; ring
    have hlead : |(if a = 2 then (1 : ℝ) else 0) * (if b = 2 then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have htri := abs_add_le ((if a = 2 then (1 : ℝ) else 0) * (if b = 2 then 1 else 0))
      (∑ i, ∑ j, Minv a i * Minv b j * R i j)
    rw [hsimp] at hrem; nlinarith
  have hth : IsProbDist (theta323P t) ∧ ∀ i : Fin 3, (3 / 40 : ℝ) < theta323P t i := by
    let d : ℝ := (2 * z ^ 9 + 1) * (z ^ 6 + z ^ 3 + 1); have hd_pos : 0 < d := by positivity
    have hd_le : d ≤ 9 := by
      have hz9 : z ^ 9 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
      have hz6 : z ^ 6 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
      have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le; dsimp [d]; nlinarith
    have hz15 : (68 / 100 : ℝ) ≤ z ^ 15 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hz_lo 15)
    refine ⟨⟨fun i => by
        fin_cases i
        · change 0 ≤ z ^ 9 / d; positivity
        · change 0 ≤ z ^ 15 / d; positivity
        · change 0 ≤ (z ^ 15 + 2 * z ^ 12 + z ^ 9 + z ^ 6 + z ^ 3 + 1) / d; positivity,
      by
        rw [Fin.sum_univ_three]
        change z ^ 9 / d + z ^ 15 / d +
          (z ^ 15 + 2 * z ^ 12 + z ^ 9 + z ^ 6 + z ^ 3 + 1) / d = 1
        field_simp [hd_pos.ne']; dsimp [d]; ring⟩, fun i => ?_⟩
    fin_cases i
    · change (3 / 40 : ℝ) < z ^ 9 / d; rw [lt_div_iff₀ hd_pos]
      have hz9 : (68 / 100 : ℝ) ≤ z ^ 9 := le_trans hz15
        (pow_le_pow_of_le_one hz_pos.le hz_lt1.le (by decide))
      nlinarith
    · change (3 / 40 : ℝ) < z ^ 15 / d; rw [lt_div_iff₀ hd_pos]; nlinarith
    · change (3 / 40 : ℝ) < (z ^ 15 + 2 * z ^ 12 + z ^ 9 + z ^ 6 + z ^ 3 + 1) / d
      rw [lt_div_iff₀ hd_pos]
      have : (1 : ℝ) ≤ z ^ 15 + 2 * z ^ 12 + z ^ 9 + z ^ 6 + z ^ 3 + 1 := by
        linarith [show (0 : ℝ) ≤ z ^ 15 + 2 * z ^ 12 + z ^ 9 + z ^ 6 + z ^ 3 by positivity]
      nlinarith
  let eta : ℝ := 18 / 10000000
  let wt : Fin 3 → Fin 3 → ℝ := fun a b => theta323P t a * theta323P t b - eta * gamma a b
  have hwt_nn : ∀ a b : Fin 3, 0 ≤ wt a b := fun a b => by
    have ha := hth.2 a; have hb := hth.2 b
    have hprod : (9 / 1600 : ℝ) ≤ theta323P t a * theta323P t b := by nlinarith
    have hgam : eta * gamma a b ≤ eta * 3000 := mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _) (hgamma_ub a b)) (by dsimp [eta]; positivity)
    dsimp [wt, eta] at *; linarith
  let tot : ℝ := (∑ a : Fin 3, ∑ b : Fin 3, wt a b) + eta
  have hrow_sum : ∀ u0 u1 : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, wt a b * (M323G z u0 a * M323G z u1 b)) +
        eta * z ^ (L323Mat u0 u1) = v323Fn t ^ 2 := fun u0 u1 => by
    have hinv_T : ∑ a : Fin 3, ∑ b : Fin 3, gamma a b * (M323G z u0 a * M323G z u1 b) =
        z ^ (L323Mat u0 u1) := by
      have hfactor : ∑ a, ∑ b, gamma a b * (M323G z u0 a * M323G z u1 b) =
          ∑ i : Fin 3, ∑ j : Fin 3, (∑ a : Fin 3, M323G z u0 a * Minv a i) *
            (∑ b : Fin 3, M323G z u1 b * Minv b j) * z ^ (L323Mat i j) := by
        calc ∑ a, ∑ b, gamma a b * (M323G z u0 a * M323G z u1 b)
            = ∑ a, ∑ b, ∑ i, ∑ j,
                (M323G z u0 a * Minv a i) * (M323G z u1 b * Minv b j) * z ^ (L323Mat i j) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                dsimp [gamma]; simp_rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ a, ∑ i, ∑ j, ∑ b,
                (M323G z u0 a * Minv a i) * (M323G z u1 b * Minv b j) * z ^ (L323Mat i j) :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ a, ∑ b,
                (M323G z u0 a * Minv a i) * (M323G z u1 b * Minv b j) * z ^ (L323Mat i j) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
      have hdelta : ∀ u k : Fin 3, ∑ a : Fin 3, M323G z u a * Minv a k =
          if u = k then 1 else 0 := fun u k => by
        dsimp [Minv]
        rw [show (∑ a : Fin 3, M323G z u a * (adjM323G z k a / detM323G z)) =
          (∑ a : Fin 3, M323G z u a * adjM323G z k a) / detM323G z from by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by ring,
          M323G_adj_id z u k]
        split_ifs with h <;> [exact div_self hdet_ne; exact zero_div _]
      rw [hfactor]; simp only [hdelta, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hM_row : ∀ u : Fin 3, ∑ a : Fin 3, theta323P t a * M323G z u a = v323Fn t := fun u => by
      dsimp [z]; rw [Fin.sum_univ_three]
      fin_cases u <;> simp [theta323P, M323G, v323Fn] <;>
        field_simp [show t ≠ 0 by positivity, show (2 : ℝ) * (t⁻¹) ^ 9 + 1 ≠ 0 by positivity,
          show (t⁻¹) ^ 6 + (t⁻¹) ^ 3 + 1 ≠ 0 by positivity] <;> ring
    have hprod_row : ∑ a : Fin 3, ∑ b : Fin 3,
        (theta323P t a * theta323P t b) * (M323G z u0 a * M323G z u1 b) = v323Fn t ^ 2 := by
      calc ∑ a, ∑ b, (theta323P t a * theta323P t b) * (M323G z u0 a * M323G z u1 b)
          = (∑ a, theta323P t a * M323G z u0 a) * (∑ b, theta323P t b * M323G z u1 b) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = v323Fn t ^ 2 := by rw [hM_row u0, hM_row u1, sq]
    have hsplit : ∑ a : Fin 3, ∑ b : Fin 3, wt a b * (M323G z u0 a * M323G z u1 b) =
        (∑ a : Fin 3, ∑ b : Fin 3,
          (theta323P t a * theta323P t b) * (M323G z u0 a * M323G z u1 b)) -
        eta * ∑ a : Fin 3, ∑ b : Fin 3, gamma a b * (M323G z u0 a * M323G z u1 b) := by
      simp_rw [wt, sub_mul, Finset.sum_sub_distrib]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [hprod_row, hinv_T] at hsplit; linarith [hsplit]
  have hw_prob : IsProbDist (w323P t) := ⟨fun x => by
    fin_cases x
    · change 0 ≤ (1 - z ^ 6) / (2 * z ^ 9 + 1)
      exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)) h2z9.le
    · change 0 ≤ z ^ 9 / (2 * z ^ 9 + 1); positivity
    · change 0 ≤ z ^ 6 * (1 + z ^ 3) / (2 * z ^ 9 + 1); positivity,
    by
      rw [Fin.sum_univ_three]
      change (1 - z ^ 6) / (2 * z ^ 9 + 1) + z ^ 9 / (2 * z ^ 9 + 1) +
        z ^ 6 * (1 + z ^ 3) / (2 * z ^ 9 + 1) = 1
      field_simp [h2z9.ne']; ring⟩
  have hgain_lb : (1 / (16 * 10 ^ 6 : ℝ)) <
      (∑ i : Fin 3, ∑ j : Fin 3, w323P t i * w323P t j * z ^ (L323Mat i j)) - v323Fn t ^ 2 :=
    guardPath_V2_gain_lb ht_lo ht_hi
  have hv_pos : 0 < v323Fn t := by
    have hv_rew : v323Fn t = z ^ 9 * (z ^ 12 + z ^ 9 + 1) / (2 * z ^ 9 + 1) := by
      dsimp [v323Fn, z]; field_simp [ht_pos.ne', h2z9.ne']; ring
    rw [hv_rew]; positivity
  have hv_le1 : v323Fn t ≤ 1 := by
    dsimp [v323Fn]; have hz3_1 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
    have h1 : (z ^ 3) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hz3_1
    have h2 : 0 ≤ (z ^ 3) ^ 6 * (1 - z ^ 3) / (1 + 2 * (z ^ 3) ^ 3) :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hz3_1)) (by positivity)
    linarith
  have htot_lt : tot < 1 - (10 : ℝ) ^ (-13 : ℤ) := by
    have hsum_w : tot * v323Fn t ^ 2 + eta *
        ((∑ i : Fin 3, ∑ j : Fin 3, w323P t i * w323P t j * z ^ (L323Mat i j)) - v323Fn t ^ 2) =
        v323Fn t ^ 2 := by
      have hw_M : ∀ a : Fin 3, ∑ i : Fin 3, w323P t i * M323G z i a = v323Fn t := fun a => by
        rw [Fin.sum_univ_three]; dsimp [w323P, M323G, v323Fn, z]
        fin_cases a <;>
          [change ((1 - t⁻¹ ^ 6) / (2 * t⁻¹ ^ 9 + 1)) * t⁻¹ ^ 18 +
              (t⁻¹ ^ 9 / (2 * t⁻¹ ^ 9 + 1)) * 1 +
              (t⁻¹ ^ 6 * (1 + t⁻¹ ^ 3) / (2 * t⁻¹ ^ 9 + 1)) * t⁻¹ ^ 15 = _;
           change ((1 - t⁻¹ ^ 6) / (2 * t⁻¹ ^ 9 + 1)) * t⁻¹ ^ 9 +
              (t⁻¹ ^ 9 / (2 * t⁻¹ ^ 9 + 1)) * t⁻¹ ^ 6 +
              (t⁻¹ ^ 6 * (1 + t⁻¹ ^ 3) / (2 * t⁻¹ ^ 9 + 1)) * t⁻¹ ^ 12 = _;
           change ((1 - t⁻¹ ^ 6) / (2 * t⁻¹ ^ 9 + 1)) * t⁻¹ ^ 9 +
              (t⁻¹ ^ 9 / (2 * t⁻¹ ^ 9 + 1)) * t⁻¹ ^ 12 +
              (t⁻¹ ^ 6 * (1 + t⁻¹ ^ 3) / (2 * t⁻¹ ^ 9 + 1)) * t⁻¹ ^ 9 = _] <;>
          field_simp [ht_pos.ne', show (2 : ℝ) * (t⁻¹) ^ 9 + 1 ≠ 0 by positivity] <;> ring
      have hLHS' : ∑ i, ∑ j, w323P t i * w323P t j *
          ((∑ a, ∑ b, wt a b * (M323G z i a * M323G z j b)) + eta * z ^ (L323Mat i j)) =
          v323Fn t ^ 2 := by
        calc ∑ i, ∑ j, w323P t i * w323P t j *
              ((∑ a, ∑ b, wt a b * (M323G z i a * M323G z j b)) + eta * z ^ (L323Mat i j))
            = ∑ i, ∑ j, w323P t i * w323P t j * v323Fn t ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [hrow_sum i j]
          _ = v323Fn t ^ 2 := by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hw_prob.2, one_mul]
      have hRHS_M : ∑ i, ∑ j, w323P t i * w323P t j *
          ∑ a, ∑ b, wt a b * (M323G z i a * M323G z j b) = (∑ a, ∑ b, wt a b) * v323Fn t ^ 2 := by
        calc ∑ i, ∑ j, w323P t i * w323P t j *
              ∑ a, ∑ b, wt a b * (M323G z i a * M323G z j b)
            = ∑ i, ∑ j, ∑ a, ∑ b,
                wt a b * ((w323P t i * M323G z i a) * (w323P t j * M323G z j b)) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                simp_rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ =>
                  Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ i, ∑ a, ∑ b, ∑ j,
                wt a b * ((w323P t i * M323G z i a) * (w323P t j * M323G z j b)) :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a, ∑ b, ∑ i, ∑ j,
                wt a b * ((w323P t i * M323G z i a) * (w323P t j * M323G z j b)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a, ∑ b, wt a b * ((∑ i, w323P t i * M323G z i a) *
                (∑ j, w323P t j * M323G z j b)) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                rw [Finset.sum_mul]
                simp_rw [Finset.mul_sum]
          _ = (∑ a, ∑ b, wt a b) * v323Fn t ^ 2 := by simp_rw [hw_M, ← sq, ← Finset.sum_mul]
      simp_rw [mul_add, Finset.sum_add_distrib] at hLHS'
      have h1 : ∑ i, ∑ j, w323P t i * w323P t j * (eta * z ^ (L323Mat i j)) =
          eta * ∑ i, ∑ j, w323P t i * w323P t j * z ^ (L323Mat i j) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      dsimp [tot]; linarith [hLHS', hRHS_M, h1]
    have h1 : (10 : ℝ) ^ (-13 : ℤ) < eta *
        ((∑ i, ∑ j, w323P t i * w323P t j * z ^ (L323Mat i j)) - v323Fn t ^ 2) := by
      have hmul := mul_lt_mul_of_pos_left hgain_lb (show (0 : ℝ) < eta by dsimp [eta]; norm_num)
      have hnum : (10 : ℝ) ^ (-13 : ℤ) < eta * (1 / (16 * 10 ^ 6 : ℝ)) := by
        dsimp [eta]; norm_num
      exact lt_trans hnum hmul
    have h2 : tot * v323Fn t ^ 2 < v323Fn t ^ 2 - (10 : ℝ) ^ (-13 : ℤ) := by linarith
    have hv2_pos : 0 < v323Fn t ^ 2 := sq_pos_of_pos hv_pos
    have h3 : (10 : ℝ) ^ (-13 : ℤ) ≤ (10 : ℝ) ^ (-13 : ℤ) / v323Fn t ^ 2 := by
      rw [le_div_iff₀ hv2_pos]; nlinarith [pow_le_one₀ (n := 2) hv_pos.le hv_le1,
        show (0 : ℝ) ≤ (10 : ℝ) ^ (-13 : ℤ) by positivity]
    rw [← lt_div_iff₀ hv2_pos] at h2
    have h4 : (v323Fn t ^ 2 - (10 : ℝ) ^ (-13 : ℤ)) / v323Fn t ^ 2 =
        1 - (10 : ℝ) ^ (-13 : ℤ) / v323Fn t ^ 2 := by rw [sub_div, div_self hv2_pos.ne']
    rw [h4] at h2; exact lt_of_lt_of_le h2 (sub_le_sub_left h3 1)
  have htot_pos : 0 < tot := by
    have hsum_nn : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, wt a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hwt_nn a b
    dsimp [tot, eta]; linarith
  exact ⟨wt, hwt_nn, htot_lt, htot_pos, hrow_sum⟩
private lemma guardPath_V2_gt {t : ℝ} (ht_lo : 251 / 250 ≤ t) (ht_hi : t ≤ 41 / 40) :
    let hsL : 0 ≤ sL323 ∧ sL323 ≤ 1 := sL323_bounds
    let G := guardPath323 sL323 hsL.1 hsL.2
    v323Fn t ^ 2 / (1 - (10 : ℝ) ^ (-13 : ℤ)) ≤ V_b G 2 ((H323 : ℝ) * log2 t) ∧
    V_b table323 1 ((H323 : ℝ) * log2 t) ^ 2 < V_b G 2 ((H323 : ℝ) * log2 t) := by
  intro hsL G; have ht_pos : 0 < t := by linarith
  have hH_pos : (0 : ℝ) < H323 := by { norm_num [H323] }; let z := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos; have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [le_inv_comm₀ (by norm_num) ht_pos, show ((40 / 41 : ℝ)⁻¹) = 41 / 40 by norm_num]
    exact ht_hi
  have hz_hi : z ≤ 250 / 251 := by
    dsimp [z]; rw [inv_le_comm₀ ht_pos (by norm_num)]
    rw [show ((250 / 251 : ℝ)⁻¹) = 251 / 250 by norm_num]; exact ht_lo
  have hz_lt1 : z < 1 := lt_of_le_of_lt hz_hi (by norm_num)
  obtain ⟨wt, hwt_nn, htot_lt, htot_pos, hrow_sum⟩ := guardPath_V2_weights ht_lo ht_hi
  let eta : ℝ := 18 / 10000000; let tot := (∑ a : Fin 3, ∑ b : Fin 3, wt a b) + eta
  have hv_pos : 0 < v323Fn t := by
    have h2z9 : (0 : ℝ) < 2 * z ^ 9 + 1 := by positivity
    have hv_rew : v323Fn t = z ^ 9 * (z ^ 12 + z ^ 9 + 1) / (2 * z ^ 9 + 1) := by
      dsimp [v323Fn, z]; field_simp [ht_pos.ne', h2z9.ne']; ring
    rw [hv_rew]; positivity
  have hs_nn : 0 ≤ (H323 : ℝ) * log2 t := mul_nonneg hH_pos.le (log2_nonneg (by linarith))
  have hV2_lb : v323Fn t ^ 2 / (1 - (10 : ℝ) ^ (-13 : ℤ)) ≤ V_b G 2 ((H323 : ℝ) * log2 t) := by
    let u := (H323 : ℝ) * log2 t; refine le_csInf (outer_Vb_nonempty' G 2 u) ?_
    rintro _ ⟨P, hP, rfl⟩; have hbdd := inner_Vb_bddAbove G 2 hs_nn hP
    let lB : Fin table323.X → ℝ := fun x => if x.1 = 0 then (9 : ℝ) / H323
      else if x.1 = 1 then 6 / H323 else 12 / H323
    have hlB_T : IsUpperVector table323 1 (fun w => lB (w 0)) := by
      obtain ⟨μ, hμ, hdom⟩ := P323_dominates ![9, 6, 12]
        ⟨fun x => by fin_cases x <;> simp,
          by simp; norm_num [H323], by simp; norm_num [H323],
          by simp; norm_num, by simp; norm_num, by simp; norm_num [H323]⟩
      have h9612 : ∀ x : Fin table323.X, (![9, 6, 12] (Fin.cast table323_X x) : ℝ) / H323 =
          lB x := fun x => by
        change (![9, 6, 12] (Fin.cast table323_X x) : ℝ) / H323 =
          (if (Fin.cast table323_X x).1 = 0 then (9 : ℝ) / H323
           else if (Fin.cast table323_X x).1 = 1 then 6 / H323 else 12 / H323)
        generalize Fin.cast table323_X x = x3; fin_cases x3 <;> simp
      refine (isUpperVector_one_iff table323 lB).mpr ⟨fun x => by
        dsimp [lB]; rw [show x.1 = (Fin.cast table323_X x).1 from rfl]
        generalize Fin.cast table323_X x = x3; fin_cases x3 <;> simp <;> norm_num [H323],
        fun p hp => ?_⟩
      calc g table323 p = ∑ k : Fin 6, μ k * g table323 p := by rw [← Finset.sum_mul, hμ.2, one_mul]
        _ ≤ ∑ k : Fin 6, μ k * ∑ x : Fin table323.X,
              p x * ((v323Cols k (Fin.cast table323_X x) : ℝ) / H323) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
              (((isUpperVector_one_iff table323 _).mp (v323Cols_uv k)).2 p hp) (hμ.1 k)
        _ = ∑ x : Fin table323.X, p x *
              ((∑ k : Fin 6, μ k * (v323Cols k (Fin.cast table323_X x) : ℝ)) / H323) := by
            simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ x : Fin table323.X, p x * (![9, 6, 12] (Fin.cast table323_X x) : ℝ) / H323 :=
            Finset.sum_le_sum fun x _ => by
              rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (hdom (Fin.cast table323_X x)) hH_pos.le) (hp.1 x)
        _ = ∑ x : Fin table323.X, p x * lB x :=
            Finset.sum_congr rfl fun x _ => by rw [mul_div_assoc, h9612 x]
    let lC : Fin table323.X → ℝ := fun x => if x.1 = 0 then (9 : ℝ) / H323
      else if x.1 = 1 then 12 / H323 else 9 / H323
    have hlC_T : IsUpperVector table323 1 (fun w => lC (w 0)) := by
      have hm := (isUpperVector_one_iff table323
        (fun x : Fin table323.X => (v323Cols 2 x : ℝ) / H323)).mp (v323Cols_uv 2)
      refine (isUpperVector_one_iff table323 lC).mpr ⟨fun x => by
        dsimp [lC]; rw [show x.1 = (Fin.cast table323_X x).1 from rfl]
        generalize Fin.cast table323_X x = x3; fin_cases x3 <;> simp <;> norm_num [H323],
        fun p hp => le_trans (hm.2 p hp) (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (by
          change (v323Cols 2 (Fin.cast table323_X x) : ℝ) / H323 ≤ lC x
          dsimp [lC]; rw [show x.1 = (Fin.cast table323_X x).1 from rfl]
          generalize Fin.cast table323_X x = x3
          fin_cases x3 <;> simp [v323Cols]; norm_num [H323]) (hp.1 x))⟩
    let l1 : Fin 3 → Fin 3 → ℝ := fun a x =>
      if a.1 = 0 then (v323Cols 5 x : ℝ) / H323
      else if a.1 = 1 then lB (Fin.cast table323_X.symm x) else lC (Fin.cast table323_X.symm x)
    have hl1_G : ∀ a : Fin 3, IsUpperVector G 1 (fun w => l1 a (w 0)) := fun a => by
      refine table323_uv1_to_guard hsL.1 hsL.2 ?_
      fin_cases a
      · exact v323Cols_uv 5
      · exact hlB_T
      · exact hlC_T
    let lprod : Fin 3 → Fin 3 → Word G.X (2 : ℕ+).1 → ℝ := fun a b w => l1 a (w 0) + l1 b (w 1)
    have hlprod_uv : ∀ a b : Fin 3, IsUpperVector G 2 (lprod a b) :=
      fun a b => uv1_add_uv1_is_uv2 G (hl1_G a) (hl1_G b)
    let S := sSup { w : ℝ | ∃ l : Word G.X (2 : ℕ+).1 → ℝ, IsUpperVector G 2 l ∧
      w = ∑ x, P x * (2 : ℝ) ^ (-u * l x) }
    have hprod_le : ∀ a b : Fin 3, ∑ x, P x * (2 : ℝ) ^ (-u * lprod a b x) ≤ S := fun a b =>
      le_csSup hbdd ⟨lprod a b, hlprod_uv a b, rfl⟩
    have hJ_le : ∑ x, P x * (2 : ℝ) ^ (-u * ((L323Mat (x 0) (x 1) : ℝ) / H323)) ≤ S :=
      le_csSup hbdd ⟨_, (guardPath323_L323_iff sL323 hsL.1 hsL.2).mpr le_rfl, rfl⟩
    have hrpow_z : ∀ n : ℕ, (2 : ℝ) ^ (-u * ((n : ℝ) / H323)) = z ^ n := fun n => by
      dsimp [u, z]; rw [show -((H323 : ℝ) * log2 t) * ((n : ℝ) / H323) = log2 t * (-(n : ℝ)) by
        field_simp [hH_pos.ne'], Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        two_rpow_log2 ht_pos, Real.rpow_neg ht_pos.le, Real.rpow_natCast, inv_pow]
    have hM_val : ∀ (a x : Fin 3), (2 : ℝ) ^ (-u * l1 a x) = M323G z x a := fun a x => by
      fin_cases a <;> fin_cases x <;>
        (dsimp only [l1, lB, lC, v323Cols, M323G]
         simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
           Fin.val_one, Fin.val_two, Fin.val_cast, Rat.cast_ofNat, ↓reduceIte, Rat.cast_zero]
         first
           | exact hrpow_z 6
           | exact hrpow_z 9
           | exact hrpow_z 12
           | exact hrpow_z 15
           | exact hrpow_z 18
           | rw [zero_div, mul_zero, Real.rpow_zero])
    have hmix_eq : (∑ a : Fin 3, ∑ b : Fin 3, wt a b * ∑ x, P x * (2 : ℝ) ^ (-u * lprod a b x)) +
        eta * ∑ x, P x * (2 : ℝ) ^ (-u * ((L323Mat (x 0) (x 1) : ℝ) / H323)) = v323Fn t ^ 2 := by
      have hprod_term : ∀ a b x, (2 : ℝ) ^ (-u * lprod a b x) =
          M323G z (x 0) a * M323G z (x 1) b := fun a b x => by
        dsimp [lprod]; rw [mul_add, Real.rpow_add (by norm_num), hM_val a (x 0), hM_val b (x 1)]
      have h1 : (∑ a : Fin 3, ∑ b : Fin 3, wt a b * ∑ x, P x * (2 : ℝ) ^ (-u * lprod a b x)) =
          ∑ x, P x * ∑ a : Fin 3, ∑ b : Fin 3, wt a b * (M323G z (x 0) a * M323G z (x 1) b) := by
        calc ∑ a, ∑ b, wt a b * ∑ x, P x * (2 : ℝ) ^ (-u * lprod a b x)
            = ∑ a, ∑ b, ∑ x, P x * (wt a b * (M323G z (x 0) a * M323G z (x 1) b)) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by
                  rw [hprod_term a b x]; ring
          _ = ∑ a, ∑ x, ∑ b, P x * (wt a b * (M323G z (x 0) a * M323G z (x 1) b)) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ x, ∑ a, ∑ b, P x * (wt a b * (M323G z (x 0) a * M323G z (x 1) b)) :=
              Finset.sum_comm
          _ = ∑ x, P x * ∑ a, ∑ b, wt a b * (M323G z (x 0) a * M323G z (x 1) b) :=
              Finset.sum_congr rfl fun x _ => by simp_rw [← Finset.mul_sum]
      have h2 : eta * ∑ x, P x * (2 : ℝ) ^ (-u * ((L323Mat (x 0) (x 1) : ℝ) / H323)) =
          ∑ x, P x * (eta * z ^ (L323Mat (x 0) (x 1))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by
          rw [hrpow_z (L323Mat (x 0) (x 1))]; ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      calc ∑ x, (P x * ∑ a, ∑ b, wt a b * (M323G z (x 0) a * M323G z (x 1) b) +
              P x * (eta * z ^ (L323Mat (x 0) (x 1))))
          = ∑ x, P x * ((∑ a, ∑ b, wt a b * (M323G z (x 0) a * M323G z (x 1) b)) +
              eta * z ^ (L323Mat (x 0) (x 1))) :=
            Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x, P x * v323Fn t ^ 2 := Finset.sum_congr rfl fun x _ => by rw [hrow_sum (x 0) (x 1)]
        _ = v323Fn t ^ 2 := by rw [← Finset.sum_mul, hP.2, one_mul]
    have htot_S : v323Fn t ^ 2 ≤ tot * S := by
      rw [← hmix_eq]
      have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum
        fun b (_ : b ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hprod_le a b) (hwt_nn a b)
      have h2 := mul_le_mul_of_nonneg_left hJ_le (show (0 : ℝ) ≤ eta by dsimp [eta]; norm_num)
      have hsum1 : (∑ a : Fin 3, ∑ b : Fin 3, wt a b * S) =
          (∑ a : Fin 3, ∑ b : Fin 3, wt a b) * S := by
        simp_rw [← Finset.sum_mul]
      dsimp [tot]; rw [hsum1] at h1; rw [add_mul]; linarith [h1, h2]
    exact le_trans (div_le_div_of_nonneg_left (sq_nonneg _) htot_pos htot_lt.le)
      ((div_le_iff₀ htot_pos).mpr (by rw [mul_comm]; exact htot_S))
  have hV1 := table323_V1_ub_via_P323 ht_lo ht_hi
  have hv_ge := v323Fn_ge_quarter (by linarith : 1 ≤ t) ht_hi
  have hsq1 : V_b table323 1 ((H323 : ℝ) * log2 t) ^ 2 ≤ (v323Fn t + 90 / (H323 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (V_b_pos table323 1 hs_nn).le hV1 2
  have hgap_sq : (v323Fn t + 90 / (H323 : ℝ)) ^ 2 < v323Fn t ^ 2 / (1 - (10 : ℝ) ^ (-13 : ℤ)) := by
    have hH_eq : (H323 : ℝ) = 10 ^ 16 := by norm_num [H323]
    have h13_eq : (10 : ℝ) ^ (-13 : ℤ) = 1 / 10 ^ 13 := by norm_num
    have hlin : (1 / 4 : ℝ) * v323Fn t ≤ v323Fn t ^ 2 := by nlinarith [hv_ge, hv_pos.le]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - (10 : ℝ) ^ (-13 : ℤ)), hH_eq, h13_eq]
    nlinarith [hv_ge, hlin]
  exact ⟨hV2_lb, lt_of_le_of_lt hsq1 (lt_of_lt_of_le hgap_sq hV2_lb)⟩
private lemma pow_prod_9_100 (a b : ℝ) : (a * b ^ 9) ^ 100 * b ^ 91 = a ^ 100 * b ^ 991 := by
  rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
private lemma v323Fn_100_ineqs : let high : ℝ := 41 / 40
    let mid : ℝ := 253 / 250; let low : ℝ := 251 / 250; 1 < v323Fn high ^ 100 * high ^ 991 ∧
    (v323Fn mid + 90 / (H323 : ℝ)) ^ 100 * mid ^ 991 * low ^ 9 < 1 := by
  intro high mid low
  have sq_l : ∀ {x a : ℝ} (n : ℕ) (b : ℝ), 0 ≤ a → a ≤ x ^ n → b ≤ a ^ 2 →
      b ≤ x ^ (2 * n) := fun n _ ha hax hba => by
    rw [mul_comm, pow_mul]; exact le_trans hba (pow_le_pow_left₀ ha hax 2)
  have sq_u : ∀ {x a : ℝ} (n : ℕ) (b : ℝ), 0 ≤ x → x ^ n ≤ a → a ^ 2 ≤ b →
      x ^ (2 * n) ≤ b := fun n _ hx hxa hab => by
    rw [mul_comm, pow_mul]; exact le_trans (pow_le_pow_left₀ (pow_nonneg hx n) hxa 2) hab
  have h1 : 1 < v323Fn high ^ 100 * high ^ 991 := by
    have hr : (489 / 500 : ℝ) ≤ v323Fn high * high ^ 9 := by dsimp [v323Fn, high]; norm_num
    have hx2 : (2989 / 3125 : ℝ) ≤ (489 / 500 : ℝ) ^ 2 := by norm_num
    have hx4 : (18297 / 20000 : ℝ) ≤ (489 / 500 : ℝ) ^ 4 :=
      sq_l 2 (18297 / 20000) (by norm_num) hx2 (by norm_num)
    have hx8 : (16739 / 20000 : ℝ) ≤ (489 / 500 : ℝ) ^ 8 :=
      sq_l 4 (16739 / 20000) (by norm_num) hx4 (by norm_num)
    have hx16 : (2189 / 3125 : ℝ) ≤ (489 / 500 : ℝ) ^ 16 :=
      sq_l 8 (2189 / 3125) (by norm_num) hx8 (by norm_num)
    have hx32 : (49067 / 100000 : ℝ) ≤ (489 / 500 : ℝ) ^ 32 :=
      sq_l 16 (49067 / 100000) (by norm_num) hx16 (by norm_num)
    have hx64 : (963 / 4000 : ℝ) ≤ (489 / 500 : ℝ) ^ 64 :=
      sq_l 32 (963 / 4000) (by norm_num) hx32 (by norm_num)
    have hx100 : (10807 / 100000 : ℝ) ≤ (489 / 500 : ℝ) ^ 100 := by
      rw [show (489 / 500 : ℝ) ^ 100 =
        (489 / 500 : ℝ) ^ 64 * (489 / 500 : ℝ) ^ 32 * (489 / 500 : ℝ) ^ 4 by ring]
      have hp_bound := mul_le_mul (mul_le_mul hx64 hx32 (by norm_num) (by positivity)) hx4
        (by norm_num) (by positivity)
      linarith [hp_bound, show (10807 / 100000 : ℝ) ≤
        (963 / 4000) * (49067 / 100000) * (18297 / 20000) by norm_num]
    have hy2 : (52531 / 50000 : ℝ) ≤ high ^ 2 := by dsimp [high]; norm_num
    have hy4 : (5519 / 5000 : ℝ) ≤ high ^ 4 :=
      sq_l 2 (5519 / 5000) (by norm_num) hy2 (by norm_num)
    have hy8 : (121837 / 100000 : ℝ) ≤ high ^ 8 :=
      sq_l 4 (121837 / 100000) (by norm_num) hy4 (by norm_num)
    have hy16 : (74221 / 50000 : ℝ) ≤ high ^ 16 :=
      sq_l 8 (74221 / 50000) (by norm_num) hy8 (by norm_num)
    have hy32 : (4407 / 2000 : ℝ) ≤ high ^ 32 :=
      sq_l 16 (4407 / 2000) (by norm_num) hy16 (by norm_num)
    have hy64 : (485541 / 100000 : ℝ) ≤ high ^ 64 :=
      sq_l 32 (485541 / 100000) (by norm_num) hy32 (by norm_num)
    have hy91 : (236413 / 25000 : ℝ) ≤ high ^ 91 := by
      rw [show high ^ 91 = high ^ 64 * high ^ 16 * high ^ 8 * high ^ 2 * high by ring]
      have ha := mul_le_mul (mul_le_mul hy64 hy16 (by norm_num) (by positivity)) hy8
        (by norm_num) (by positivity)
      have hb := mul_le_mul (mul_le_mul ha hy2 (by norm_num) (by positivity))
        (le_rfl : high ≤ high) (by dsimp [high]; positivity) (by positivity)
      linarith [hb, show (236413 / 25000 : ℝ) ≤ (485541 / 100000) * (74221 / 50000) *
        (121837 / 100000) * (52531 / 50000) * high by dsimp [high]; norm_num]
    have hrew : (v323Fn high * high ^ 9) ^ 100 * high ^ 91 = v323Fn high ^ 100 * high ^ 991 := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    rw [← hrew]
    have hmul := mul_le_mul (le_trans hx100 (pow_le_pow_left₀ (by norm_num) hr 100)) hy91
      (by norm_num) (by positivity)
    have hnum : (1 : ℝ) < (10807 / 100000) * (236413 / 25000) := by norm_num
    exact lt_of_lt_of_le hnum hmul
  have h2 : (v323Fn mid + 90 / (H323 : ℝ)) ^ 100 * mid ^ 991 * low ^ 9 < 1 := by
    have hr : (v323Fn mid + 90 / (H323 : ℝ)) * mid ^ 9 ≤ 618 / 625 := by
      dsimp [v323Fn, mid]; norm_num [H323]
    have hm2 : (618 / 625 : ℝ) ^ 2 ≤ 97773 / 100000 := by norm_num
    have hm4 : (618 / 625 : ℝ) ^ 4 ≤ 23899 / 25000 :=
      sq_u 2 (23899 / 25000) (by positivity) hm2 (by norm_num)
    have hm8 : (618 / 625 : ℝ) ^ 8 ≤ 45693 / 50000 :=
      sq_u 4 (45693 / 50000) (by positivity) hm4 (by norm_num)
    have hm16 : (618 / 625 : ℝ) ^ 16 ≤ 16703 / 20000 :=
      sq_u 8 (16703 / 20000) (by positivity) hm8 (by norm_num)
    have hm32 : (618 / 625 : ℝ) ^ 32 ≤ 17437 / 25000 :=
      sq_u 16 (17437 / 25000) (by positivity) hm16 (by norm_num)
    have hm64 : (618 / 625 : ℝ) ^ 64 ≤ 6081 / 12500 :=
      sq_u 32 (6081 / 12500) (by positivity) hm32 (by norm_num)
    have hm100 : (618 / 625 : ℝ) ^ 100 ≤ 32437 / 100000 := by
      rw [show (618 / 625 : ℝ) ^ 100 =
        (618 / 625 : ℝ) ^ 64 * (618 / 625 : ℝ) ^ 32 * (618 / 625 : ℝ) ^ 4 by ring]
      have hp_bound := mul_le_mul (mul_le_mul hm64 hm32 (by positivity) (by norm_num)) hm4
        (by positivity) (by norm_num)
      linarith [hp_bound, show (6081 / 12500 : ℝ) * (17437 / 25000) * (23899 / 25000) ≤
        32437 / 100000 by norm_num]
    have hz2 : mid ^ 2 ≤ 20483 / 20000 := by dsimp [mid]; norm_num
    have hz4 : mid ^ 4 ≤ 104889 / 100000 :=
      sq_u 2 (104889 / 100000) (by dsimp [mid]; positivity) hz2 (by norm_num)
    have hz8 : mid ^ 8 ≤ 55009 / 50000 :=
      sq_u 4 (55009 / 50000) (by dsimp [mid]; positivity) hz4 (by norm_num)
    have hz16 : mid ^ 16 ≤ 1513 / 1250 :=
      sq_u 8 (1513 / 1250) (by dsimp [mid]; positivity) hz8 (by norm_num)
    have hz32 : mid ^ 32 ≤ 146507 / 100000 :=
      sq_u 16 (146507 / 100000) (by dsimp [mid]; positivity) hz16 (by norm_num)
    have hz64 : mid ^ 64 ≤ 53661 / 25000 :=
      sq_u 32 (53661 / 25000) (by dsimp [mid]; positivity) hz32 (by norm_num)
    have hz91 : mid ^ 91 ≤ 296249 / 100000 := by
      rw [show mid ^ 91 = mid ^ 64 * mid ^ 16 * mid ^ 8 * mid ^ 2 * mid by ring]
      have ha := mul_le_mul (mul_le_mul hz64 hz16 (by dsimp [mid]; positivity) (by norm_num)) hz8
        (by dsimp [mid]; positivity) (by norm_num)
      have hb := mul_le_mul (mul_le_mul ha hz2 (by dsimp [mid]; positivity) (by norm_num))
        (le_rfl : mid ≤ mid) (by dsimp [mid]; positivity) (by norm_num)
      linarith [hb, show (53661 / 25000 : ℝ) * (1513 / 1250) * (55009 / 50000) *
        (20483 / 20000) * mid ≤ 296249 / 100000 by dsimp [mid]; norm_num]
    have hw9 : low ^ 9 ≤ 103661 / 100000 := by dsimp [low]; norm_num
    have hnn : 0 ≤ v323Fn mid + 90 / (H323 : ℝ) := by dsimp [v323Fn, mid]; norm_num [H323]
    rw [← congrArg (· * low ^ 9) (pow_prod_9_100 _ _)]
    have h12 := mul_le_mul (le_trans (pow_le_pow_left₀ (mul_nonneg hnn (by dsimp [mid]; positivity))
      hr 100) hm100) hz91 (by dsimp [mid]; positivity) (by norm_num)
    have h123 := mul_le_mul h12 hw9 (by dsimp [low]; positivity) (by norm_num)
    have hnum : (32437 / 100000 : ℝ) * (296249 / 100000) * (103661 / 100000) < 1 := by norm_num
    exact lt_of_le_of_lt h123 hnum
  exact ⟨h1, h2⟩
private lemma guardPath_hi_nonpos {u : ℝ} (hu_ge : (H323 : ℝ) * log2 (41 / 40) ≤ u) :
    let hsL : 0 ≤ sL323 ∧ sL323 ≤ 1 := sL323_bounds
    C_b (guardPath323 sL323 hsL.1 hsL.2) 2 u - u * ((2 : ℕ+) : ℕ) * (D323 : ℝ) ≤ 0 := by
  intro hsL; let G := guardPath323 sL323 hsL.1 hsL.2
  let high : ℝ := 41 / 40; let sp : ℝ := (H323 : ℝ) * log2 high
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have hsp_pos : 0 < sp := mul_pos hH_pos (by
    unfold log2; exact div_pos (Real.log_pos (by norm_num [high])) log_two_pos)
  have hV2_sp : v323Fn high ^ 2 ≤ V_b G 2 sp := by
    have hv2 := (guardPath_V2_gt (by norm_num [high] : 251 / 250 ≤ high) le_rfl).1
    have h1 : v323Fn high ^ 2 ≤ v323Fn high ^ 2 / (1 - (10 : ℝ) ^ (-13 : ℤ)) := by
      have h13 : (10 : ℝ) ^ (-13 : ℤ) = 1 / 10 ^ 13 := by norm_num
      rw [le_div_iff₀ (by rw [h13]; norm_num), h13]; nlinarith [sq_nonneg (v323Fn high)]
    exact le_trans h1 hv2
  have hobj_sp : C_b G 2 sp - sp * ((2 : ℕ+) : ℕ) * (D323 : ℝ) < 0 := by
    have hv_pos : 0 < v323Fn high := by dsimp [v323Fn, high]; norm_num
    have hC2_sp : C_b G 2 sp ≤ 2 * (-log2 (v323Fn high)) := by
      unfold C_b; have hlog := log2_le_log2 (pow_pos hv_pos 2) hV2_sp
      rw [log2_pow_eq hv_pos 2] at hlog; push_cast at hlog; linarith
    have hlog2_pos : 0 < log2 (v323Fn high ^ 100 * high ^ 991) := by
      unfold log2; exact div_pos (Real.log_pos v323Fn_100_ineqs.1) log_two_pos
    rw [log2_mul_add (pow_pos hv_pos 100) (by norm_num [high]),
      log2_pow_eq hv_pos 100, log2_pow_eq (by norm_num [high]) 991] at hlog2_pos
    push_cast at hlog2_pos
    have hD_eq : (D323 : ℝ) = 991 / (100 * (H323 : ℝ)) := by dsimp [D323, d323]; push_cast; ring
    rw [hD_eq, ch05_pnat_two_coe]; dsimp [sp]
    have hcancel : (H323 : ℝ) * log2 high * 2 * (991 / (100 * (H323 : ℝ))) =
        2 * (991 * log2 high / 100) := by field_simp [hH_pos.ne']
    rw [hcancel]; linarith
  have hr1 : 1 ≤ u / sp := (one_le_div hsp_pos).mpr hu_ge
  have hu_nn : 0 ≤ u := le_trans hsp_pos.le hu_ge
  have hu_pos : 0 < u := lt_of_lt_of_le hsp_pos hu_ge
  have hV2_rpow : V_b G 2 sp ^ (u / sp) ≤ V_b G 2 u := by
    refine le_csInf (outer_Vb_nonempty' G 2 u) ?_; rintro _ ⟨P, hP, rfl⟩
    have hbdd_u := inner_Vb_bddAbove G 2 hu_nn hP
    have hbdd_sp := inner_Vb_bddAbove G 2 hsp_pos.le hP
    have hV_sp_le := csInf_le (outer_Vb_bddBelow' G 2 hsp_pos.le) ⟨P, hP, rfl⟩
    let Su := sSup { w : ℝ | ∃ l : Word G.X (2 : ℕ+).1 → ℝ, IsUpperVector G 2 l ∧
      w = ∑ x, P x * (2 : ℝ) ^ (-u * l x) }
    have hSu_nn : 0 ≤ Su := le_trans (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hP.1 x) (Real.rpow_nonneg (by norm_num) _))
      (le_csSup hbdd_u ⟨fun _ => 2, by
        rw [show (2 : ℝ) = ((2 : ℕ+).1 : ℝ) by simp [ch05_pnat_two_val]]
        exact const_upperVector G 2, rfl⟩)
    have hinv_r : sSup { w : ℝ | ∃ l : Word G.X (2 : ℕ+).1 → ℝ, IsUpperVector G 2 l ∧
        w = ∑ x, P x * (2 : ℝ) ^ (-sp * l x) } ≤ Su ^ (sp / u) := by
      refine csSup_le ⟨_, fun _ => 2, by
        rw [show (2 : ℝ) = ((2 : ℕ+).1 : ℝ) by simp [ch05_pnat_two_val]]
        exact const_upperVector G 2, rfl⟩ ?_
      rintro _ ⟨l, hl, rfl⟩
      have hsum_nn : 0 ≤ ∑ x, P x * (2 : ℝ) ^ (-sp * l x) := Finset.sum_nonneg fun x _ =>
        mul_nonneg (hP.1 x) (Real.rpow_nonneg (by norm_num) _)
      have h1 : (∑ x, P x * (2 : ℝ) ^ (-sp * l x)) ^ (u / sp) ≤ Su := by
        have h0 : (∑ x, P x * (2 : ℝ) ^ (-sp * l x)) ^ (u / sp) ≤
            ∑ x, P x * ((2 : ℝ) ^ (-sp * l x)) ^ (u / sp) := by
          simpa [smul_eq_mul] using (convexOn_rpow hr1).map_sum_le (fun x _ => hP.1 x) hP.2
            (fun x _ => Real.rpow_nonneg (by norm_num) _)
        rw [show (∑ x, P x * ((2 : ℝ) ^ (-sp * l x)) ^ (u / sp)) =
            ∑ x, P x * (2 : ℝ) ^ (-u * l x) from Finset.sum_congr rfl fun x _ => by
          rw [← Real.rpow_mul (by norm_num)]; congr 2; field_simp [hsp_pos.ne']] at h0
        exact le_trans h0 (le_csSup hbdd_u ⟨l, hl, rfl⟩)
      calc ∑ x, P x * (2 : ℝ) ^ (-sp * l x)
          = ((∑ x, P x * (2 : ℝ) ^ (-sp * l x)) ^ (u / sp)) ^ (sp / u) := by
            rw [← Real.rpow_mul hsum_nn, show u / sp * (sp / u) = 1 by
              field_simp [hsp_pos.ne', hu_pos.ne'], Real.rpow_one]
        _ ≤ Su ^ (sp / u) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) h1 (div_pos hsp_pos hu_pos).le
    have hS_sp_nn : 0 ≤ sSup { w : ℝ | ∃ l : Word G.X (2 : ℕ+).1 → ℝ, IsUpperVector G 2 l ∧
        w = ∑ x, P x * (2 : ℝ) ^ (-sp * l x) } :=
      le_trans (Finset.sum_nonneg fun x _ =>
        mul_nonneg (hP.1 x) (Real.rpow_nonneg (by norm_num) _))
        (le_csSup hbdd_sp ⟨fun _ => 2, by
          rw [show (2 : ℝ) = ((2 : ℕ+).1 : ℝ) by simp [ch05_pnat_two_val]]
          exact const_upperVector G 2, rfl⟩)
    have h2 := Real.rpow_le_rpow hS_sp_nn hinv_r (div_nonneg hu_nn hsp_pos.le)
    rw [← Real.rpow_mul hSu_nn, show sp / u * (u / sp) = 1 by
      field_simp [hsp_pos.ne', hu_pos.ne'], Real.rpow_one] at h2
    exact le_trans (Real.rpow_le_rpow (V_b_pos G 2 hsp_pos.le).le hV_sp_le
      (div_nonneg hu_nn hsp_pos.le)) h2
  have hC2_le : C_b G 2 u ≤ (u / sp) * C_b G 2 sp := by
    unfold C_b; have hlog := log2_le_log2 (Real.rpow_pos_of_pos (V_b_pos G 2 hsp_pos.le) _) hV2_rpow
    rw [log2_rpow_eq (V_b_pos G 2 hsp_pos.le)] at hlog; linarith
  have hcancel : (u / sp) * (sp * ((2 : ℕ+) : ℕ) * (D323 : ℝ)) =
      u * ((2 : ℕ+) : ℕ) * (D323 : ℝ) := by field_simp [hsp_pos.ne']
  nlinarith [show 0 ≤ u / sp by positivity]

/-- Scaled guard three-threshold separation (§20.8 on §11.5):
for `table323` (`H = 10^16`, `d = 991/100`), gives the 6 exact vertices of `guard_path`,
the 5 non-box LP constraints `P323`, and strict separation `1/2 < s_L < a ≤ 1`. -/
theorem guard_path_three_thresholds : let D : ℚ := D323
    let hD0 : 0 ≤ D := by { norm_num [D, D323, d323, H323] }; let a := sCrit table323 D hD0
    (∀ k : Fin 6, IsUpperVector table323 1 (fun w => (v323Cols k (w 0) : ℝ) / H323)) ∧
    (∀ l : Word table323.X 1 → ℝ, IsUpperVector table323 1 l →
      P323 (fun x => (H323 : ℝ) * l (fun _ => x))) ∧
    (∀ l : Fin 3 → ℝ, P323 l → ∃ μ : Fin 6 → ℝ, IsProbDist μ ∧
        ∀ x : Fin 3, ∑ k : Fin 6, μ k * (v323Cols k x : ℝ) ≤ l x) ∧
    (R_J (guardPath323 (1 / 2) (by norm_num) (by norm_num)) D hD0 = R_J table323 D hD0 ∧
     ∃ p : Fin 3 → ℝ, IsProbDist p ∧ (∀ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1), 1 / 2 < s →
         g table323 p < g (guardPath323 s hs0 hs1) p)) ∧
    (∀ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1), IsUpperVector (guardPath323 s hs0 hs1) 2
        (fun u => (L323Mat (u 0) (u 1) : ℝ) / H323) ↔ s ≤ sL323) ∧
    ((1 / 2 : ℝ) < (sL323 : ℝ) ∧ (sL323 : ℝ) < a ∧ a ≤ 1 ∧
     R_J_guard table323 D hD0 a = R_C table323 D hD0) := by
  intro D hD0 a; have hD_pos : 0 < D := by norm_num [D, D323, d323, H323]
  have hD1 : D ≤ 1 := by norm_num [D, D323, d323, H323]
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have h12_eq : R_J (guardPath323 (1 / 2) (by norm_num) (by norm_num)) D hD0 =
      R_J table323 D hD0 := by
    rw [((guardPath323_eq_scaledGuard (1 / 2) (by norm_num) (by norm_num)).2.2 D hD0 hD1).1]
    exact (((scaled_guard_invariance table323 (1 / 2) (by norm_num) (by norm_num)).2.1
      (by rw [table323_Q]; norm_num)).2 D hD0 hD1).2.1
  have hjump : ∃ p : Fin 3 → ℝ, IsProbDist p ∧
      (∀ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1), 1 / 2 < s →
        g table323 p < g (guardPath323 s hs0 hs1) p) := by
    let den : ℝ := 3 * (H323 : ℝ) - 3; have hden_pos : 0 < den := by dsimp [den]; norm_num [H323]
    let p : Fin 3 → ℝ := ![(H323 : ℝ) / den, 9 / den, (2 * (H323 : ℝ) - 12) / den]
    have hp : IsProbDist p := ⟨fun x => by fin_cases x <;> dsimp [p, den] <;>
      norm_num [H323],
      by rw [Fin.sum_univ_three]; dsimp [p]; field_simp [hden_pos.ne']; dsimp [den]; ring⟩
    have h100 : (100 : ℝ) ≤ H323 := by { norm_num [H323] }; have hg_p : g table323 p = 9 / den := by
      have hq_eq : ∀ q : Fin table323.Q, h_q table323 p q = 9 / den := fun q => by
        have hsum_x : ∀ a : Fin table323.A,
            (∑ x : Fin table323.X, p x * (table323.c x q a : ℝ)) =
            ∑ x : Fin 3, p x * (((rawLoss323 x.1 (Fin.cast table323_Q q).1
              (Fin.cast table323_A a).1 : ℚ) / H323 : ℚ) : ℝ) := fun a => by
          refine Fintype.sum_equiv (Fin.castOrderIso table323_X).toEquiv _ _ (fun x => ?_)
          rw [table323_c_apply]; rfl
        refine le_antisymm
          (le_trans (Finset.inf'_le _ (Finset.mem_univ (if (Fin.cast table323_Q q).1 = 0 then
            Fin.cast table323_A.symm 0 else Fin.cast table323_A.symm 2))) (le_of_eq <| by
              rw [hsum_x, Fin.sum_univ_three]
              generalize Fin.cast table323_Q q = q2
              fin_cases q2 <;> simp [p, rawLoss323] <;>
                field_simp [hH_pos.ne', hden_pos.ne']))
          (Finset.le_inf' (fin_univ_nonempty table323.hA) _ fun a _ => by
            rw [hsum_x, Fin.sum_univ_three]
            generalize Fin.cast table323_Q q = q2
            generalize Fin.cast table323_A a = a3
            fin_cases q2 <;> fin_cases a3 <;>
              simp [p, rawLoss323] <;>
              field_simp [hH_pos.ne', hden_pos.ne'] <;>
              nlinarith [h100])
      have hq0 : h_q table323 p (Fin.cast table323_Q.symm 0) = 9 / den :=
        hq_eq (Fin.cast table323_Q.symm 0)
      exact le_antisymm (Finset.sup'_le (fin_univ_nonempty table323.hQ) _ fun q _ => (hq_eq q).le)
        (hq0 ▸ Finset.le_sup' (fun q' => h_q table323 p q')
          (Finset.mem_univ (Fin.cast table323_Q.symm 0)))
    have hhat_ge : 18 / den ≤ gHat table323 p := by
      let u : Fin 3 → ℝ := ![(H323 : ℝ) / ((H323 : ℝ) + 9), 0, 9 / ((H323 : ℝ) + 9)]
      let w : Fin 3 → ℝ := ![0, 9 / (2 * (H323 : ℝ) - 12),
        (2 * (H323 : ℝ) - 21) / (2 * (H323 : ℝ) - 12)]
      have hHp9 : (0 : ℝ) < (H323 : ℝ) + 9 := by positivity
      have h2Hm : (0 : ℝ) < 2 * (H323 : ℝ) - 12 := by norm_num [H323]
      have hu : IsProbDist u := ⟨fun x => by fin_cases x <;> dsimp [u] <;>
        norm_num [H323],
        by rw [Fin.sum_univ_three]; dsimp [u]; field_simp [hHp9.ne']; ring⟩
      have hw : IsProbDist w := ⟨fun x => by fin_cases x <;> dsimp [w] <;>
        norm_num [H323],
        by rw [Fin.sum_univ_three]; dsimp [w]; field_simp [h2Hm.ne']; ring⟩
      let lam : Fin 2 → ℝ := ![((H323 : ℝ) + 9) / den, (2 * (H323 : ℝ) - 12) / den]
      have hu0 : u 0 = (H323 : ℝ) / ((H323 : ℝ) + 9) := rfl
      have hu1 : u 1 = 0 := rfl
      have hu2 : u 2 = 9 / ((H323 : ℝ) + 9) := rfl
      have hw0 : w 0 = 0 := rfl
      have hw1 : w 1 = 9 / (2 * (H323 : ℝ) - 12) := rfl
      have hw2 : w 2 = (2 * (H323 : ℝ) - 21) / (2 * (H323 : ℝ) - 12) := rfl
      have hp0 : p 0 = (H323 : ℝ) / den := rfl
      have hp1 : p 1 = 9 / den := rfl
      have hp2 : p 2 = (2 * (H323 : ℝ) - 12) / den := rfl
      have hlam0 : lam 0 = ((H323 : ℝ) + 9) / den := rfl
      have hlam1 : lam 1 = (2 * (H323 : ℝ) - 12) / den := rfl
      have hsplit : IsConcaveSplit table323 p lam ![u, w] := ⟨by decide,
        ⟨fun i => by fin_cases i <;> dsimp [lam, den] <;> norm_num [H323],
          by rw [Fin.sum_univ_two]; rw [hlam0, hlam1]; field_simp [hden_pos.ne']
             dsimp [den]; ring⟩,
        fun i => by fin_cases i <;> [exact hu; exact hw],
        fun x => by
          rw [Fin.sum_univ_two]; change lam 0 * u x + lam 1 * w x = p x
          rw [hlam0, hlam1]; fin_cases x
          · change ((H323 : ℝ) + 9) / den * u 0 + (2 * (H323 : ℝ) - 12) / den * w 0 = p 0
            rw [hu0, hw0, hp0]; field_simp [hden_pos.ne', hHp9.ne']; ring
          · change ((H323 : ℝ) + 9) / den * u 1 + (2 * (H323 : ℝ) - 12) / den * w 1 = p 1
            rw [hu1, hw1, hp1]; dsimp [den]; norm_num [H323]
          · change ((H323 : ℝ) + 9) / den * u 2 + (2 * (H323 : ℝ) - 12) / den * w 2 = p 2
            rw [hu2, hw2, hp2]; dsimp [den]; norm_num [H323]⟩
      have hgu : 9 / ((H323 : ℝ) + 9) ≤ g table323 u :=
        le_trans (Finset.le_inf' (fin_univ_nonempty table323.hA) _ fun a _ => by
          have hsum_u : (∑ x : Fin table323.X,
              u x * (table323.c x (Fin.cast table323_Q.symm 0) a : ℝ)) =
              ∑ x : Fin 3, u x * (((rawLoss323 x.1 0 (Fin.cast table323_A a).1 : ℚ) /
                H323 : ℚ) : ℝ) := by
            refine Fintype.sum_equiv (Fin.castOrderIso table323_X).toEquiv _ _ (fun x => ?_)
            rw [table323_c_apply]; rfl
          rw [hsum_u, Fin.sum_univ_three]; generalize Fin.cast table323_A a = a3
          fin_cases a3 <;> simp [u, rawLoss323] <;>
            field_simp [hH_pos.ne', hHp9.ne'] <;> linarith)
          (Finset.le_sup' (fun q' => h_q table323 u q')
            (Finset.mem_univ (Fin.cast table323_Q.symm 0)))
      have hgw : 9 / (2 * (H323 : ℝ) - 12) ≤ g table323 w :=
        le_trans (Finset.le_inf' (fin_univ_nonempty table323.hA) _ fun a _ => by
          have hsum_w : (∑ x : Fin table323.X,
              w x * (table323.c x (Fin.cast table323_Q.symm 1) a : ℝ)) =
              ∑ x : Fin 3, w x * (((rawLoss323 x.1 1 (Fin.cast table323_A a).1 : ℚ) /
                H323 : ℚ) : ℝ) := by
            refine Fintype.sum_equiv (Fin.castOrderIso table323_X).toEquiv _ _ (fun x => ?_)
            rw [table323_c_apply]; rfl
          have h2Hm' : (-12 : ℝ) + (H323 : ℝ) * 2 ≠ 0 := by linarith
          rw [hsum_w, Fin.sum_univ_three]; generalize Fin.cast table323_A a = a3
          fin_cases a3 <;> simp [w, rawLoss323] <;>
            field_simp [hH_pos.ne', h2Hm.ne', h2Hm'] <;> nlinarith)
          (Finset.le_sup' (fun q' => h_q table323 w q')
            (Finset.mem_univ (Fin.cast table323_Q.symm 1)))
      have hsum := sum_mul_g_le_gHat table323 2 (by decide) lam ![u, w] hsplit
      rw [Fin.sum_univ_two] at hsum
      change lam 0 * g table323 u + lam 1 * g table323 w ≤ gHat table323 p at hsum
      have hid0 : lam 0 * (9 / ((H323 : ℝ) + 9)) = 9 / den := by
        rw [hlam0]; field_simp [hden_pos.ne', hHp9.ne']
      have hid1 : lam 1 * (9 / (2 * (H323 : ℝ) - 12)) = 9 / den := by
        rw [hlam1]; field_simp [hden_pos.ne', h2Hm.ne']
      have hid : lam 0 * (9 / ((H323 : ℝ) + 9)) + lam 1 * (9 / (2 * (H323 : ℝ) - 12)) =
          18 / den := by rw [hid0, hid1]; ring
      have hl0 : 0 ≤ lam 0 := by dsimp [lam, den]; norm_num [H323]
      have hl1 : 0 ≤ lam 1 := by { dsimp [lam, den]; norm_num [H323] }; nlinarith
    refine ⟨p, hp, fun s hs0 hs1 hs_gt => ?_⟩
    rw [(guardPath323_eq_scaledGuard s hs0 hs1).1 p hp,
      scaledGuard_g_formula table323 s hs0 hs1 p hp]
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have hsR : (1 / 2 : ℝ) < (s : ℝ) := by
      have hs' : ((1 / 2 : ℚ) : ℝ) < (s : ℝ) := Rat.cast_lt.mpr hs_gt
      norm_num at hs'; exact hs'
    rw [hg_p]
    calc (9 : ℝ) / den = (1 / 2 : ℝ) * (18 / den) := by ring
      _ < (s : ℝ) * (18 / den) := mul_lt_mul_of_pos_right hsR (by positivity)
      _ ≤ (s : ℝ) * gHat table323 p := mul_le_mul_of_nonneg_left hhat_ge
          (Rat.cast_nonneg.mpr hs0)
  have hsL_bounds : 0 ≤ sL323 ∧ sL323 ≤ 1 := sL323_bounds
  have hsL_gt : (1 / 2 : ℝ) < (sL323 : ℝ) := by dsimp [sL323]; norm_num [H323]
  have hRC_gt : R_J table323 D hD0 < R_C table323 D hD0 := by
    have := witness_3x2x3_minimal_question; linarith [this.2.2.1, this.2.2.2.1, this.2.2.2.2]
  have hsL_lt_a : (sL323 : ℝ) < a := by
    let G := guardPath323 sL323 hsL_bounds.1 hsL_bounds.2
    let Ts := scaledGuardTable table323 sL323 hsL_bounds.1 hsL_bounds.2
    let high : ℝ := 41 / 40; let mid : ℝ := 253 / 250; let low : ℝ := 251 / 250
    have hlow_pos : 0 < log2 low := by
      unfold log2; exact div_pos (Real.log_pos (by norm_num [low])) log_two_pos
    have hR1_gt : (9 / 100 : ℝ) * log2 low < R_b table323 1 D := by
      let sm : ℝ := (H323 : ℝ) * log2 mid
      have hsm_nn : 0 ≤ sm := mul_nonneg hH_pos.le (log2_nonneg (by norm_num [mid]))
      have hV1_ub := table323_V1_ub_via_P323 (by norm_num [mid] : 251 / 250 ≤ mid)
        (by norm_num [mid] : mid ≤ 41 / 40)
      have hV1_pos := V_b_pos table323 1 hsm_nn
      have hpow_neg : V_b table323 1 sm ^ 100 * mid ^ 991 * low ^ 9 < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (V_b_pos table323 1 hsm_nn).le hV1_ub 100)
            (by norm_num [mid]))
          (by norm_num [low])) v323Fn_100_ineqs.2
      have hlog_lt : log2 (V_b table323 1 sm ^ 100 * mid ^ 991 * low ^ 9) < 0 := by
        unfold log2; exact div_neg_of_neg_of_pos (Real.log_neg (by positivity) hpow_neg) log_two_pos
      rw [log2_mul_add (by positivity) (by norm_num [low]),
        log2_mul_add (pow_pos hV1_pos 100) (by norm_num [mid]),
        log2_pow_eq hV1_pos 100, log2_pow_eq (by norm_num [mid]) 991,
        log2_pow_eq (by norm_num [low]) 9] at hlog_lt
      push_cast at hlog_lt
      have hD_eq : (D : ℝ) = 991 / (100 * (H323 : ℝ)) := by dsimp [D, D323, d323]; push_cast; ring
      have hobj_gt :
          (9 / 100 : ℝ) * log2 low < C_b table323 1 sm - sm * ((1 : ℕ+) : ℕ) * (D : ℝ) := by
        unfold C_b; rw [hD_eq]; dsimp [sm]; rw [Nat.cast_one, mul_one]
        have hcancel :
            (H323 : ℝ) * log2 mid * (991 / (100 * (H323 : ℝ))) = 991 * log2 mid / 100 := by
          field_simp [hH_pos.ne']
        rw [hcancel]; linarith
      exact lt_of_lt_of_le hobj_gt (le_csSup (R_b_set_bddAbove table323 1 hD0) ⟨sm, hsm_nn, rfl⟩)
    have hobj2_lo : ∀ {u : ℝ}, 0 ≤ u → u ≤ (H323 : ℝ) * log2 low →
        (C_b G 2 u - u * ((2 : ℕ+) : ℕ) * (D : ℝ)) / 2 ≤ (9 / 100 : ℝ) * log2 low := by
      intro u hu hu_le
      let lmid1F : Fin G.X → ℝ := fun x => if x.1 = 0 then (9 : ℝ) / H323 else 10 / H323
      let lmid1 : Word 3 (1 : ℕ+).1 → ℝ := fun w => lmid1F (w 0)
      have hlmid1_T : IsUpperVector table323 1 lmid1 := by
        have hm1 := (isUpperVector_one_iff table323
          (fun x : Fin table323.X => (v323Cols 1 x : ℝ) / H323)).mp (v323Cols_uv 1)
        exact (isUpperVector_one_iff table323 lmid1F).mpr ⟨fun x => by
          dsimp [lmid1F]; rw [show x.1 = (Fin.cast table323_X x).1 from rfl]
          generalize Fin.cast table323_X x = x3; fin_cases x3 <;> simp <;> norm_num [H323],
          fun p hp => le_trans (hm1.2 p hp) (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (by
            change (v323Cols 1 (Fin.cast table323_X x) : ℝ) / H323 ≤ _
            dsimp [lmid1F]; rw [show x.1 = (Fin.cast table323_X x).1 from rfl]
            generalize Fin.cast table323_X x = x3
            fin_cases x3 <;> simp [v323Cols]; norm_num [H323]) (hp.1 x))⟩
      have hlmid1_G : IsUpperVector G 1 (fun w => lmid1F (w 0)) :=
        table323_uv1_to_guard hsL_bounds.1 hsL_bounds.2 hlmid1_T
      let lmid2 : Word G.X (2 : ℕ+).1 → ℝ := fun w => lmid1F (w 0) + lmid1F (w 1)
      have hlmid2_G : IsUpperVector G 2 lmid2 := uv1_add_uv1_is_uv2 G hlmid1_G hlmid1_G
      have hmax2 : ∀ w : Word G.X (2 : ℕ+).1, lmid2 w ≤ 20 / (H323 : ℝ) := fun w => by
        dsimp [lmid2, lmid1F]
        have h0 : (if (w 0).1 = 0 then (9 : ℝ) / H323 else 10 / H323) ≤ 10 / H323 := by
          split_ifs <;> [exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le; exact le_rfl]
        have h1 : (if (w 1).1 = 0 then (9 : ℝ) / H323 else 10 / H323) ≤ 10 / H323 := by
          split_ifs <;> [exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le; exact le_rfl]
        linarith [show (10 : ℝ) / H323 + 10 / H323 = 20 / H323 by ring]
      have hV2_lb : (2 : ℝ) ^ (-u * (20 / (H323 : ℝ))) ≤ V_b G 2 u := by
        refine le_csInf (outer_Vb_nonempty' G 2 u) ?_; rintro _ ⟨P, hP, rfl⟩
        calc (2 : ℝ) ^ (-u * (20 / (H323 : ℝ)))
            = ∑ x, P x * (2 : ℝ) ^ (-u * (20 / (H323 : ℝ))) := by
              rw [← Finset.sum_mul, hP.2, one_mul]
          _ ≤ ∑ x, P x * (2 : ℝ) ^ (-u * lmid2 x) := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by nlinarith [hmax2 x, hu])) (hP.1 x)
          _ ≤ _ := le_csSup (inner_Vb_bddAbove G 2 hu hP) ⟨lmid2, hlmid2_G, rfl⟩
      have hC2_ub : C_b G 2 u ≤ u * (20 / (H323 : ℝ)) := by
        unfold C_b; have hlog := log2_le_log2 (by positivity) hV2_lb; rw [log2_two_rpow] at hlog
        linarith
      have hD_eq : (D : ℝ) = 991 / (100 * (H323 : ℝ)) := by dsimp [D, D323, d323]; push_cast; ring
      have hle_u : u * (9 / (100 * (H323 : ℝ))) ≤ (9 / 100 : ℝ) * log2 low :=
        calc u * (9 / (100 * (H323 : ℝ))) ≤ ((H323 : ℝ) * log2 low) * (9 / (100 * (H323 : ℝ))) :=
              mul_le_mul_of_nonneg_right hu_le (by positivity)
          _ = _ := by field_simp [hH_pos.ne']
      have h_alg : (u * (20 / (H323 : ℝ)) - u * 2 * (991 / (100 * (H323 : ℝ)))) / 2 =
          u * (9 / (100 * (H323 : ℝ))) := by ring
      rw [hD_eq, ch05_pnat_two_coe]; linarith [hC2_ub, hle_u, h_alg]
    have hobj2_mid : ∃ M2 : ℝ, M2 < R_b table323 1 D ∧
        ∀ u ∈ Set.Icc ((H323 : ℝ) * log2 low) ((H323 : ℝ) * log2 high),
          (C_b G 2 u - u * ((2 : ℕ+) : ℕ) * (D : ℝ)) / 2 ≤ M2 := by
      let ulo := (H323 : ℝ) * log2 low; let uhi := (H323 : ℝ) * log2 high
      let f : ℝ → ℝ := fun u => (C_b G 2 u - u * ((2 : ℕ+) : ℕ) * (D : ℝ)) / 2
      have hcont : ContinuousOn f (Set.Icc ulo uhi) := by
        rw [Metric.continuousOn_iff]; intro u hu ε hε
        refine ⟨ε / (1 + (D : ℝ)), div_pos hε (by positivity), fun v hv hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have hu0 : 0 ≤ u := (mul_nonneg hH_pos.le hlow_pos.le).trans hu.1
        have hv0 : 0 ≤ v := (mul_nonneg hH_pos.le hlow_pos.le).trans hv.1
        have hdiff : |C_b G 2 v - C_b G 2 u| ≤ 2 * |v - u| := by
          rcases le_total u v with huv | hvu
          · have hc := C_b_mono_and_lipschitz G 2 hu0 huv
            rw [abs_of_nonneg hc.1, abs_of_nonneg (sub_nonneg.mpr huv)]
            simpa [ch05_pnat_two_val] using hc.2
          · have hc := C_b_mono_and_lipschitz G 2 hv0 hvu
            rw [abs_sub_comm (C_b G 2 v), abs_of_nonneg hc.1, abs_sub_comm v u,
              abs_of_nonneg (sub_nonneg.mpr hvu)]; simpa [ch05_pnat_two_val] using hc.2
        calc |f v - f u| = |(C_b G 2 v - C_b G 2 u) / 2 - (D : ℝ) * (v - u)| := by
              congr 1; dsimp [f]; ring
          _ ≤ |C_b G 2 v - C_b G 2 u| / 2 + (D : ℝ) * |v - u| := by
              calc _ ≤ |(C_b G 2 v - C_b G 2 u) / 2| + |(D : ℝ) * (v - u)| := abs_sub _ _
                _ = _ := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
                    abs_of_nonneg (Rat.cast_nonneg.mpr hD0 : (0 : ℝ) ≤ (D : ℝ))]
          _ ≤ (1 + (D : ℝ)) * |v - u| := by linarith
          _ < _ := by calc (1 + (D : ℝ)) * |v - u| < (1 + (D : ℝ)) * (ε / (1 + (D : ℝ))) :=
              mul_lt_mul_of_pos_left hdist (by positivity)
              _ = ε := mul_div_cancel₀ _ (by positivity)
      obtain ⟨um, hum_mem, hum_max⟩ := isCompact_Icc.exists_isMaxOn ⟨ulo, le_rfl,
        mul_le_mul_of_nonneg_left (log2_le_log2 (by norm_num [low]) (by norm_num [low, high]))
          hH_pos.le⟩ hcont
      let tm : ℝ := (2 : ℝ) ^ (um / (H323 : ℝ)); have htm_lo : low ≤ tm := by
        calc low = (2 : ℝ) ^ log2 low := (two_rpow_log2 (by norm_num [low])).symm
          _ ≤ tm := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((le_div_iff₀ hH_pos).mpr (by linarith [hum_mem.1]))
      have htm_hi : tm ≤ high := by
        calc tm ≤ (2 : ℝ) ^ log2 high := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((div_le_iff₀ hH_pos).mpr (by linarith [hum_mem.2]))
          _ = high := two_rpow_log2 (by norm_num [high])
      have hum_eq : um = (H323 : ℝ) * log2 tm := by
        have hlog := log2_rpow_eq (by norm_num : (0 : ℝ) < 2) (um / (H323 : ℝ))
        rw [log2_two, mul_one] at hlog
        change log2 tm = um / (H323 : ℝ) at hlog; rw [hlog, mul_div_cancel₀ _ hH_pos.ne']
      have hV_gt := (guardPath_V2_gt htm_lo htm_hi).2; rw [← hum_eq] at hV_gt
      have hum_nn : 0 ≤ um := (mul_nonneg hH_pos.le hlow_pos.le).trans hum_mem.1
      have hC_lt : C_b G 2 um / 2 < C_b table323 1 um := by
        unfold C_b; have hlog := div_lt_div_of_pos_right
          (Real.log_lt_log (pow_pos (V_b_pos table323 1 hum_nn) 2) hV_gt) log_two_pos
        change log2 (V_b table323 1 um ^ 2) < log2 (V_b G 2 um) at hlog
        rw [log2_pow_eq (V_b_pos table323 1 hum_nn) 2] at hlog; push_cast at hlog; linarith
      have hfm_lt : f um < R_b table323 1 D := by
        have hobj1 : C_b table323 1 um - um * ((1 : ℕ+) : ℕ) * (D : ℝ) ≤ R_b table323 1 D :=
          le_csSup (R_b_set_bddAbove table323 1 hD0) ⟨um, hum_nn, rfl⟩
        have hfeq : f um = C_b G 2 um / 2 - um * (D : ℝ) := by dsimp [f]; ring
        rw [ch05_pnat_one_coe, mul_one] at hobj1
        linarith
      exact ⟨f um, hfm_lt, fun u hu => hum_max hu⟩
    obtain ⟨M2, hM2_lt, hM2_ub⟩ := hobj2_mid; let cap := max ((9 / 100 : ℝ) * log2 low) M2
    have hR2_le : R_b G 2 D / 2 ≤ cap := by
      rw [div_le_iff₀ (by norm_num)]
      refine csSup_le (R_b_set_nonempty G 2 D) ?_; rintro _ ⟨u, hu, rfl⟩
      have hc1 : (9 / 100 : ℝ) * log2 low ≤ cap := le_max_left _ _
      have hc2 : M2 ≤ cap := le_max_right _ _
      have hc0 : 0 ≤ cap := le_trans (mul_nonneg (by norm_num) hlow_pos.le) hc1
      by_cases h1 : u ≤ (H323 : ℝ) * log2 low
      · exact (div_le_iff₀ (by norm_num)).mp (le_trans (hobj2_lo hu h1) hc1)
      · by_cases h2 : u ≤ (H323 : ℝ) * log2 high
        · exact (div_le_iff₀ (by norm_num)).mp (le_trans (hM2_ub u ⟨le_of_not_ge h1, h2⟩) hc2)
        · have hhi : C_b G 2 u - u * ((2 : ℕ+) : ℕ) * (D : ℝ) ≤ 0 :=
            guardPath_hi_nonpos (le_of_not_ge h2)
          exact le_trans hhi (mul_nonneg hc0 (by norm_num))
    have hRJ_lt : R_J Ts D hD0 < R_C table323 D hD0 := by
      rw [← ((guardPath323_eq_scaledGuard sL323 hsL_bounds.1 hsL_bounds.2).2.2 D hD0 hD1).1]
      have hcap_lt : cap < R_b table323 1 D := max_lt hR1_gt hM2_lt
      have hb := operational_bridge_R_C_eq_R_L_eq_R_1 table323 D hD0 hD1
      have hRJ2 : R_J G D hD0 ≤ R_b G 2 D / 2 := by
        simpa [ch05_pnat_two_val] using R_J_le_R_b_div G 2 hD_pos
      linarith [hRJ2, hb.1, hb.2.1]
    exact ((sCrit_spec table323 hD0 hD_pos hD1).2.2 hRC_gt).2 sL323 hsL_bounds.1 hsL_bounds.2 hRJ_lt
  have ha_spec := sCrit_spec table323 hD0 hD_pos hD1
  exact ⟨v323Cols_uv, table323_uv_in_P323, P323_dominates, ⟨h12_eq, hjump⟩,
    fun s hs0 hs1 => guardPath323_L323_iff s hs0 hs1,
    ⟨hsL_gt, hsL_lt_a, ha_spec.1.2, (ha_spec.2.2 hRC_gt).1⟩⟩
end GuardPathAndThresholds
section MetricCriticalScale
noncomputable def finMax {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (fin_univ_nonempty hn) p
private lemma sum_ite_eq_zero_mul {n : ℕ} (x0 : Fin n) (c : ℝ) {p : Fin n → ℝ}
    (hp : ∑ x, p x = 1) :
    ∑ x : Fin n, (if x = x0 then (0 : ℝ) else c * p x) = c * (1 - p x0) := by
  have h0 : ∑ x ∈ Finset.univ.erase x0, (if x = x0 then (0 : ℝ) else c * p x) =
      ∑ x ∈ Finset.univ.erase x0, c * p x :=
    Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]; simp only [↓reduceIte, zero_add]
  rw [h0, Finset.sum_erase_eq_sub (Finset.mem_univ x0), ← Finset.mul_sum, hp]; ring
lemma metric_g_bounds {L H : ℚ} (T : MetricLossTable) (hLH : InMetricClassLH L H T)
    {p : Fin T.X → ℝ} (hp : IsProbDist p) :
    (L : ℝ) * (1 - finMax T.hX p) ≤ g T.toLossTable p ∧
    g T.toLossTable p ≤ gHat T.toLossTable p ∧
    gHat T.toLossTable p ≤ (H : ℝ) * (1 - finMax T.hX p) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hLH.1
  have hLH_lt : (L : ℝ) < (H : ℝ) := Rat.cast_lt.mpr hLH.2.1
  obtain ⟨xMax, _, hxMax⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hX) p
  have hg_lb : (L : ℝ) * (1 - finMax T.hX p) ≤ g T.toLossTable p := by
    let q0 : Fin T.Q := ⟨0, T.hQ⟩
    refine le_trans ?_ (Finset.le_sup' (fun q => h_q T.toLossTable p q) (Finset.mem_univ q0))
    refine Finset.le_inf' (fin_univ_nonempty T.hA) _ fun a _ => ?_
    let xa : Fin T.X := ⟨a.1, T.eq_dim ▸ a.2⟩
    have hxa_le : p xa ≤ finMax T.hX p := Finset.le_sup' p (Finset.mem_univ xa)
    have hterm : ∀ x : Fin T.X,
        (if x = xa then (0 : ℝ) else (L : ℝ) * p x) ≤ p x * (T.c x q0 a : ℝ) := fun x => by
      by_cases hx : x = xa
      · subst hx; simp only [↓reduceIte]
        exact mul_nonneg (hp.1 _) (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1)
      · simp only [hx, ↓reduceIte]
        have hc := hLH.2.2.2 x xa q0 fun h => hx (Fin.ext h)
        rw [show (⟨xa.1, Nat.lt_of_lt_of_eq xa.2 T.eq_dim.symm⟩ : Fin T.A) = a from
          Fin.ext rfl] at hc
        have hLc : (L : ℝ) ≤ (T.c x q0 a : ℝ) := by
          rcases hc with h | h
          · rewrite [h]; exact le_rfl
          · rewrite [h]; exact hLH_lt.le
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hLc (hp.1 x)
    calc (L : ℝ) * (1 - finMax T.hX p) ≤ (L : ℝ) * (1 - p xa) := by nlinarith
      _ = ∑ x : Fin T.X, (if x = xa then (0 : ℝ) else (L : ℝ) * p x) :=
          (sum_ite_eq_zero_mul xa (L : ℝ) hp.2).symm
      _ ≤ ∑ x : Fin T.X, p x * (T.c x q0 a : ℝ) := Finset.sum_le_sum fun x _ => hterm x
  have hg_ub : ∀ {r : Fin T.X → ℝ}, IsProbDist r →
      g T.toLossTable r ≤ (H : ℝ) * (1 - finMax T.hX r) := fun {r} hr => by
    obtain ⟨xr, _, hxr⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hX) r
    let ar : Fin T.A := ⟨xr.1, T.eq_dim.symm ▸ xr.2⟩
    refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ fun q _ =>
      le_trans (Finset.inf'_le _ (Finset.mem_univ ar)) ?_
    have hterm : ∀ x : Fin T.X,
        r x * (T.c x q ar : ℝ) ≤ if x = xr then (0 : ℝ) else (H : ℝ) * r x := fun x => by
      by_cases hx : x = xr
      · subst hx; simp only [↓reduceIte]
        rw [show ar = ⟨x.1, _⟩ from Fin.ext rfl, T.diag_zero x q]; simp
      · simp only [hx, ↓reduceIte]
        have hc := hLH.2.2.2 x xr q fun h => hx (Fin.ext h)
        rw [show (⟨xr.1, Nat.lt_of_lt_of_eq xr.2 T.eq_dim.symm⟩ : Fin T.A) = ar from
          Fin.ext rfl] at hc
        have hcH : (T.c x q ar : ℝ) ≤ (H : ℝ) := by
          rcases hc with h | h
          · rewrite [h]; exact hLH_lt.le
          · rewrite [h]; exact le_rfl
        rw [mul_comm (H : ℝ) (r x)]
        exact mul_le_mul_of_nonneg_left hcH (hr.1 x)
    have hs := sum_ite_eq_zero_mul xr (H : ℝ) hr.2; rw [← hxr] at hs
    exact le_trans (Finset.sum_le_sum fun x _ => hterm x) (le_of_eq hs)
  have hgHat_ub : gHat T.toLossTable p ≤ (H : ℝ) * (1 - finMax T.hX p) := by
    refine csSup_le ⟨g T.toLossTable p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _),
      fun _ => 1, fun _ => p,
      ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp, fun _ => by simp⟩, by simp⟩ ?_
    rintro _ ⟨n, _, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
    have hmax_conv : finMax T.hX p ≤ ∑ i : Fin n, lam i * finMax T.hX (ps i) := by
      calc finMax T.hX p = p xMax := hxMax
        _ = ∑ i : Fin n, lam i * ps i xMax := (hsplit xMax).symm
        _ ≤ ∑ i : Fin n, lam i * finMax T.hX (ps i) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' (ps i) (Finset.mem_univ xMax)) (hlam.1 i)
    calc ∑ i : Fin n, lam i * g T.toLossTable (ps i)
        ≤ ∑ i : Fin n, lam i * ((H : ℝ) * (1 - finMax T.hX (ps i))) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg_ub (hps i)) (hlam.1 i)
      _ = (H : ℝ) * (1 - ∑ i : Fin n, lam i * finMax T.hX (ps i)) := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam.2, one_mul]
          rw [show (∑ i : Fin n, lam i * ((H : ℝ) * finMax T.hX (ps i))) =
            (H : ℝ) * ∑ i : Fin n, lam i * finMax T.hX (ps i) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      _ ≤ (H : ℝ) * (1 - finMax T.hX p) := by nlinarith
  exact ⟨hg_lb, g_le_gHat T.toLossTable hp, hgHat_ub⟩
lemma metric_sCrit_dichotomy {L H : ℚ} (T : MetricLossTable) (hLH : InMetricClassLH L H T)
    {D : ℚ} (hD0 : 0 ≤ D) (hD_pos : 0 < D) (hD1 : D ≤ 1) :
    (R_J T.toLossTable D hD0 < R_C T.toLossTable D hD0 →
      (L : ℝ) / (H : ℝ) < sCrit T.toLossTable D hD0) ∧
    (R_J T.toLossTable D hD0 = R_C T.toLossTable D hD0 → sCrit T.toLossTable D hD0 = 0) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hLH.1
  have hH_pos : (0 : ℝ) < (H : ℝ) := lt_trans hL_pos (Rat.cast_lt.mpr hLH.2.1)
  have hs0 : 0 ≤ L / H := div_nonneg hLH.1.le (lt_trans hLH.1 hLH.2.1).le
  have hs1 : L / H ≤ 1 := (div_le_one (lt_trans hLH.1 hLH.2.1)).mpr hLH.2.1.le
  let Ts := scaledGuardTable T.toLossTable (L / H) hs0 hs1
  have hg_inv : ∀ p : Fin T.X → ℝ, IsProbDist p → g Ts p = g T.toLossTable p := fun p hp => by
    rw [scaledGuard_g_formula T.toLossTable (L / H) hs0 hs1 p hp, max_eq_left]
    have hmb := metric_g_bounds T hLH hp
    calc ((L / H : ℚ) : ℝ) * gHat T.toLossTable p
        ≤ ((L : ℝ) / (H : ℝ)) * ((H : ℝ) * (1 - finMax T.hX p)) := by
          push_cast; exact mul_le_mul_of_nonneg_left hmb.2.2 (by positivity)
      _ = (L : ℝ) * (1 - finMax T.hX p) := by rw [← mul_assoc, div_mul_cancel₀ _ hH_pos.ne']
      _ ≤ g T.toLossTable p := hmb.1
  have hRJ_eq : R_J Ts D hD0 = R_J T.toLossTable D hD0 := by
    have hUV : ∀ (b : ℕ+) (l : Word T.X b.1 → ℝ), IsUpperVector Ts b l ↔
        IsUpperVector T.toLossTable b l := fun b l => by
      constructor <;> rintro ⟨h0, h1, hμ⟩ <;> refine ⟨h0, h1, fun μ hμ_p => ?_⟩ <;>
        have heq : (∑ i : Fin b.1, g Ts (fun x => ∑ u, if u i = x then μ u else 0)) =
            ∑ i : Fin b.1, g T.toLossTable (fun x => ∑ u, if u i = x then μ u else 0) :=
          Finset.sum_congr rfl fun i _ => hg_inv _ (marginal_isProbDist hμ_p i)
      · exact le_trans heq.symm.le (hμ μ hμ_p)
      · exact le_trans heq.le (hμ μ hμ_p)
    have hRb : ∀ b : ℕ+, R_b Ts b D = R_b T.toLossTable b D := fun b => by
      have hV : V_b Ts b = V_b T.toLossTable b := by
        funext r; unfold V_b
        have h_in : ∀ (P : Word T.X b.1 → ℝ),
            { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector Ts b l ∧
              w = ∑ x, P x * (2 : ℝ) ^ (-r * l x) } =
            { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T.toLossTable b l ∧
              w = ∑ x, P x * (2 : ℝ) ^ (-r * l x) } := fun P => by
          refine Set.ext fun w => ?_; simp only [Set.mem_ofPred_eq]
          exact ⟨fun ⟨l, hl, h⟩ => ⟨l, (hUV b l).mp hl, h⟩,
            fun ⟨l, hl, h⟩ => ⟨l, (hUV b l).mpr hl, h⟩⟩
        refine congrArg sInf (Set.ext fun v => ?_); simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨P, hP, h⟩ => ⟨P, hP, h.trans (congrArg sSup (h_in P))⟩,
          fun ⟨P, hP, h⟩ => ⟨P, hP, h.trans (congrArg sSup (h_in P).symm)⟩⟩
      unfold R_b; simp_rw [show ∀ r, C_b Ts b r = C_b T.toLossTable b r from fun r => by
        unfold C_b; rw [hV]]
    have hb1 := operational_bridge_R_C_eq_R_L_eq_R_1 T.toLossTable D hD0 hD1
    have hb2 := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1
    rw [hb2.2.2, hb1.2.2]; exact iInf_congr fun b => by rw [hRb b]
  have hsp := sCrit_spec T.toLossTable hD0 hD_pos hD1; refine ⟨fun hlt => ?_, hsp.2.1⟩
  have h1 := (hsp.2.2 hlt).2 (L / H) hs0 hs1 (by rwa [hRJ_eq]); push_cast at h1; exact h1
def padLive (N : ℕ) (_hN : 0 < N) (x : Fin 100) (i : Fin N) : Fin (100 * N + 3) :=
  ⟨x.1 * N + i.1, by have hx := x.2; have hi := i.2; nlinarith⟩
def padAux (N : ℕ) (a : Fin 3) : Fin (100 * N + 3) := ⟨100 * N + a.1, by omega⟩
def metricPadCost (L H : ℚ) (N : ℕ) (_hN : 0 < N)
    (u : Fin (100 * N + 3)) (q : Fin 30) (v : Fin (100 * N + 3)) : ℚ :=
  if hu : u.1 < 100 * N then if hv : v.1 < 100 * N then if u = v then 0 else H
    else L + (H - L) * table100.c
      (Fin.cast (show 100 = table100.X from rfl)
        ⟨u.1 / N, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (Nat.mul_comm 100 N))⟩)
      (Fin.cast (show 30 = table100.Q from rfl) q)
      (Fin.cast (show 3 = table100.A from rfl) ⟨v.1 - 100 * N, by omega⟩)
  else
    if hv : v.1 < 100 * N then
      L + (H - L) * table100.c
        (Fin.cast (show 100 = table100.X from rfl)
          ⟨v.1 / N, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hv (Nat.mul_comm 100 N))⟩)
        (Fin.cast (show 30 = table100.Q from rfl) q)
        (Fin.cast (show 3 = table100.A from rfl) ⟨u.1 - 100 * N, by omega⟩)
    else if u = v then 0 else L
def metricPaddingTable (L H : ℚ) (N : ℕ) (hN : 0 < N)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1) : MetricLossTable where
  X := 100 * N + 3
  Q := 30
  A := 100 * N + 3
  hX := by omega
  hQ := by decide
  hA := by omega
  c := metricPadCost L H N hN
  h_bounds u q v := by
    have aux : ∀ a : ℚ, 0 ≤ a → a ≤ 1 →
        0 ≤ L + (H - L) * a ∧ L + (H - L) * a ≤ 1 := fun a ha0 ha1 =>
      ⟨by nlinarith, by nlinarith⟩
    dsimp [metricPadCost]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_trans hL0.le hLH.le, hH1⟩
    · exact aux _ (table100.h_bounds _ _ _).1 (table100.h_bounds _ _ _).2
    · exact aux _ (table100.h_bounds _ _ _).1 (table100.h_bounds _ _ _).2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hL0.le, le_trans hLH.le hH1⟩
  h_row_min u q := ⟨u, by dsimp [metricPadCost]; by_cases hu : u.1 < 100 * N <;> simp [hu]⟩
  eq_dim := rfl
  diag_zero u q := by dsimp [metricPadCost]; by_cases hu : u.1 < 100 * N <;> simp [hu]
  symm u v q := by
    dsimp [metricPadCost]
    by_cases hu : u.1 < 100 * N <;> by_cases hv : v.1 < 100 * N <;> simp [hu, hv, eq_comm]
  tri u v w q := by
    have hdiag : ∀ a, metricPadCost L H N hN a q a = 0 := fun a => by
      dsimp [metricPadCost]; by_cases ha : a.1 < 100 * N <;> simp [ha]
    have hnn : ∀ a b, 0 ≤ metricPadCost L H N hN a q b := fun a b => by
      have aux_nn : ∀ c : ℚ, 0 ≤ c → 0 ≤ L + (H - L) * c := fun c hc =>
        add_nonneg hL0.le (mul_nonneg (sub_nonneg.mpr hLH.le) hc)
      dsimp [metricPadCost]; split_ifs
      · exact le_rfl
      · exact le_trans hL0.le hLH.le
      · exact aux_nn _ (table100.h_bounds _ _ _).1
      · exact aux_nn _ (table100.h_bounds _ _ _).1
      · exact le_rfl
      · exact hL0.le
    by_cases huw : u = w
    · subst huw; rw [hdiag u]; exact add_nonneg (hnn u v) (hnn v u)
    · by_cases huv : u = v
      · subst huv; rw [hdiag u, zero_add]
      · by_cases hvw : v = w
        · subst hvw; rw [hdiag v, add_zero]
        · have hlb : ∀ a b, a ≠ b → L ≤ metricPadCost L H N hN a q b := fun a b hab => by
            have aux_lb : ∀ c : ℚ, 0 ≤ c → L ≤ L + (H - L) * c := fun c hc =>
              le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hLH.le) hc)
            dsimp [metricPadCost]
            by_cases ha : a.1 < 100 * N <;> by_cases hb : b.1 < 100 * N
            · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)]
              split_ifs with heq
              · exact absurd heq hab
              · exact hLH.le
            · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_right_of_eq_false (eq_false hb)]
              exact aux_lb _ (table100.h_bounds _ _ _).1
            · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_left_of_eq_true (eq_true hb)]
              exact aux_lb _ (table100.h_bounds _ _ _).1
            · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_right_of_eq_false (eq_false hb)]
              split_ifs with heq
              · exact absurd heq hab
              · exact le_rfl
          have hub : ∀ a b, metricPadCost L H N hN a q b ≤ H := fun a b => by
            have aux_ub : ∀ c : ℚ, c ≤ 1 → L + (H - L) * c ≤ H := fun c hc => by
              have h := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hLH.le); linarith
            dsimp [metricPadCost]; by_cases ha : a.1 < 100 * N <;> by_cases hb : b.1 < 100 * N
            · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)]
              split_ifs <;> [exact hL0.le.trans hLH.le; exact le_rfl]
            · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_right_of_eq_false (eq_false hb)]
              exact aux_ub _ (table100.h_bounds _ _ _).2
            · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_left_of_eq_true (eq_true hb)]
              exact aux_ub _ (table100.h_bounds _ _ _).2
            · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_right_of_eq_false (eq_false hb)]
              split_ifs <;> [exact hL0.le.trans hLH.le; exact hLH.le]
          linarith [hub u w, hlb u v huv, hlb v w hvw]
private lemma metricPaddingTable_X (L H : ℚ) (N : ℕ) (hN : 0 < N)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1) :
    (metricPaddingTable L H N hN hL0 hLH hH2L hH1).X = 100 * N + 3 := rfl
private lemma metricPaddingTable_Q (L H : ℚ) (N : ℕ) (hN : 0 < N)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1) :
    (metricPaddingTable L H N hN hL0 hLH hH2L hH1).Q = 30 := rfl
private lemma metricPaddingTable_A (L H : ℚ) (N : ℕ) (hN : 0 < N)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1) :
    (metricPaddingTable L H N hN hL0 hLH hH2L hH1).A = 100 * N + 3 := rfl
private lemma metricPaddingTable_c_apply (L H : ℚ) (N : ℕ) (hN : 0 < N)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (u : Fin (metricPaddingTable L H N hN hL0 hLH hH2L hH1).X)
    (q : Fin (metricPaddingTable L H N hN hL0 hLH hH2L hH1).Q)
    (v : Fin (metricPaddingTable L H N hN hL0 hLH hH2L hH1).A) :
    (metricPaddingTable L H N hN hL0 hLH hH2L hH1).c u q v =
      metricPadCost L H N hN (Fin.cast (metricPaddingTable_X L H N hN hL0 hLH hH2L hH1) u)
        (Fin.cast (metricPaddingTable_Q L H N hN hL0 hLH hH2L hH1) q)
        (Fin.cast (metricPaddingTable_A L H N hN hL0 hLH hH2L hH1) v) := rfl
private lemma metricPadding_isTwoPrice (L H : ℚ) (N : ℕ) (hN : 0 < N)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1) :
    InMetricClassLH L H (metricPaddingTable L H N hN hL0 hLH hH2L hH1) := by
  refine ⟨hL0, hLH, hH2L, fun u v q huv => ?_⟩
  rw [metricPaddingTable_c_apply]; dsimp [metricPadCost]
  have hne_val : ∀ {a b : Fin (100 * N + 3)}, a.1 = u.1 → b.1 = v.1 → a ≠ b :=
    fun ha hb h => huv (ha.symm.trans ((congrArg Fin.val h).trans hb))
  split_ifs
  · exact absurd (by assumption) (hne_val rfl rfl)
  · exact Or.inr rfl
  · rcases witness_100x30x3_gap_core.1 _ _ _ with h0 | h1 <;>
      [left; right] <;> [rw [h0]; rw [h1]] <;> ring
  · rcases witness_100x30x3_gap_core.1 _ _ _ with h0 | h1 <;>
      [left; right] <;> [rw [h0]; rw [h1]] <;> ring
  · exact absurd (by assumption) (hne_val rfl rfl)
  · exact Or.inl rfl
private lemma padLive_inj {N : ℕ} (hN : 0 < N) :
    Function.Injective (fun p : Fin 100 × Fin N => padLive N hN p.1 p.2) := fun p1 p2 hp => by
  have hv := congrArg Fin.val hp; dsimp [padLive] at hv
  have hd := congrArg (· / N) hv; have hm := congrArg (· % N) hv
  rw [mul_comm p1.1.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt p1.2.2, add_zero,
    mul_comm p2.1.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt p2.2.2, add_zero] at hd
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p1.2.2, Nat.mod_eq_of_lt p2.2.2] at hm
  exact Prod.ext (Fin.ext hd) (Fin.ext hm)
private lemma sum_padAux_eq {n : ℕ} (N : ℕ) (hN_eq : n = 100 * N + 3) (f : Fin n → ℝ) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin n => ¬ u.1 < 100 * N), f u =
      ∑ a : Fin 3, f (Fin.cast hN_eq.symm (padAux N a)) := by
  subst hN_eq
  exact Finset.sum_bij (fun u hu => ⟨u.1 - 100 * N, by
    have := u.2; have := (Finset.mem_filter.mp hu).2; omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun u1 h1 u2 h2 heq => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
      ext; have := congrArg Fin.val heq; dsimp at this; omega)
    (fun a _ => ⟨padAux N a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [padAux]; omega⟩,
      by ext; simp [padAux]⟩)
    fun u hu => by have := (Finset.mem_filter.mp hu).2; congr 1; ext; dsimp [padAux]; omega
private lemma sum_padLive_eq {n : ℕ} (N : ℕ) (hN_eq : n = 100 * N + 3) (hN : 0 < N)
    (f : Word n (1 : ℕ+).1 → ℝ) :
    ∑ w ∈ Finset.univ.filter (fun w : Word n (1 : ℕ+).1 => (w 0).1 < 100 * N), f w =
      ∑ p : Fin N × Fin 100, f (fun _ => Fin.cast hN_eq.symm (padLive N hN p.2 p.1)) := by
  subst hN_eq
  exact Finset.sum_bij (fun w hw => (⟨(w 0).1 % N, Nat.mod_lt _ hN⟩,
      ⟨(w 0).1 / N,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Finset.mem_filter.mp hw).2 (Nat.mul_comm 100 N))⟩))
    (fun _ _ => Finset.mem_univ _)
    (fun w1 _ w2 _ h => by
      ext i; rw [word_pnat1_eq0 w1 i, word_pnat1_eq0 w2 i]
      have h1 := congrArg Fin.val (Prod.ext_iff.mp h).1
      have h2 := congrArg Fin.val (Prod.ext_iff.mp h).2; dsimp at h1 h2
      have hd1 := Nat.div_add_mod (w1 0).1 N
      have hd2 := Nat.div_add_mod (w2 0).1 N
      exact hd1.symm.trans (by rw [h1, h2]; exact hd2))
    (fun p _ => ⟨fun _ => padLive N hN p.2 p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [padLive]; have := p.2.2; have := p.1.2; nlinarith⟩, by
      ext <;> dsimp [padLive]
      · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.2]
      · rw [mul_comm p.2.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt p.1.2, add_zero]⟩)
    fun w _ => by
      congr 1; funext i; rw [word_pnat1_eq0 w i]; apply Fin.ext; dsimp [padLive]
      have hd := Nat.div_add_mod (w 0).1 N
      rw [Nat.mul_comm ((w 0).1 / N) N]; exact hd.symm
private lemma sum_tail_eq {n : ℕ} (N : ℕ) (hN : n = 100 * N + 3) (f : Fin n → ℝ)
    (h0 : ∀ a : Fin n, a.1 < 100 * N → f a = 0) :
    ∑ a : Fin n, f a = ∑ b : Fin 3, f (Fin.cast hN.symm ⟨100 * N + b.1, by omega⟩) := by
  subst hN
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin (100 * N + 3) =>
    a.1 < 100 * N)]
  rw [Finset.sum_eq_zero (fun a ha => h0 a (Finset.mem_filter.mp ha).2),
    zero_add, sum_padAux_eq N rfl]
  rfl
private lemma sum_t100_A_cast (f : Fin table100.A → ℝ) :
    (∑ a : Fin table100.A, f a) = ∑ b : Fin 3, f (Fin.cast table100_A.symm b) :=
  (Fintype.sum_equiv (Fin.castOrderIso table100_A.symm).toEquiv _ f (fun _ => rfl)).symm

private lemma metricPadCost_proj_le {L H : ℚ} (hL0 : 0 < L) (hLH : L < H)
    (N : ℕ) (hN : 0 < N) (x : Fin (100 * N + 3)) (q : Fin 30) (b : Fin 3) :
    (metricPadCost L H N hN x q (padAux N b) : ℝ) ≤
      (L : ℝ) + ((H - L : ℚ) : ℝ) * (table100.c
        (if hx : x.1 < 100 * N then
          Fin.cast table100_X.symm ⟨x.1 / N,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hx (Nat.mul_comm 100 N))⟩
        else Fin.cast table100_X.symm 0)
        (Fin.cast table100_Q.symm q) (Fin.cast table100_A.symm b) : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hL0
  have hHL_pos : (0 : ℝ) < ((H - L : ℚ) : ℝ) := Rat.cast_pos.mpr (sub_pos.mpr hLH)
  dsimp [metricPadCost, padAux]
  have hge : ¬ 100 * N + b.1 < 100 * N := by omega
  by_cases hx : x.1 < 100 * N
  · simp only [hx, hge, ↓reduceDIte]
    have ha : ∀ h, (Fin.cast table100_A.symm ⟨100 * N + b.1 - 100 * N, h⟩ : Fin table100.A) =
        Fin.cast table100_A.symm b := fun _ => Fin.ext (by dsimp; omega)
    rw [ha _]; push_cast; rfl
  · simp only [hx, hge, ↓reduceDIte]
    have hc0 := (table100.h_bounds (Fin.cast table100_X.symm 0) (Fin.cast table100_Q.symm q)
      (Fin.cast table100_A.symm b)).1
    have hc0R : (0 : ℝ) ≤ (table100.c (Fin.cast table100_X.symm 0)
        (Fin.cast table100_Q.symm q) (Fin.cast table100_A.symm b) : ℝ) :=
      Rat.cast_nonneg.mpr hc0
    split_ifs
    · rw [Rat.cast_zero]; nlinarith [hc0R, hL_pos, hHL_pos]
    · nlinarith [hc0R, hL_pos, hHL_pos]

private lemma metricPadCost_padAux_eq (L H : ℚ) (N : ℕ) (hN : 0 < N)
    (x : Fin 100) (i : Fin N) (q : Fin 30) (a : Fin 3) :
    (metricPadCost L H N hN (padLive N hN x i) q (padAux N a) : ℝ) =
      (L : ℝ) + ((H - L : ℚ) : ℝ) *
        (table100.c (Fin.cast table100_X.symm x) (Fin.cast table100_Q.symm q)
          (Fin.cast table100_A.symm a) : ℝ) := by
  dsimp [metricPadCost, padLive, padAux]
  have hlt1 : x.1 * N + i.1 < 100 * N := by have := x.2; have := i.2; nlinarith
  have ha_ge : ¬ 100 * N + a.1 < 100 * N := by omega
  simp only [hlt1, ha_ge, ↓reduceDIte]
  have hx_eq : ∀ h, (Fin.cast table100_X.symm ⟨(x.1 * N + i.1) / N, h⟩ : Fin table100.X) =
      Fin.cast table100_X.symm x := fun _ => Fin.ext (by
    dsimp; rw [mul_comm x.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt i.2, add_zero])
  have ha_eq : ∀ h, (Fin.cast table100_A.symm ⟨100 * N + a.1 - 100 * N, h⟩ :
      Fin table100.A) = Fin.cast table100_A.symm a := fun _ => Fin.ext (by dsimp; omega)
  rw [hx_eq _, ha_eq _]; push_cast; rfl

private lemma exists_optimal_prior_le_V_b (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s)
    {P : Word T.X b.1 → ℝ} (hP : IsProbDist P)
    (hP_sup : sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
      IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } = V_b T b s)
    (l : Word T.X b.1 → ℝ) (hl : IsUpperVector T b l) :
    ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) ≤ V_b T b s := by
  rw [← hP_sup]
  have hbdd : BddAbove { w : ℝ | ∃ l' : Word T.X b.1 → ℝ,
      IsUpperVector T b l' ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l' u) } := by
    refine ⟨1, fun w hw => ?_⟩
    rcases hw with ⟨l', hl', rfl⟩
    calc ∑ u, P u * (2 : ℝ) ^ (-s * l' u)
        ≤ ∑ u, P u * 1 := Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl'.1 u))) (hP.1 u)
      _ = 1 := by simp only [mul_one, hP.2]
  exact le_csSup hbdd ⟨l, hl, rfl⟩

private lemma metricPadding_R2_le {L H : ℚ} (hL0 : 0 < L) (hLH : L < H) (hH1 : H ≤ 1)
    (N : ℕ+) (T : MetricLossTable)
    (hTX : T.X = 100 * N.1 + 3) (hTQ : T.Q = 30) (hTA : T.A = 100 * N.1 + 3)
    (hcT : ∀ x q a, T.c x q a = metricPadCost L H N.1 N.2
      (Fin.cast hTX x) (Fin.cast hTQ q) (Fin.cast hTA a))
    (D : ℚ) (hD_eq : (D : ℝ) = (L : ℝ) + ((H - L : ℚ) : ℝ) * ((1 / 3 : ℚ) : ℝ)) :
    R_b T.toLossTable 2 D ≤ R_b table100 2 (1 / 3) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hL0
  have hHL_pos : (0 : ℝ) < ((H - L : ℚ) : ℝ) := Rat.cast_pos.mpr (sub_pos.mpr hLH)
  have h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
  refine csSup_le (R_b_set_nonempty T.toLossTable 2 D) ?_; rintro _ ⟨u, hu, rfl⟩
  let s : ℝ := ((H - L : ℚ) : ℝ) * u; have hs : 0 ≤ s := mul_nonneg hHL_pos.le hu
  let proj : Fin T.X → Fin table100.X := fun w =>
    if hw : w.1 < 100 * N.1 then
      Fin.cast table100_X.symm
        ⟨w.1 / N.1, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hw (Nat.mul_comm 100 N.1))⟩
    else Fin.cast table100_X.symm 0
  have hfib : ∀ f : Word T.X (2 : ℕ+).1 → ℝ,
      (∑ v : Word table100.X (2 : ℕ+).1,
        ∑ w ∈ Finset.univ.filter (fun w : Word T.X (2 : ℕ+).1 =>
          (fun i => proj (w i)) = v), f w) = ∑ w, f w := fun f =>
    calc _ = ∑ v, ∑ w, if (fun i => proj (w i)) = v then f w else 0 :=
          Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
      _ = ∑ w, ∑ v, if (fun i => proj (w i)) = v then f w else 0 := Finset.sum_comm
      _ = ∑ w, f w := Finset.sum_congr rfl fun w _ => by simp
  have hV2_lb : (2 : ℝ) ^ (-(2 * u * (L : ℝ))) * V_b table100 2 s ≤ V_b T.toLossTable 2 u := by
    refine le_csInf (outer_Vb_nonempty' T.toLossTable 2 u) ?_; rintro _ ⟨Pplus, hPplus, rfl⟩
    let P : Word table100.X (2 : ℕ+).1 → ℝ := fun v =>
      ∑ w ∈ Finset.univ.filter (fun w : Word T.X (2 : ℕ+).1 =>
        (fun i => proj (w i)) = v), Pplus w
    have hP_prob : IsProbDist P := ⟨fun v => Finset.sum_nonneg fun w _ => hPplus.1 w, by
      dsimp [P]; rw [hfib Pplus]; exact hPplus.2⟩
    have hV_le_P : V_b table100 2 s ≤ sSup { r : ℝ | ∃ l : Word table100.X (2 : ℕ+).1 → ℝ,
        IsUpperVector table100 2 l ∧ r = ∑ v, P v * (2 : ℝ) ^ (-s * l v) } :=
      csInf_le (outer_Vb_bddBelow' table100 2 hs) ⟨P, hP_prob, rfl⟩
    have hpos_f : 0 < (2 : ℝ) ^ (-(2 * u * (L : ℝ))) := by positivity
    have hS_le : sSup { r : ℝ | ∃ l : Word table100.X (2 : ℕ+).1 → ℝ,
          IsUpperVector table100 2 l ∧ r = ∑ v, P v * (2 : ℝ) ^ (-s * l v) } ≤
        sSup { r : ℝ | ∃ l : Word T.X (2 : ℕ+).1 → ℝ, IsUpperVector T.toLossTable 2 l ∧
          r = ∑ w, Pplus w * (2 : ℝ) ^ (-u * l w) } / (2 : ℝ) ^ (-(2 * u * (L : ℝ))) := by
      refine csSup_le ⟨_, fun _ => 2, by
        rw [show (2 : ℝ) = ((2 : ℕ+).1 : ℝ) by simp [ch05_pnat_two_val]]
        exact const_upperVector table100 2, rfl⟩ ?_
      intro b hb; rcases hb with ⟨l, hl, hb⟩; rw [hb]
      refine (le_div_iff₀' hpos_f).mpr ?_
      obtain ⟨hl0, hl2, dec, hdec⟩ := (upperVector_duality table100 2 l).mp hl
      let lplus : Word T.X (2 : ℕ+).1 → ℝ := fun w =>
        2 * (L : ℝ) + ((H - L : ℚ) : ℝ) * l (fun i => proj (w i))
      let liftS : Simplex table100.A table100.hA → Simplex T.A T.hA := fun σ =>
        ⟨fun a => if ha : 100 * N.1 ≤ a.1 then
            σ.probs (Fin.cast table100_A.symm ⟨a.1 - 100 * N.1, by have := a.2; omega⟩)
          else 0,
        fun a => by split_ifs <;> [exact σ.nonneg _; exact le_rfl], by
          rw [sum_tail_eq N.1 hTA _ fun a ha => by
            simp [show ¬ 100 * N.1 ≤ a.1 by omega]]
          have hge : ∀ b : Fin 3,
              100 * N.1 ≤ (Fin.cast hTA.symm ⟨100 * N.1 + b.1, by have := b.2; omega⟩).1 :=
            fun b => by dsimp; omega
          rw [← σ.sum_one, sum_t100_A_cast]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with hh
          · congr 1; ext; simp
          · exact absurd (hge b) hh⟩
      have hlplus_uv : IsUpperVector T.toLossTable 2 lplus := by
        have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by rw [ch05_pnat_two_val, Nat.cast_two]
        let q100 : Word T.Q (2 : ℕ+).1 → Word table100.Q (2 : ℕ+).1 := fun q i =>
          Fin.cast table100_Q.symm (Fin.cast hTQ (q i))
        refine (upperVector_duality T.toLossTable 2 lplus).mpr
          ⟨fun w => by dsimp [lplus]; nlinarith [hl0 (fun i => proj (w i)), hL_pos],
          fun w => by
            have h2H : (H : ℝ) ≤ 1 := by exact_mod_cast hH1
            have hl2' := hl2 (fun i => proj (w i)); rw [h2_eq] at hl2'
            have : 2 * (L : ℝ) + ((H - L : ℚ) : ℝ) * l (fun i => proj (w i)) ≤
                2 * (L : ℝ) + ((H - L : ℚ) : ℝ) * 2 := by nlinarith [hl2']
            dsimp [lplus]; rw [h2_eq]; push_cast at this ⊢; linarith,
          fun q pos => liftS (dec (q100 q) pos), fun w q => ?_⟩
        have hpos_le : ∀ pos : Fin (2 : ℕ+).1, ∑ a : Fin T.A, (liftS (dec (q100 q) pos)).probs a *
            (T.c (w pos) (q pos) a : ℝ) ≤ (L : ℝ) + ((H - L : ℚ) : ℝ) * ∑ b : Fin table100.A,
              (dec (q100 q) pos).probs b *
                (table100.c (proj (w pos)) (q100 q pos) b : ℝ) := fun pos => by
          rw [sum_tail_eq N.1 hTA _ fun a ha => by
            simp [liftS, show ¬ 100 * N.1 ≤ a.1 by omega]]
          rw [sum_t100_A_cast]
          have hterm_le : ∀ b : Fin 3,
              (liftS (dec (q100 q) pos)).probs
                (Fin.cast hTA.symm ⟨100 * N.1 + b.1, by have := b.2; omega⟩) *
                (T.c (w pos) (q pos)
                  (Fin.cast hTA.symm ⟨100 * N.1 + b.1, by have := b.2; omega⟩) : ℝ) ≤
              (dec (q100 q) pos).probs (Fin.cast table100_A.symm b) *
                ((L : ℝ) + ((H - L : ℚ) : ℝ) *
                  (table100.c (proj (w pos)) (q100 q pos) (Fin.cast table100_A.symm b) : ℝ)) :=
              fun b => by
            have hge :
                100 * N.1 ≤ (Fin.cast hTA.symm ⟨100 * N.1 + b.1, by have := b.2; omega⟩).1 := by
              dsimp; omega
            dsimp [liftS]; split_ifs with hh
            swap; · exact absurd hge hh
            refine mul_le_mul (le_of_eq (by congr 1; ext; simp)) ?_
              (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1) ((dec (q100 q) pos).nonneg _)
            rw [hcT]
            exact metricPadCost_proj_le hL0 hLH N.1 N.2
              (Fin.cast hTX (w pos)) (Fin.cast hTQ (q pos)) b
          refine le_trans (Finset.sum_le_sum fun b _ => hterm_le b) (le_of_eq ?_)
          have hds := (dec (q100 q) pos).sum_one
          rw [sum_t100_A_cast, Fin.sum_univ_three] at hds
          have hL1 : (L : ℝ) = (L : ℝ) *
              ((dec (q100 q) pos).probs (Fin.cast table100_A.symm 0) +
               (dec (q100 q) pos).probs (Fin.cast table100_A.symm 1) +
               (dec (q100 q) pos).probs (Fin.cast table100_A.symm 2)) := by rw [hds, mul_one]
          calc ∑ b : Fin 3, (dec (q100 q) pos).probs (Fin.cast table100_A.symm b) *
                  ((L : ℝ) + ((H - L : ℚ) : ℝ) *
                    (table100.c (proj (w pos)) (q100 q pos) (Fin.cast table100_A.symm b) : ℝ))
              = (L : ℝ) * ((dec (q100 q) pos).probs (Fin.cast table100_A.symm 0) +
                  (dec (q100 q) pos).probs (Fin.cast table100_A.symm 1) +
                  (dec (q100 q) pos).probs (Fin.cast table100_A.symm 2)) +
                ((H - L : ℚ) : ℝ) * ((dec (q100 q) pos).probs (Fin.cast table100_A.symm 0) *
                    (table100.c (proj (w pos)) (q100 q pos) (Fin.cast table100_A.symm 0) : ℝ) +
                  (dec (q100 q) pos).probs (Fin.cast table100_A.symm 1) *
                    (table100.c (proj (w pos)) (q100 q pos) (Fin.cast table100_A.symm 1) : ℝ) +
                  (dec (q100 q) pos).probs (Fin.cast table100_A.symm 2) *
                    (table100.c (proj (w pos)) (q100 q pos)
                      (Fin.cast table100_A.symm 2) : ℝ)) := by
                rw [Fin.sum_univ_three]; ring
            _ = _ := by rw [← hL1, Fin.sum_univ_three]
        rw [ch05_fin_sum_pnat_two]; have hd := hdec (fun i => proj (w i)) (q100 q)
        rw [ch05_fin_sum_pnat_two] at hd
        have hmul_hd := mul_le_mul_of_nonneg_left hd hHL_pos.le
        have := add_le_add (hpos_le 0) (hpos_le 1); dsimp [lplus]; linarith [this, hmul_hd]
      have heq_sum : (2 : ℝ) ^ (-(2 * u * (L : ℝ))) * ∑ v, P v * (2 : ℝ) ^ (-s * l v) =
          ∑ w, Pplus w * (2 : ℝ) ^ (-u * lplus w) := by
        have hP_exp : ∑ v, P v * (2 : ℝ) ^ (-s * l v) =
            ∑ w, Pplus w * (2 : ℝ) ^ (-s * l (fun i => proj (w i))) := by
          dsimp [P]; simp_rw [Finset.sum_mul]
          have hcongr : (∑ v : Word table100.X (2 : ℕ+).1,
                ∑ w ∈ Finset.univ.filter (fun w : Word T.X (2 : ℕ+).1 =>
                  (fun i => proj (w i)) = v), Pplus w * (2 : ℝ) ^ (-s * l v)) =
              ∑ v : Word table100.X (2 : ℕ+).1,
                ∑ w ∈ Finset.univ.filter (fun w : Word T.X (2 : ℕ+).1 =>
                  (fun i => proj (w i)) = v),
                  Pplus w * (2 : ℝ) ^ (-s * l (fun i => proj (w i))) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w hw => by
              rw [(Finset.mem_filter.mp hw).2]
          exact hcongr.trans (hfib fun w => Pplus w * (2 : ℝ) ^ (-s * l (fun i => proj (w i))))
        rw [hP_exp, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        have hpow_w : (2 : ℝ) ^ (-u * lplus w) = (2 : ℝ) ^ (-(2 * u * (L : ℝ))) *
            (2 : ℝ) ^ (-s * l (fun i => proj (w i))) := by
          have hexp : -u * lplus w = -(2 * u * (L : ℝ)) + -s * l (fun i => proj (w i)) := by
            dsimp [lplus, s]; ring
          rw [hexp, Real.rpow_add (by norm_num)]
        rw [hpow_w]; ring
      rw [heq_sum]
      exact le_csSup (inner_Vb_bddAbove T.toLossTable 2 hu hPplus) ⟨lplus, hlplus_uv, rfl⟩
    exact le_trans (mul_le_mul_of_nonneg_left hV_le_P hpos_f.le) ((le_div_iff₀' hpos_f).mp hS_le)
  have hC2_le : C_b T.toLossTable 2 u ≤ 2 * u * (L : ℝ) + C_b table100 2 s := by
    unfold C_b; have hV2_pos := V_b_pos table100 2 hs
    have hlog := log2_le_log2 (mul_pos (by positivity) hV2_pos) hV2_lb
    rw [log2_mul_add (by positivity) hV2_pos, log2_two_rpow] at hlog; linarith
  have hobj : C_b T.toLossTable 2 u - u * ((2 : ℕ+) : ℕ) * (D : ℝ) ≤
      C_b table100 2 s - s * ((2 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ) := by
    rw [ch05_pnat_two_coe]
    have hobj_eq : u * 2 * (D : ℝ) =
        2 * u * (L : ℝ) + ((H - L : ℚ) : ℝ) * u * 2 * ((1 / 3 : ℚ) : ℝ) := by
      rw [hD_eq]; ring
    dsimp [s]; linarith [hC2_le, hobj_eq]
  exact le_trans hobj (le_csSup (R_b_set_bddAbove table100 2 h13) ⟨s, hs, rfl⟩)

private noncomputable def metricPad_Bad (N M : ℕ+) (T : MetricLossTable)
    (hTA : T.A = 100 * N.1 + 3) (μq : Fin 30 → Simplex T.A T.hA) : Finset (Fin N.1) :=
  Finset.univ.filter fun i =>
    ∃ q : Fin 30, 1 / (M : ℝ) <
      ∑ x : Fin 100, (μq q).probs (Fin.cast hTA.symm (padLive N.1 N.2 x i))

private lemma metricPad_bad_card (N M : ℕ+) (T : MetricLossTable)
    (hTA : T.A = 100 * N.1 + 3) (μq : Fin 30 → Simplex T.A T.hA) :
    ((metricPad_Bad N M T hTA μq).card : ℝ) ≤ 30 * (M : ℝ) := by
  have hsum_bad : ((metricPad_Bad N M T hTA μq).card : ℝ) * (1 / (M : ℝ)) ≤
      ∑ i : Fin N.1, ∑ q : Fin 30, ∑ x : Fin 100,
        (μq q).probs (Fin.cast hTA.symm (padLive N.1 N.2 x i)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact le_trans (Finset.sum_le_sum fun i hi => by
      obtain ⟨q0, hq0⟩ := (Finset.mem_filter.mp hi).2
      exact le_trans hq0.le (Finset.single_le_sum
        (f := fun q => ∑ x : Fin 100, (μq q).probs (Fin.cast hTA.symm (padLive N.1 N.2 x i)))
        (fun q _ => Finset.sum_nonneg fun x _ => (μq q).nonneg _) (Finset.mem_univ q0)))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (μq _).nonneg _)
  have hsum_le30 : (∑ i : Fin N.1, ∑ q : Fin 30, ∑ x : Fin 100,
      (μq q).probs (Fin.cast hTA.symm (padLive N.1 N.2 x i))) ≤ 30 := by
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun q _ => ?_) (by norm_num)
    rw [Finset.sum_comm, ← Fintype.sum_prod_type',
      ← Finset.sum_image (f := (μq q).probs)
        (fun _ _ _ _ h => padLive_inj N.2 (Fin.ext (by exact congrArg Fin.val h)))]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => (μq q).nonneg _) (le_of_eq (μq q).sum_one)
  rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr M.2)] at hsum_bad
  have hM_nn : (0 : ℝ) ≤ ((M : ℕ) : ℝ) := Nat.cast_nonneg (M : ℕ)
  linarith [mul_le_mul_of_nonneg_right hsum_le30 hM_nn]

private noncomputable def metricPad_projA (N : ℕ+) (T : MetricLossTable)
    (hTA : T.A = 100 * N.1 + 3) (μq : Fin 30 → Simplex T.A T.hA)
    (q : Fin table100.Q) : Simplex table100.A table100.hA :=
  ⟨fun a => if a.1 = 0 then
      (μq (Fin.cast table100_Q q)).probs (Fin.cast hTA.symm (padAux N.1 0)) +
      ∑ u ∈ Finset.univ.filter (fun u : Fin T.A => u.1 < 100 * N.1),
        (μq (Fin.cast table100_Q q)).probs u
    else (μq (Fin.cast table100_Q q)).probs
      (Fin.cast hTA.symm (padAux N.1 ⟨a.1, by rw [← table100_A]; exact a.2⟩)),
  fun a => by
    split_ifs <;> [exact add_nonneg ((μq _).nonneg _)
      (Finset.sum_nonneg fun _ _ => (μq _).nonneg _); exact (μq _).nonneg _],
  by
    let mq := μq (Fin.cast table100_Q q); rw [sum_t100_A_cast, Fin.sum_univ_three]
    have haux_b := (sum_padAux_eq N.1 hTA (fun u => mq.probs u)).symm
    have hsum_all := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : Fin T.A => u.1 < 100 * N.1) (fun u => mq.probs u)
    rw [mq.sum_one] at hsum_all
    have h0 : (Fin.cast table100_A.symm (0 : Fin 3)).1 = 0 ↔ True := iff_true_intro rfl
    have h1 : (Fin.cast table100_A.symm (1 : Fin 3)).1 = 0 ↔ False := by simp
    have h2 : (Fin.cast table100_A.symm (2 : Fin 3)).1 = 0 ↔ False := by simp
    have ha1 : (⟨(Fin.cast table100_A.symm (1 : Fin 3)).1,
        Nat.lt_of_lt_of_eq (Fin.cast table100_A.symm 1).2 table100_A⟩ : Fin 3) = 1 := by ext; simp
    have ha2 : (⟨(Fin.cast table100_A.symm (2 : Fin 3)).1,
        Nat.lt_of_lt_of_eq (Fin.cast table100_A.symm 2).2 table100_A⟩ : Fin 3) = 2 := by ext; simp
    simp only [h0, h1, h2, ↓reduceIte, ha1, ha2]
    rw [Fin.sum_univ_three] at haux_b; linarith⟩

private noncomputable def metricPad_lrho (N : ℕ+) (T : MetricLossTable)
    (hTA : T.A = 100 * N.1 + 3) (μq : Fin 30 → Simplex T.A T.hA) :
    Word table100.X (1 : ℕ+).1 → ℝ := fun w =>
  Finset.univ.sup' (fin_univ_nonempty table100.hQ) fun q : Fin table100.Q =>
    ∑ a : Fin table100.A, (metricPad_projA N T hTA μq q).probs a * (table100.c (w 0) q a : ℝ)

private lemma metricPad_lrho_uv (N : ℕ+) (T : MetricLossTable)
    (hTA : T.A = 100 * N.1 + 3) (μq : Fin 30 → Simplex T.A T.hA) :
    IsUpperVector table100 1 (metricPad_lrho N T hTA μq) :=
  (upperVector_duality table100 1 (metricPad_lrho N T hTA μq)).mpr
    ⟨fun _ => Finset.le_sup'_of_le _ (Finset.mem_univ (Fin.cast table100_Q.symm 0))
      (Finset.sum_nonneg fun a _ => mul_nonneg
        ((metricPad_projA N T hTA μq (Fin.cast table100_Q.symm 0)).nonneg a)
        (Rat.cast_nonneg.mpr (table100.h_bounds _ _ _).1)),
    fun w => Finset.sup'_le (fin_univ_nonempty table100.hQ) _ fun q _ =>
      le_trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast (table100.h_bounds (w 0) q a).2 :
          (table100.c (w 0) q a : ℝ) ≤ 1) ((metricPad_projA N T hTA μq q).nonneg a))
        (le_of_eq (by
          simp only [mul_one]
          rw [(metricPad_projA N T hTA μq q).sum_one, ch05_pnat_one_val, Nat.cast_one])),
    fun q _ => metricPad_projA N T hTA μq (q 0), fun w q => by
      rw [ch05_fin_sum_pnat_one]; dsimp only [metricPad_lrho]
      exact Finset.le_sup' (f := fun q' : Fin table100.Q => ∑ a : Fin table100.A,
          (metricPad_projA N T hTA μq q').probs a * (table100.c (w 0) q' a : ℝ))
        (Finset.mem_univ (q 0))⟩

private lemma metricPad_good_lb {L H : ℚ} (hL0 : 0 < L) (hLH : L < H)
    (M N : ℕ+) (T : MetricLossTable)
    (hTX : T.X = 100 * N.1 + 3) (hTQ : T.Q = 30) (hTA : T.A = 100 * N.1 + 3)
    (hcT : ∀ x q a, T.c x q a = metricPadCost L H N.1 N.2
      (Fin.cast hTX x) (Fin.cast hTQ q) (Fin.cast hTA a))
    (decplus : JDecoder T.toLossTable 1) (lplus : Word T.X (1 : ℕ+).1 → ℝ)
    (hdecplus : ∀ (w : Word T.X (1 : ℕ+).1) (q : Word T.Q (1 : ℕ+).1),
      (∑ i : Fin (1 : ℕ+).1, ∑ a : Fin T.A,
        (decplus q i).probs a * (T.c (w i) (q i) a : ℝ)) ≤ lplus w)
    (μq : Fin 30 → Simplex T.A T.hA)
    (hμq : ∀ q, μq q = decplus (fun _ => Fin.cast hTQ.symm q) 0) :
    ∀ (i : Fin N.1), i ∉ metricPad_Bad N M T hTA μq → ∀ (x : Fin 100),
      (L : ℝ) + ((H - L : ℚ) : ℝ) *
          metricPad_lrho N T hTA μq (fun _ => Fin.cast table100_X.symm x) -
          (H : ℝ) / (M : ℝ) ≤
        lplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i)) := fun i hi x => by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Rat.cast_pos.mpr (lt_trans hL0 hLH)
  have hHL_pos : (0 : ℝ) < ((H - L : ℚ) : ℝ) := Rat.cast_pos.mpr (sub_pos.mpr hLH)
  obtain ⟨qMax, _, hqMax⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty table100.hQ)
    fun q : Fin table100.Q => ∑ a : Fin table100.A, (metricPad_projA N T hTA μq q).probs a *
      (table100.c (Fin.cast table100_X.symm x) q a : ℝ)
  let qMax30 : Fin 30 := Fin.cast table100_Q qMax
  let qMaxT : Fin T.Q := Fin.cast hTQ.symm qMax30
  have hq_le : ∑ u : Fin T.A, (μq qMax30).probs u *
      (T.c (Fin.cast hTX.symm (padLive N.1 N.2 x i)) qMaxT u : ℝ) ≤
      lplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i)) := by
    have h1 := hdecplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i)) (fun _ => qMaxT)
    rw [ch05_fin_sum_pnat_one] at h1
    rw [hμq qMax30]
    exact h1
  have hi_mass : ∑ x' : Fin 100,
      (μq qMax30).probs (Fin.cast hTA.symm (padLive N.1 N.2 x' i)) ≤ 1 / (M : ℝ) := by
    by_contra hgt
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, qMax30, lt_of_not_ge hgt⟩)
  let c0 : ℝ := (L : ℝ) + ((H - L : ℚ) : ℝ) *
    (table100.c (Fin.cast table100_X.symm x) qMax (Fin.cast table100_A.symm 0) : ℝ)
  have hc0_leH : c0 ≤ (H : ℝ) := by
    have hc := (table100.h_bounds (Fin.cast table100_X.symm x) qMax
      (Fin.cast table100_A.symm 0)).2
    have hcR : (table100.c (Fin.cast table100_X.symm x) qMax
        (Fin.cast table100_A.symm 0) : ℝ) ≤ 1 := by exact_mod_cast hc
    dsimp [c0]; push_cast
    nlinarith [hcR, show (0 : ℝ) < (H : ℝ) - (L : ℝ) by simpa using hHL_pos]
  have hlive_sum : ∑ u ∈ Finset.univ.filter (fun u : Fin T.A => u.1 < 100 * N.1),
      (μq qMax30).probs u * c0 ≤
      (∑ u ∈ Finset.univ.filter (fun u : Fin T.A => u.1 < 100 * N.1),
        (μq qMax30).probs u *
          (T.c (Fin.cast hTX.symm (padLive N.1 N.2 x i)) qMaxT u : ℝ)) +
      (H : ℝ) / (M : ℝ) := by
    have hs : (∑ u ∈ Finset.univ.filter (fun u : Fin T.A => u.1 < 100 * N.1),
        (μq qMax30).probs u * c0) ≤
        ∑ u ∈ Finset.univ.filter (fun u : Fin T.A => u.1 < 100 * N.1),
          ((μq qMax30).probs u *
            (T.c (Fin.cast hTX.symm (padLive N.1 N.2 x i)) qMaxT u : ℝ) +
            (if u.1 % N.1 = i.1 then (μq qMax30).probs u else 0) * (H : ℝ)) :=
      Finset.sum_le_sum fun u hu => by
      have hu_lt := (Finset.mem_filter.mp hu).2; have hp_nn := (μq qMax30).nonneg u
      by_cases hmod : u.1 % N.1 = i.1
      · simp only [hmod, ↓reduceIte]
        nlinarith [Rat.cast_nonneg.mpr
          (T.h_bounds (Fin.cast hTX.symm (padLive N.1 N.2 x i)) qMaxT u).1]
      · simp only [hmod, ↓reduceIte, zero_mul, add_zero]
        have hne : Fin.cast hTX (Fin.cast hTX.symm (padLive N.1 N.2 x i)) ≠
            Fin.cast hTA u := fun h => hmod (by
          have hv := congrArg Fin.val h; dsimp [padLive] at hv
          rw [← hv]; simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2])
        have hT_eq : (T.c (Fin.cast hTX.symm (padLive N.1 N.2 x i)) qMaxT u : ℝ) =
            (H : ℝ) := by
          rw [hcT]; dsimp [metricPadCost]
          have hlt1 : (Fin.cast hTX (Fin.cast hTX.symm (padLive N.1 N.2 x i))).1 <
              100 * N.1 := by dsimp [padLive]; have := x.2; have := i.2; nlinarith
          have hlt2 : (Fin.cast hTA u).1 < 100 * N.1 := hu_lt
          split_ifs with h1 h2 h3
          · exact absurd h3 hne
          · rfl
          · exact absurd hlt2 h2
          · exact absurd hlt1 h1
        rw [hT_eq]; exact mul_le_mul_of_nonneg_left hc0_leH hp_nn
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter] at hs
    have hbij : ∑ u ∈ (Finset.univ.filter (fun u : Fin T.A => u.1 < 100 * N.1)).filter
        (fun u : Fin T.A => u.1 % N.1 = i.1), (μq qMax30).probs u =
        ∑ x' : Fin 100, (μq qMax30).probs (Fin.cast hTA.symm (padLive N.1 N.2 x' i)) :=
      Finset.sum_bij (fun u hu => ⟨u.1 / N.1, Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
            (Nat.mul_comm 100 N.1))⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this
          rw [← Nat.div_add_mod a.1 N.1, ← Nat.div_add_mod b.1 N.1,
            (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, this]))
        (fun x' _ => ⟨Fin.cast hTA.symm (padLive N.1 N.2 x' i), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [padLive]; have := x'.2; have := i.2; nlinarith⟩, by
            dsimp [padLive]; simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]⟩,
          Fin.ext (by
            dsimp [padLive]
            rw [mul_comm x'.1 N.1, Nat.mul_add_div N.2, Nat.div_eq_of_lt i.2, add_zero])⟩)
        fun u hu => congrArg (μq qMax30).probs (Fin.ext (by
          dsimp [padLive]; rw [← (Finset.mem_filter.mp hu).2, Nat.mul_comm, Nat.div_add_mod]))
    have hH_mul : (∑ x' : Fin 100,
        (μq qMax30).probs (Fin.cast hTA.symm (padLive N.1 N.2 x' i))) * (H : ℝ) ≤
        (H : ℝ) / (M : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hi_mass hH_pos.le) (le_of_eq (by ring))
    rw [Finset.sum_mul] at hs
    linarith [hs, hbij, hH_mul]
  have haux_eq : ∑ u ∈ Finset.univ.filter (fun u : Fin T.A => ¬ u.1 < 100 * N.1),
      (μq qMax30).probs u *
        (T.c (Fin.cast hTX.symm (padLive N.1 N.2 x i)) qMaxT u : ℝ) =
      ∑ a : Fin 3, (μq qMax30).probs (Fin.cast hTA.symm (padAux N.1 a)) *
        ((L : ℝ) + ((H - L : ℚ) : ℝ) *
          (table100.c (Fin.cast table100_X.symm x) qMax (Fin.cast table100_A.symm a) : ℝ)) := by
    rw [sum_padAux_eq N.1 hTA]; refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; rw [hcT]
    have hfx : Fin.cast hTX (Fin.cast hTX.symm (padLive N.1 N.2 x i)) = padLive N.1 N.2 x i :=
      Fin.ext rfl
    have hfa : Fin.cast hTA (Fin.cast hTA.symm (padAux N.1 a)) = padAux N.1 a := Fin.ext rfl
    rw [hfx, hfa]
    exact metricPadCost_padAux_eq L H N.1 N.2 x i (Fin.cast hTQ qMaxT) a
  have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin T.A => u.1 < 100 * N.1)
    (fun u => (μq qMax30).probs u *
      (T.c (Fin.cast hTX.symm (padLive N.1 N.2 x i)) qMaxT u : ℝ))
  have hproj_sum : (L : ℝ) + ((H - L : ℚ) : ℝ) *
      ∑ a : Fin table100.A, (metricPad_projA N T hTA μq qMax).probs a *
        (table100.c (Fin.cast table100_X.symm x) qMax a : ℝ) =
      (∑ u ∈ Finset.univ.filter (fun u : Fin T.A => u.1 < 100 * N.1),
        (μq qMax30).probs u) * c0 +
      ∑ a : Fin 3, (μq qMax30).probs (Fin.cast hTA.symm (padAux N.1 a)) *
        ((L : ℝ) + ((H - L : ℚ) : ℝ) *
          (table100.c (Fin.cast table100_X.symm x) qMax (Fin.cast table100_A.symm a) : ℝ)) := by
    rw [sum_t100_A_cast, Fin.sum_univ_three]; dsimp [metricPad_projA]
    have hc0d : c0 = (L : ℝ) + ((H - L : ℚ) : ℝ) *
        (table100.c (Fin.cast table100_X.symm x) qMax (Fin.cast table100_A.symm 0) : ℝ) := rfl
    have hsum_one := (μq qMax30).sum_one
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : Fin T.A => u.1 < 100 * N.1) (fun u => (μq qMax30).probs u)
    have hS : (∑ u ∈ Finset.univ.filter (fun u : Fin T.A => u.1 < 100 * N.1),
        (μq qMax30).probs u) + ∑ a : Fin 3,
        (μq qMax30).probs (Fin.cast hTA.symm (padAux N.1 a)) = 1 := by
      rw [← sum_padAux_eq N.1 hTA, hsplit, hsum_one]
    rw [Fin.sum_univ_three] at hS
    have hqMax_eq : Fin.cast table100_Q qMax = qMax30 := rfl
    simp only [hqMax_eq]; rw [hc0d, Fin.sum_univ_three]
    conv_lhs => rw [show (L : ℝ) = (L : ℝ) * 1 by ring, ← hS]
    ring
  change metricPad_lrho N T hTA μq (fun _ => Fin.cast table100_X.symm x) = _ at hqMax
  rw [hqMax]; rw [← Finset.sum_mul] at hlive_sum
  linarith [hq_le, htot, hlive_sum, haux_eq, hproj_sum]

private lemma metricPadding_V1_ub {L H : ℚ} (hL0 : 0 < L) (hLH : L < H)
    (s1 gap u1 : ℝ) (hu1_def : u1 = s1 / ((H - L : ℚ) : ℝ)) (hs1_nn : 0 ≤ s1)
    (M N : ℕ+) (hM_eps : u1 * (H : ℝ) / (M : ℝ) < gap / 3)
    (T : MetricLossTable) (hTX : T.X = 100 * N.1 + 3) (hTQ : T.Q = 30)
    (hTA : T.A = 100 * N.1 + 3)
    (hcT : ∀ x q a, T.c x q a = metricPadCost L H N.1 N.2
      (Fin.cast hTX x) (Fin.cast hTQ q) (Fin.cast hTA a)) :
    V_b T.toLossTable 1 u1 ≤
      ((2 : ℝ) ^ (-u1 * (L : ℝ)) * V_b table100 1 s1) * (2 : ℝ) ^ (gap / 3) +
        30 * (M : ℝ) / (N : ℝ) := by
  have hHL_pos : (0 : ℝ) < ((H - L : ℚ) : ℝ) := Rat.cast_pos.mpr (sub_pos.mpr hLH)
  have hu1_nn : 0 ≤ u1 := by rw [hu1_def]; exact div_nonneg hs1_nn hHL_pos.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr M.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.2
  let base_term : ℝ := (2 : ℝ) ^ (-u1 * (L : ℝ)) * V_b table100 1 s1
  obtain ⟨Popt, hPopt, hPopt_sup⟩ := exists_optimal_prior_V_b table100 1 hs1_nn
  let eW100 : Fin 100 ≃ Word table100.X (1 : ℕ+).1 :=
    { toFun := fun x _ => Fin.cast table100_X.symm x
      invFun := fun w => Fin.cast table100_X (w 0)
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun w => funext fun t => by
        rw [word_pnat1_eq0 w t]; exact Fin.ext rfl }
  let Pplus : Word T.X (1 : ℕ+).1 → ℝ := fun w =>
    if h : (w 0).1 < 100 * N.1 then
      Popt (fun _ => Fin.cast table100_X.symm ⟨(w 0).1 / N.1,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm 100 N.1))⟩) / (N.1 : ℝ)
    else 0
  have hPopt_sum : ∑ x : Fin 100, Popt (fun _ => Fin.cast table100_X.symm x) = 1 :=
    (Fintype.sum_equiv eW100 _ Popt fun _ => rfl).trans hPopt.2
  have hPplus_sum : ∑ w : Word T.X (1 : ℕ+).1, Pplus w * 1 = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Word T.X (1 : ℕ+).1 =>
      (w 0).1 < 100 * N.1), add_comm,
      Finset.sum_eq_zero (fun w hw => by
        dsimp only [Pplus]
        rw [dite_eq_right_of_eq_false (eq_false (Finset.mem_filter.mp hw).2), zero_mul]),
      zero_add]
    rw [sum_padLive_eq N.1 hTX N.2, Fintype.sum_prod_type]
    have hterm : ∀ i : Fin N.1, ∀ x : Fin 100,
        Pplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i)) * 1 =
          Popt (fun _ => Fin.cast table100_X.symm x) / (N.1 : ℝ) := fun i x => by
      have hlt : (Fin.cast hTX.symm (padLive N.1 N.2 x i)).1 < 100 * N.1 := by
        dsimp [padLive]; have := x.2; have := i.2; nlinarith
      dsimp [Pplus]; split_ifs with hlt'
      swap; · exact absurd hlt hlt'
      rw [mul_one]
      exact congrArg (fun z => Popt (fun _ => z) / (N.1 : ℝ)) (Fin.ext (by
        dsimp [padLive]
        rw [mul_comm x.1 N.1, Nat.mul_add_div N.2, Nat.div_eq_of_lt i.2, add_zero]))
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun x _ =>
      mul_div_cancel₀ (Popt (fun _ => Fin.cast table100_X.symm x)) hN_pos.ne']
    exact hPopt_sum
  have hPplus_prob : IsProbDist Pplus := ⟨fun w => by
    dsimp [Pplus]; split_ifs <;> [exact div_nonneg (hPopt.1 _) hN_pos.le; exact le_rfl],
    by simpa using hPplus_sum⟩
  refine le_trans (csInf_le (outer_Vb_bddBelow' T.toLossTable 1 hu1_nn)
    ⟨Pplus, hPplus_prob, rfl⟩) ?_
  refine csSup_le ⟨_, fun _ => 1, by
    rw [show (1 : ℝ) = ((1 : ℕ+).1 : ℝ) by simp [ch05_pnat_one_val]]
    exact const_upperVector T.toLossTable 1, rfl⟩ ?_
  intro b hb; rcases hb with ⟨lplus, hlplus, hb⟩; rw [hb]
  obtain ⟨hl0, _, decplus, hdecplus⟩ := (upperVector_duality T.toLossTable 1 lplus).mp hlplus
  let μq : Fin 30 → Simplex T.A T.hA := fun q => decplus (fun _ => Fin.cast hTQ.symm q) 0
  have hBad_card := metricPad_bad_card N M T hTA μq
  have hlrho_uv := metricPad_lrho_uv N T hTA μq
  have hgood_lb := metricPad_good_lb hL0 hLH M N T hTX hTQ hTA hcT decplus lplus hdecplus μq
    (fun _ => rfl)
  have hsum_split : ∑ w : Word T.X (1 : ℕ+).1, Pplus w * (2 : ℝ) ^ (-u1 * lplus w) =
      ∑ i : Fin N.1, ∑ x : Fin 100, (Popt (fun _ => Fin.cast table100_X.symm x) / (N.1 : ℝ)) *
        (2 : ℝ) ^ (-u1 * lplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Word T.X (1 : ℕ+).1 =>
      (w 0).1 < 100 * N.1), add_comm,
      Finset.sum_eq_zero (fun w hw => by
        dsimp only [Pplus]
        rw [dite_eq_right_of_eq_false (eq_false (Finset.mem_filter.mp hw).2), zero_mul]),
      zero_add]
    rw [sum_padLive_eq N.1 hTX N.2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    have hlt : (Fin.cast hTX.symm (padLive N.1 N.2 x i)).1 < 100 * N.1 := by
      dsimp [padLive]; have := x.2; have := i.2; nlinarith
    dsimp [Pplus]; split_ifs with hlt'
    swap; · exact absurd hlt hlt'
    exact congrArg (fun z => Popt (fun _ => z) / (N.1 : ℝ) *
        (2 : ℝ) ^ (-u1 * lplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i))))
      (Fin.ext (by dsimp [padLive]; rw [mul_comm x.1 N.1, Nat.mul_add_div N.2,
        Nat.div_eq_of_lt i.2, add_zero]))
  rw [hsum_split, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin N.1 => i ∈ metricPad_Bad N M T hTA μq)]
  have hbad_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin N.1 => i ∈ metricPad_Bad N M T hTA μq),
      ∑ x : Fin 100, (Popt (fun _ => Fin.cast table100_X.symm x) / (N.1 : ℝ)) *
        (2 : ℝ) ^ (-u1 * lplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i))) ≤
      30 * (M : ℝ) / (N : ℝ) := by
    have hterm_i : ∀ i : Fin N.1, ∑ x : Fin 100,
        (Popt (fun _ => Fin.cast table100_X.symm x) / (N.1 : ℝ)) *
          (2 : ℝ) ^ (-u1 * lplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i))) ≤
        1 / (N.1 : ℝ) := fun i =>
      le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu1_nn) (hl0 _)))
        (div_nonneg (hPopt.1 _) hN_pos.le))
        (le_of_eq (by simp only [mul_one, ← umt2_sum_div, hPopt_sum]))
    refine le_trans (Finset.sum_le_sum fun i _ => hterm_i i) ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hcard_le : ((Finset.univ.filter
        (fun i : Fin N.1 => i ∈ metricPad_Bad N M T hTA μq)).card : ℝ) ≤ 30 * (M : ℝ) := by
      simpa [Finset.filter_mem_eq_inter, Finset.univ_inter] using hBad_card
    exact div_le_div_of_nonneg_right hcard_le hN_pos.le
  have hgood_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin N.1 => ¬ i ∈ metricPad_Bad N M T hTA μq),
      ∑ x : Fin 100, (Popt (fun _ => Fin.cast table100_X.symm x) / (N.1 : ℝ)) *
        (2 : ℝ) ^ (-u1 * lplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i))) ≤
      base_term * (2 : ℝ) ^ (gap / 3) := by
    have hP_lrho : ∑ x : Fin 100, Popt (fun _ => Fin.cast table100_X.symm x) *
        (2 : ℝ) ^ (-s1 * metricPad_lrho N T hTA μq (fun _ => Fin.cast table100_X.symm x)) ≤
        V_b table100 1 s1 :=
      le_trans (le_of_eq (Fintype.sum_equiv eW100
        (fun x => Popt (fun _ => Fin.cast table100_X.symm x) *
          (2 : ℝ) ^ (-s1 * metricPad_lrho N T hTA μq (fun _ => Fin.cast table100_X.symm x)))
        (fun w => Popt w * (2 : ℝ) ^ (-s1 * metricPad_lrho N T hTA μq w))
        (fun _ => rfl)))
        (exists_optimal_prior_le_V_b table100 1 hs1_nn hPopt hPopt_sup _ hlrho_uv)
    have hterm_g : ∀ i ∈ Finset.univ.filter (fun i : Fin N.1 => ¬ i ∈ metricPad_Bad N M T hTA μq),
        ∑ x : Fin 100, (Popt (fun _ => Fin.cast table100_X.symm x) / (N.1 : ℝ)) *
          (2 : ℝ) ^ (-u1 * lplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i))) ≤
        (base_term * (2 : ℝ) ^ (gap / 3)) / (N.1 : ℝ) := fun i hi => by
      have hexp_le : ∀ x : Fin 100,
          (2 : ℝ) ^ (-u1 * lplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i))) ≤
          (2 : ℝ) ^ (-u1 * (L : ℝ) + u1 * (H : ℝ) / (M : ℝ)) *
            (2 : ℝ) ^ (-s1 * metricPad_lrho N T hTA μq (fun _ => Fin.cast table100_X.symm x)) :=
          fun x =>
        le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (mul_le_mul_of_nonpos_left (hgood_lb i (Finset.mem_filter.mp hi).2 x)
            (neg_nonpos.mpr hu1_nn)))
          (le_of_eq <| by
            rw [← Real.rpow_add (by norm_num)]; congr 1; rw [hu1_def]
            field_simp [hHL_pos.ne', hM_pos.ne']; ring)
      have h1 : ∑ x : Fin 100, (Popt (fun _ => Fin.cast table100_X.symm x) / (N.1 : ℝ)) *
            (2 : ℝ) ^ (-u1 * lplus (fun _ => Fin.cast hTX.symm (padLive N.1 N.2 x i))) ≤
          (2 : ℝ) ^ (-u1 * (L : ℝ) + u1 * (H : ℝ) / (M : ℝ)) / (N.1 : ℝ) *
            ∑ x : Fin 100, Popt (fun _ => Fin.cast table100_X.symm x) *
              (2 : ℝ) ^ (-s1 *
                metricPad_lrho N T hTA μq (fun _ => Fin.cast table100_X.symm x)) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => ?_
        have hx := mul_le_mul_of_nonneg_left (hexp_le x) (div_nonneg (hPopt.1 _) hN_pos.le)
        exact le_trans hx (le_of_eq (by ring))
      have hpos_m : 0 ≤ (2 : ℝ) ^ (-u1 * (L : ℝ) + u1 * (H : ℝ) / (M : ℝ)) / (N.1 : ℝ) := by
        positivity
      have h2 := mul_le_mul_of_nonneg_left hP_lrho hpos_m
      have hV1_nn : 0 ≤ V_b table100 1 s1 := (V_b_pos table100 1 hs1_nn).le
      have h3 : (2 : ℝ) ^ (-u1 * (L : ℝ) + u1 * (H : ℝ) / (M : ℝ)) / (N.1 : ℝ) *
          V_b table100 1 s1 ≤ (base_term * (2 : ℝ) ^ (gap / 3)) / (N.1 : ℝ) := by
        rw [div_mul_eq_mul_div, show base_term * (2 : ℝ) ^ (gap / 3) =
          (2 : ℝ) ^ (-u1 * (L : ℝ)) * (2 : ℝ) ^ (gap / 3) * V_b table100 1 s1 by
            dsimp [base_term]; ring, ← Real.rpow_add (by norm_num), mul_div_right_comm]
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hV1_nn)
          hN_pos.le
        linarith [hM_eps]
      exact le_trans (le_trans h1 h2) h3
    refine le_trans (Finset.sum_le_sum hterm_g) (le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => div_nonneg (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hV1_nn)
        (Real.rpow_nonneg (by norm_num) _)) hN_pos.le)
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hN_pos.ne']
  linarith

private lemma metricPadding_R1_gt {L H : ℚ} (hL0 : 0 < L) (hLH : L < H)
    (s1 gap u1 : ℝ) (hu1_def : u1 = s1 / ((H - L : ℚ) : ℝ)) (hs1_nn : 0 ≤ s1)
    (hgap_pos : 0 < gap)
    (hgap_def : gap = (C_b table100 1 s1 - s1 * ((1 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ)) -
      log2 (185 / 84))
    (M N : ℕ+) (hM_eps : u1 * (H : ℝ) / (M : ℝ) < gap / 3)
    (hN_err : 30 * (M : ℝ) / (N : ℝ) <
      ((2 : ℝ) ^ (-u1 * (L : ℝ)) * V_b table100 1 s1) * ((2 : ℝ) ^ (gap / 3) - 1))
    (T : MetricLossTable) (hTX : T.X = 100 * N.1 + 3) (hTQ : T.Q = 30)
    (hTA : T.A = 100 * N.1 + 3)
    (hcT : ∀ x q a, T.c x q a = metricPadCost L H N.1 N.2
      (Fin.cast hTX x) (Fin.cast hTQ q) (Fin.cast hTA a))
    (D : ℚ) (hD_eq : (D : ℝ) = (L : ℝ) + ((H - L : ℚ) : ℝ) * ((1 / 3 : ℚ) : ℝ))
    (hD0 : 0 ≤ D) :
    log2 (185 / 84) < R_b T.toLossTable 1 D := by
  have hHL_pos : (0 : ℝ) < ((H - L : ℚ) : ℝ) := Rat.cast_pos.mpr (sub_pos.mpr hLH)
  have hu1_nn : 0 ≤ u1 := by rw [hu1_def]; exact div_nonneg hs1_nn hHL_pos.le
  have hV1_pos : 0 < V_b table100 1 s1 := V_b_pos table100 1 hs1_nn
  let base_term : ℝ := (2 : ℝ) ^ (-u1 * (L : ℝ)) * V_b table100 1 s1
  have hbase_pos : 0 < base_term := by positivity
  have h2gap_pos : 0 < (2 : ℝ) ^ (gap / 3) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (gap / 3) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  have hV1_ub := metricPadding_V1_ub hL0 hLH s1 gap u1 hu1_def hs1_nn M N hM_eps T hTX hTQ hTA hcT
  have hV1_lt : V_b T.toLossTable 1 u1 < base_term * (2 : ℝ) ^ (2 * gap / 3) := by
    have hpow_eq : (2 : ℝ) ^ (2 * gap / 3) = (2 : ℝ) ^ (gap / 3) * (2 : ℝ) ^ (gap / 3) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hge1 : 1 ≤ (2 : ℝ) ^ (gap / 3) := Real.one_le_rpow (by norm_num) (by positivity)
    have hgap_mul : base_term * ((2 : ℝ) ^ (gap / 3) - 1) ≤
        base_term * (2 : ℝ) ^ (gap / 3) * ((2 : ℝ) ^ (gap / 3) - 1) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hbase_pos.le hge1) h2gap_pos.le
    rw [hpow_eq] at *; linarith
  have hC1_gt : log2 (185 / 84) < C_b T.toLossTable 1 u1 - u1 * ((1 : ℕ+) : ℕ) * (D : ℝ) := by
    have hlog := div_lt_div_of_pos_right (Real.log_lt_log (V_b_pos T.toLossTable 1 hu1_nn) hV1_lt)
      log_two_pos
    change log2 (V_b T.toLossTable 1 u1) < log2 (base_term * (2 : ℝ) ^ (2 * gap / 3)) at hlog
    rw [log2_mul_add hbase_pos (by positivity), log2_two_rpow] at hlog
    dsimp [base_term] at hlog; rw [log2_mul_add (by positivity) hV1_pos, log2_two_rpow] at hlog
    have hC_lt : -log2 (V_b table100 1 s1) = C_b table100 1 s1 := rfl
    have hC_T : -log2 (V_b T.toLossTable 1 u1) = C_b T.toLossTable 1 u1 := rfl
    have hgap' : gap = C_b table100 1 s1 - s1 * ((1 / 3 : ℚ) : ℝ) - log2 (185 / 84) := by
      rw [hgap_def, ch05_pnat_one_coe, mul_one]
    have hu1D : u1 * (D : ℝ) = u1 * (L : ℝ) + s1 * ((1 / 3 : ℚ) : ℝ) := by
      rw [hD_eq, hu1_def]; field_simp [hHL_pos.ne']
    rw [ch05_pnat_one_coe, mul_one, hu1D]; linarith [hC_lt, hC_T, hgap_pos, hgap']
  exact lt_of_lt_of_le hC1_gt (le_csSup (R_b_set_bddAbove T.toLossTable 1 hD0) ⟨u1, hu1_nn, rfl⟩)

private lemma metricPadding_strict_gap {L H : ℚ} (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L)
    (hH1 : H ≤ 1) :
    let D : ℚ := L + (H - L) * (1 / 3); let hD0 : 0 ≤ D := by positivity
    ∃ (N : ℕ+) (T : MetricLossTable), T = metricPaddingTable L H N.1 N.2 hL0 hLH hH2L hH1 ∧
      R_J T.toLossTable D hD0 < R_C T.toLossTable D hD0 := by
  intro D hD0; have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have hD_le1 : D ≤ 1 := by dsimp [D]; nlinarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := Rat.cast_pos.mpr (lt_trans hL0 hLH)
  have hHL_pos : (0 : ℝ) < ((H - L : ℚ) : ℝ) := Rat.cast_pos.mpr (sub_pos.mpr hLH)
  have h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
  have hR2_lt : R_b table100 2 (1 / 3) / 2 < log2 (185 / 84) :=
    witness_100x30x3_gap_core.2.2.2.1.2.1
  have hR1_gt : log2 (185 / 84) < R_b table100 1 (1 / 3) := by
    have hb := operational_bridge_R_C_eq_R_L_eq_R_1 table100 (1 / 3) h13 (by norm_num)
    linarith [witness_100x30x3_gap_core.2.2.2.1.2.2, hb.1, hb.2.1]
  obtain ⟨_, ⟨s1, hs1_nn, rfl⟩, hs1_gt⟩ := exists_lt_of_lt_csSup
    (R_b_set_nonempty table100 1 (1 / 3)) hR1_gt
  let gap : ℝ := (C_b table100 1 s1 - s1 * ((1 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ)) - log2 (185 / 84)
  have hgap_pos : 0 < gap := sub_pos.mpr hs1_gt; let u1 : ℝ := s1 / ((H - L : ℚ) : ℝ)
  have hu1_nn : 0 ≤ u1 := div_nonneg hs1_nn hHL_pos.le
  obtain ⟨M0, hM0⟩ := exists_nat_one_div_lt (show (0 : ℝ) < gap / (3 * (u1 * (H : ℝ) + 1)) by
    have : 0 ≤ u1 * (H : ℝ) := mul_nonneg hu1_nn hH_pos.le; positivity)
  let M : ℕ+ := ⟨M0 + 1, Nat.succ_pos M0⟩
  have hM_eq : (M : ℝ) = (M0 : ℝ) + 1 := by dsimp [M]; push_cast; rfl
  have hM_eps : u1 * (H : ℝ) / (M : ℝ) < gap / 3 := by
    have h1 : (1 : ℝ) / (M : ℝ) < gap / (3 * (u1 * (H : ℝ) + 1)) := by rw [hM_eq]; exact hM0
    have hden : 0 < u1 * (H : ℝ) + 1 := by
      have : 0 ≤ u1 * (H : ℝ) := mul_nonneg hu1_nn hH_pos.le; linarith
    have h2 : (u1 * (H : ℝ) + 1) * (1 / (M : ℝ)) < gap / 3 := by
      calc (u1 * (H : ℝ) + 1) * (1 / (M : ℝ))
          < (u1 * (H : ℝ) + 1) * (gap / (3 * (u1 * (H : ℝ) + 1))) := mul_lt_mul_of_pos_left h1 hden
        _ = gap / 3 := by field_simp [hden.ne']
    nlinarith [show 0 ≤ (1 : ℝ) / (M : ℝ) by positivity,
      show u1 * (H : ℝ) / (M : ℝ) = u1 * (H : ℝ) * (1 / (M : ℝ)) by ring]
  have hV1_pos : 0 < V_b table100 1 s1 := V_b_pos table100 1 hs1_nn
  let base_term : ℝ := (2 : ℝ) ^ (-u1 * (L : ℝ)) * V_b table100 1 s1
  have hbase_pos : 0 < base_term := by positivity
  have h2gap_pos : 0 < (2 : ℝ) ^ (gap / 3) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (gap / 3) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (show (0 : ℝ) <
      base_term * ((2 : ℝ) ^ (gap / 3) - 1) / (30 * (M : ℝ)) by positivity)
  let N : ℕ+ := ⟨N0 + 1, Nat.succ_pos N0⟩
  have hN_eq : (N : ℝ) = (N0 : ℝ) + 1 := by dsimp [N]; push_cast; rfl
  let T := metricPaddingTable L H N.1 N.2 hL0 hLH hH2L hH1
  have hTX : T.X = 100 * N.1 + 3 := metricPaddingTable_X L H N.1 N.2 hL0 hLH hH2L hH1
  have hTQ : T.Q = 30 := metricPaddingTable_Q L H N.1 N.2 hL0 hLH hH2L hH1
  have hTA : T.A = 100 * N.1 + 3 := metricPaddingTable_A L H N.1 N.2 hL0 hLH hH2L hH1
  have hcT : ∀ x q a, T.c x q a = metricPadCost L H N.1 N.2
      (Fin.cast hTX x) (Fin.cast hTQ q) (Fin.cast hTA a) :=
    metricPaddingTable_c_apply L H N.1 N.2 hL0 hLH hH2L hH1
  refine ⟨N, T, rfl, ?_⟩
  have hN_err : 30 * (M : ℝ) / (N : ℝ) < base_term * ((2 : ℝ) ^ (gap / 3) - 1) := by
    have h1 : (1 : ℝ) / (N : ℝ) < base_term * ((2 : ℝ) ^ (gap / 3) - 1) / (30 * (M : ℝ)) := by
      rw [hN_eq]; exact hN0
    calc 30 * (M : ℝ) / (N : ℝ) = (30 * (M : ℝ)) * (1 / (N : ℝ)) := by ring
      _ < _ := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = _ := by rw [mul_div_cancel₀ _ (by positivity)]
  have hD_eq : (D : ℝ) = (L : ℝ) + ((H - L : ℚ) : ℝ) * ((1 / 3 : ℚ) : ℝ) := by
    dsimp [D]; push_cast; ring
  have hR2_le := metricPadding_R2_le hL0 hLH hH1 N T hTX hTQ hTA hcT D hD_eq
  have hR1_gt' := metricPadding_R1_gt hL0 hLH s1 gap u1 rfl hs1_nn hgap_pos rfl M N hM_eps
    hN_err T hTX hTQ hTA hcT D hD_eq hD0
  have hbT := operational_bridge_R_C_eq_R_L_eq_R_1 T.toLossTable D hD0 hD_le1
  have hRJ2 : R_J T.toLossTable D hD0 ≤ R_b T.toLossTable 2 D / 2 := by
    simpa [ch05_pnat_two_val] using R_J_le_R_b_div T.toLossTable 2 hD_pos
  linarith [hbT.1, hbT.2.1, hR2_le, hR2_lt, hR1_gt', hRJ2]
def twoPtMetric (L : ℚ) (hL0 : 0 < L) (hL1 : L ≤ 1) : MetricLossTable where
  X := 2
  Q := 1
  A := 2
  hX := by decide
  hQ := by decide
  hA := by decide
  c x _ a := if x = a then 0 else L
  h_bounds x _ a := by split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact ⟨hL0.le, hL1⟩]
  h_row_min x _ := ⟨x, by simp⟩; eq_dim := rfl; diag_zero x _ := by simp
  symm x y _ := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  tri x y z _ := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> (dsimp; linarith)
private lemma twoPtMetric_X (L : ℚ) (hL0 : 0 < L) (hL1 : L ≤ 1) :
    (twoPtMetric L hL0 hL1).X = 2 := rfl
private lemma twoPtMetric_Q (L : ℚ) (hL0 : 0 < L) (hL1 : L ≤ 1) :
    (twoPtMetric L hL0 hL1).Q = 1 := rfl
private lemma twoPtMetric_A (L : ℚ) (hL0 : 0 < L) (hL1 : L ≤ 1) :
    (twoPtMetric L hL0 hL1).A = 2 := rfl
private lemma twoPtMetric_c_apply (L : ℚ) (hL0 : 0 < L) (hL1 : L ≤ 1)
    (x : Fin (twoPtMetric L hL0 hL1).X) (q : Fin (twoPtMetric L hL0 hL1).Q)
    (a : Fin (twoPtMetric L hL0 hL1).A) :
    (twoPtMetric L hL0 hL1).c x q a =
      if (Fin.cast (twoPtMetric_X L hL0 hL1) x) =
         (Fin.cast (twoPtMetric_A L hL0 hL1) a) then 0 else L := rfl

/-- Critical-scale `1/2` uniform absolute-error threshold (§21.3, unconditional on `S`):
1. `L(1 - max p) ≤ g(p) ≤ gHat(p) ≤ H(1 - max p)` on `InMetricClassLH L H`,
2. `a > L/H` on strict advantage (`R_J < R_C`) and `a = 0` on additivity (`R_J = R_C`),
3. Constant `1/2` achieves uniform error `≤ 1/2`, whereas for every interior `0 < D < 1` and
   `0 ≤ e < 1/2` there exist rational `0 < L < D < H ≤ 2*L` (`L/H > 2*e`) and both an additive
   metric (`a = 0`) and a separated metric (`a > L/H > 2*e`) — forcing any computable
   `e`-approximator of `a` to decide any family distinguishing additivity vs strict separation
   without `S`. -/
theorem critical_scale_half_error_threshold_core :
    (∀ (L H : ℚ) (T : MetricLossTable), InMetricClassLH L H T → ∀ p : Fin T.X → ℝ, IsProbDist p →
      (L : ℝ) * (1 - finMax T.hX p) ≤ g T.toLossTable p ∧ g T.toLossTable p ≤ gHat T.toLossTable p ∧
      gHat T.toLossTable p ≤ (H : ℝ) * (1 - finMax T.hX p)) ∧
    (∀ (L H : ℚ) (T : MetricLossTable), InMetricClassLH L H T →
      ∀ (D : ℚ) (hD0 : 0 ≤ D), 0 < D → D ≤ 1 → (R_J T.toLossTable D hD0 < R_C T.toLossTable D hD0 →
        (L : ℝ) / (H : ℝ) < sCrit T.toLossTable D hD0) ∧
      (R_J T.toLossTable D hD0 = R_C T.toLossTable D hD0 → sCrit T.toLossTable D hD0 = 0)) ∧
    (∀ (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D), 0 < D → D ≤ 1 →
      |sCrit T D hD0 - (1 / 2 : ℝ)| ≤ 1 / 2) ∧
    (∀ (D : ℚ) (hDp : 0 < D), D < 1 → ∀ (e : ℝ), 0 ≤ e → e < 1 / 2 →
      ∃ (L H : ℚ), 0 < L ∧ L < D ∧ D < H ∧ H ≤ 2 * L ∧ H ≤ 1 ∧ 2 * e < (L : ℝ) / (H : ℝ) ∧
        (let hD0 : 0 ≤ D := hDp.le; ∃ T_add T_sep : MetricLossTable,
           InMetricClassLH L H T_add ∧ InMetricClassLH L H T_sep ∧
           sCrit T_add.toLossTable D hD0 = 0 ∧ (L : ℝ) / (H : ℝ) < sCrit T_sep.toLossTable D hD0)) ∧
    (∀ (L H D : ℚ) (hD0 : 0 ≤ D), 0 < D → D ≤ 1 → ∀ (T : MetricLossTable), InMetricClassLH L H T →
      ∀ (y : ℝ) (e : ℝ), 0 ≤ e → 2 * e < (L : ℝ) / (H : ℝ) →
        |y - sCrit T.toLossTable D hD0| ≤ e →
        ((L : ℝ) / (2 * (H : ℝ)) < y ↔ R_J T.toLossTable D hD0 < R_C T.toLossTable D hD0)) := by
  refine ⟨fun L H T hLH p hp => metric_g_bounds T hLH hp,
    fun L H T hLH D hD0 hDp hD1 => metric_sCrit_dichotomy T hLH hD0 hDp hD1,
    fun T D hD0 hDp hD1 => ?_, fun D hDp hD1 e he0 he1 => ?_,
    fun L H D hD0 hDp hD1 T hLH y e he0 he_lt happ => ?_⟩
  · have h01 := (sCrit_spec T hD0 hDp hD1).1; rw [abs_le]; constructor <;> linarith
  · have hDpR : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hDp
    have hD1R : (D : ℝ) < 1 := by simpa using Rat.cast_lt.mpr hD1
    obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt (show (0 : ℝ) <
        min ((1 - (D : ℝ)) / 2) ((D : ℝ) * (1 - 2 * e) / 4) by
      exact lt_min (by linarith) (by nlinarith))
    let δ : ℚ := 1 / ((k0 + 1 : ℕ) : ℚ)
    have hδR : (δ : ℝ) < min ((1 - (D : ℝ)) / 2) ((D : ℝ) * (1 - 2 * e) / 4) := by
      dsimp [δ]; push_cast; simpa using hk0
    have hδ_lt1 : (δ : ℝ) < (1 - (D : ℝ)) / 2 := lt_of_lt_of_le hδR (min_le_left _ _)
    have hδ_lt2 : (δ : ℝ) < (D : ℝ) * (1 - 2 * e) / 4 := lt_of_lt_of_le hδR (min_le_right _ _)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_posR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ_pos
    let L : ℚ := D - δ / 3; let H : ℚ := D + 2 * δ / 3; have hL0 : 0 < L := by
      have hD_nn : 0 ≤ (D : ℝ) * (1 - 2 * e) := mul_nonneg hDpR.le (by linarith)
      have hD12e : (D : ℝ) * (1 - 2 * e) ≤ (D : ℝ) :=
        mul_le_of_le_one_right hDpR.le (by linarith)
      have hδD : δ < D := (Rat.cast_lt (K := ℝ)).mp (by linarith [hδ_lt2, hD_nn, hD12e])
      dsimp [L]; linarith
    have hLD : L < D := by { dsimp [L]; linarith }; have hDH : D < H := by dsimp [H]; linarith
    have hLH : L < H := lt_trans hLD hDH; have hH2L : H ≤ 2 * L := by
      have h2R : (δ : ℝ) ≤ (3 / 4 : ℝ) * (D : ℝ) := by nlinarith [hδ_lt2, hDpR, he0]
      have h2_eq : ((3 / 4 * D : ℚ) : ℝ) = (3 / 4 : ℝ) * (D : ℝ) := by
        rw [Rat.cast_mul]; congr 1; norm_num
      have h2 : δ ≤ 3 / 4 * D := (Rat.cast_le (K := ℝ)).mp (by rw [h2_eq]; exact h2R)
      dsimp [L, H]; linarith
    have hH1 : H ≤ 1 := (Rat.cast_le (K := ℝ)).mp (by
      dsimp [H]; push_cast; linarith [hδ_lt1, hD1R])
    have hLH_gt : 2 * e < (L : ℝ) / (H : ℝ) := by
      rw [lt_div_iff₀ (Rat.cast_pos.mpr (lt_trans hL0 hLH))]
      dsimp [L, H]; push_cast; nlinarith [hDpR, hδ_lt2, hδ_posR, he1]
    have hD_eq : D = L + (H - L) * (1 / 3) := by { dsimp [L, H]; ring }; have hD0 : 0 ≤ D := hDp.le
    obtain ⟨N, T_sep, hT_sep_eq, hsep⟩ := metricPadding_strict_gap hL0 hLH hH2L hH1
    have hT_sep_met : InMetricClassLH L H T_sep := by
      rw [hT_sep_eq]; exact metricPadding_isTwoPrice L H N.1 N.2 hL0 hLH hH2L hH1
    have hsepD : ∀ D' (hD' : 0 ≤ D'), D' = L + (H - L) * (1 / 3) →
        R_J T_sep.toLossTable D' hD' < R_C T_sep.toLossTable D' hD' := by
      rintro D' hD' rfl; exact hsep
    have hT_sep_crit := (metric_sCrit_dichotomy T_sep hT_sep_met hD0 hDp hD1.le).1
      (hsepD D hD0 hD_eq)
    let T_add := twoPtMetric L hL0 (le_trans hLH.le hH1)
    have hT_add_met : InMetricClassLH L H T_add := by
      refine ⟨hL0, hLH, hH2L, fun x y q hne => Or.inl ?_⟩
      rw [twoPtMetric_c_apply]; split_ifs with heq
      · exact absurd (congrArg Fin.val heq) hne
      · rfl
    have hT_add_crit : sCrit T_add.toLossTable D hD0 = 0 :=
      (metric_sCrit_dichotomy T_add hT_add_met hD0 hDp hD1.le).2
        (concave_g_implies_additivity T_add.toLossTable D hD0 hD1.le
          (single_question_g_concave T_add.toLossTable
            (twoPtMetric_Q L hL0 (le_trans hLH.le hH1))))
    exact ⟨L, H, hL0, hLD, hDH, hH2L, hH1, hLH_gt, T_add, T_sep, hT_add_met, hT_sep_met,
      hT_add_crit, hT_sep_crit⟩
  · have hdic := metric_sCrit_dichotomy T hLH hD0 hDp hD1
    have hRJ_le_RC : R_J T.toLossTable D hD0 ≤ R_C T.toLossTable D hD0 := by
      refine le_ciInf fun b => ?_
      have hK : K_J T.toLossTable b D hD0 ≤ K_C T.toLossTable b D hD0 :=
        K_J_le_K_C T.toLossTable b D hD0
      refine le_trans (ciInf_le ⟨0, by
        rintro _ ⟨b', rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T.toLossTable b' D hD0))
          (Nat.cast_nonneg _)⟩ b) ?_
      exact div_le_div_of_nonneg_right (log2_le_log2
        (by exact_mod_cast K_J_ge_one T.toLossTable b D hD0) (by exact_mod_cast hK))
        (Nat.cast_nonneg _)
    have h_half : (L : ℝ) / (H : ℝ) = 2 * ((L : ℝ) / (2 * (H : ℝ))) := by ring
    rw [abs_le] at happ; constructor
    · intro hlt; by_contra hge
      have ha0 := hdic.2 (le_antisymm hRJ_le_RC (le_of_not_gt hge))
      linarith [happ.2, he_lt, h_half]
    · intro hlt; linarith [hdic.1 hlt, happ.1, he_lt, h_half]
end MetricCriticalScale
end UMT2
