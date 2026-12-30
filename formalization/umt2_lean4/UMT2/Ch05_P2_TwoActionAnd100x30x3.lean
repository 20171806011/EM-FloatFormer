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
# UMT-2 Chapter 5 (Part 2): Two-Action Binary Additivity & `100 × 30 × 3` Witness
-/
@[expose] public section
namespace UMT2
open scoped BigOperators
/-! ## Section 3: Two-Action Binary Additivity (§19.4) & `100 × 30 × 3` Gap (§19.5) -/
section TwoActionAnd100x30x3

/-- Every binary-loss table (`c ∈ {0, 1}`) with at most two actions is additive (`R_J = R_C`)
    by Theorem G (`Ch03`). This does NOT assert additivity or decidability at 3 actions. -/
theorem two_action_binary_always_additive_core (T : LossTable) (hA : T.A ≤ 2)
    (hbin : ∀ x q a, T.c x q a = 0 ∨ T.c x q a = 1) (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    R_J T D hD0 = R_C T D hD0 := by
  by_cases hA1 : T.A = 1
  · have hg0 : ∀ p, IsProbDist p → g T p = 0 := by
      intro p hp; apply le_antisymm _ (g_nonneg T hp.1)
      refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
      obtain ⟨a0, ha0⟩ := T.h_row_min ⟨0, T.hX⟩ q
      have hall0 : ∀ x : Fin T.X, T.c x q a0 = 0 := by
        intro x; obtain ⟨ax, hax⟩ := T.h_row_min x q
        have hax_eq : ax = a0 := Fin.ext (by omega); rwa [← hax_eq]
      have hinf := Finset.inf'_le (fun a : Fin T.A => ∑ x : Fin T.X, p x * (T.c x q a : ℝ))
        (Finset.mem_univ a0)
      have hzero : (∑ x : Fin T.X, p x * (T.c x q a0 : ℝ)) = 0 :=
        Finset.sum_eq_zero (fun x _ => by simp [hall0 x])
      have hq_le : h_q T p q ≤ ∑ x : Fin T.X, p x * (T.c x q a0 : ℝ) := hinf; linarith
    refine concave_g_implies_additivity T D hD0 hD1 (fun p hp => ?_); rw [hg0 p hp]
    symm; apply le_antisymm
    · refine csSup_le (by
        refine ⟨0, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => p,
          ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp, fun _ => by simp⟩, ?_⟩
        simp [hg0 p hp]) ?_
      rintro v ⟨n, hn, _, lam, ps, ⟨_, _, hps, _⟩, rfl⟩
      exact le_of_eq (Finset.sum_eq_zero (fun i _ => by rw [hg0 (ps i) (hps i), mul_zero]))
    · exact gHat_nonneg T hp
  · have hA2 : T.A = 2 := by have := T.hA; omega
    let edge : Fin T.X → Fin T.X → Bool := fun x1 x2 =>
      decide (x1 ≠ x2 ∧ ∃ q : Fin T.Q, ∀ a : Fin T.A, (1 : ℝ) ≤ (T.c x1 q a : ℝ) + (T.c x2 q a : ℝ))
    have hsymm : ∀ i j, edge i j = edge j i := by
      intro i j; dsimp [edge]
      by_cases h1 : i ≠ j ∧ ∃ q : Fin T.Q, ∀ a : Fin T.A,
          (1 : ℝ) ≤ (T.c i q a : ℝ) + (T.c j q a : ℝ)
      · have h2 : j ≠ i ∧ ∃ q : Fin T.Q, ∀ a : Fin T.A,
            (1 : ℝ) ≤ (T.c j q a : ℝ) + (T.c i q a : ℝ) :=
          ⟨h1.1.symm, let ⟨q, hq⟩ := h1.2; ⟨q, fun a => by linarith [hq a]⟩⟩
        simp [h1, h2]
      · have h2 : ¬ (j ≠ i ∧ ∃ q : Fin T.Q, ∀ a : Fin T.A,
            (1 : ℝ) ≤ (T.c j q a : ℝ) + (T.c i q a : ℝ)) := fun h =>
          h1 ⟨h.1.symm, let ⟨q, hq⟩ := h.2; ⟨q, fun a => by linarith [hq a]⟩⟩
        simp [h1, h2]
    have hirrefl : ∀ i, edge i i = false := fun i => by simp [edge]
    by_cases hedge : ∃ x1 x2 : Fin T.X, edge x1 x2 = true
    · obtain ⟨e1, e2, he12⟩ := hedge
      have he_prop := decide_eq_true_iff.mp he12; let H := indepHypergraph edge hirrefl
      let t := fracCover H; have ht_ge2 : 2 ≤ t := by
        refine le_csInf ⟨(H.edges.card : ℝ), by
          refine ⟨fun F => if F ∈ H.edges then 1 else 0,
            ⟨fun F => by dsimp; split_ifs <;> norm_num, fun F hF => by simp [hF], fun x => ?_⟩,
            by simp⟩
          obtain ⟨F0, hF0, hx0⟩ := H.covers_all x
          have h1 : (1 : ℝ) ≤ if x ∈ F0 then (if F0 ∈ H.edges then 1 else 0) else 0 := by
            simp [hF0, hx0]
          have h2 : (if x ∈ F0 then (if F0 ∈ H.edges then (1 : ℝ) else 0) else 0) ≤
              ∑ F ∈ H.edges, if x ∈ F then (if F ∈ H.edges then 1 else 0) else 0 :=
            Finset.single_le_sum (f := fun F => if x ∈ F then (if F ∈ H.edges then (1 : ℝ) else 0)
              else 0) (fun F _ => by split_ifs <;> norm_num) hF0
          exact le_trans h1 h2⟩ ?_
        rintro v ⟨z, hz, rfl⟩
        have hdisj : Disjoint (H.edges.filter (fun F => e1 ∈ F))
            (H.edges.filter (fun F => e2 ∈ F)) := by
          rw [Finset.disjoint_left]; intro F hF1 hF2
          have hmem1 := Finset.mem_filter.mp hF1; have hmem2 := Finset.mem_filter.mp hF2
          have his : ∀ i ∈ F, ∀ j ∈ F, edge i j = false := (Finset.mem_filter.mp hmem1.1).2
          have := his e1 hmem1.2 e2 hmem2.2; rw [he12] at this; exact Bool.noConfusion this
        have hsub : H.edges.filter (fun F => e1 ∈ F) ∪ H.edges.filter (fun F => e2 ∈ F) ⊆
            H.edges := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have h1 : 1 ≤ ∑ F ∈ H.edges.filter (fun F => e1 ∈ F), z F := by
          rw [Finset.sum_filter]; exact hz.2.2 e1
        have h2 : 1 ≤ ∑ F ∈ H.edges.filter (fun F => e2 ∈ F), z F := by
          rw [Finset.sum_filter]; exact hz.2.2 e2
        have hsum := Finset.sum_union hdisj (f := z)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun F _ _ => hz.1 F); linarith
      have hspec : SinglePriceConflictSpec T 1 t :=
        { edge := edge, hsymm := hsymm, hirrefl := hirrefl, ht_eq := rfl,
          ht_ge2 := ht_ge2, hpair := fun x1 x2 h12 => (decide_eq_true_iff.mp h12).2,
          his_zero := fun S hS q => by
            let a0 : Fin T.A := ⟨0, by omega⟩; let a1 : Fin T.A := ⟨1, by omega⟩
            by_cases h0 : ∀ x ∈ S, T.c x q a0 = 0
            · exact ⟨a0, fun x hx => by simp [h0 x hx], fun x => by
                exact_mod_cast (T.h_bounds x q a0).2⟩
            · by_cases h1 : ∀ x ∈ S, T.c x q a1 = 0
              · exact ⟨a1, fun x hx => by simp [h1 x hx], fun x => by
                  exact_mod_cast (T.h_bounds x q a1).2⟩
              · exfalso
                have hx1_ex : ∃ x1 ∈ S, T.c x1 q a0 ≠ 0 := by
                  by_contra hno; exact h0 (fun x hx => by by_contra hnz; exact hno ⟨x, hx, hnz⟩)
                have hx2_ex : ∃ x2 ∈ S, T.c x2 q a1 ≠ 0 := by
                  by_contra hno; exact h1 (fun x hx => by by_contra hnz; exact hno ⟨x, hx, hnz⟩)
                obtain ⟨x1, hx1S, hx1_nz⟩ := hx1_ex; obtain ⟨x2, hx2S, hx2_nz⟩ := hx2_ex
                have hx1_c0 : T.c x1 q a0 = 1 := (hbin x1 q a0).elim (fun h => (hx1_nz h).elim) id
                have hx2_c1 : T.c x2 q a1 = 1 := (hbin x2 q a1).elim (fun h => (hx2_nz h).elim) id
                have hne : x1 ≠ x2 := by
                  intro heq; subst heq; obtain ⟨ax, hax⟩ := T.h_row_min x1 q
                  have hax_cases : ax = a0 ∨ ax = a1 := by
                    rcases eq_or_ne ax.1 0 with h | h
                    · exact Or.inl (Fin.ext h)
                    · exact Or.inr (Fin.ext (by
                        dsimp [a1]; have h1 := hA2; have h2 := ax.2; omega))
                  rcases hax_cases with rfl | rfl <;> [exact hx1_nz hax; exact hx2_nz hax]
                have hpair_q : ∀ a : Fin T.A, (1 : ℝ) ≤ (T.c x1 q a : ℝ) + (T.c x2 q a : ℝ) := by
                  intro a; have ha_cases : a = a0 ∨ a = a1 := by
                    rcases eq_or_ne a.1 0 with h | h
                    · exact Or.inl (Fin.ext h)
                    · exact Or.inr (Fin.ext (by
                        dsimp [a1]; have h1 := hA2; have h2 := a.2; omega))
                  rcases ha_cases with rfl | rfl
                  · have hnn := (T.h_bounds x2 q a0).1; rw [hx1_c0]; norm_num; exact_mod_cast hnn
                  · have hnn := (T.h_bounds x1 q a1).1; rw [hx2_c1]; norm_num; exact_mod_cast hnn
                have hedge12 : edge x1 x2 = true := decide_eq_true_iff.mpr ⟨hne, q, hpair_q⟩
                have hfalse := hS x1 hx1S x2 hx2S; rw [hedge12] at hfalse
                exact Bool.noConfusion hfalse
          hunif_half := fun q => by
            refine ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, ?_⟩, fun x => ?_⟩
            · rw [Finset.sum_const, Finset.card_fin, hA2]; norm_num
            · obtain ⟨ax, hax⟩ := T.h_row_min x q; let a0 : Fin T.A := ⟨0, by omega⟩
              let a1 : Fin T.A := ⟨1, by omega⟩
              have hsum2 : ∑ a : Fin T.A, (1 / 2 : ℝ) * (T.c x q a : ℝ) =
                  (1 / 2 : ℝ) * (T.c x q a0 : ℝ) + (1 / 2 : ℝ) * (T.c x q a1 : ℝ) := by
                have hbij : (Finset.univ : Finset (Fin T.A)) = {a0, a1} := by
                  ext a
                  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
                  rcases eq_or_ne a.1 0 with h | h
                  · exact Or.inl (Fin.ext h)
                  · exact Or.inr (Fin.ext (by dsimp [a1]; have h1 := hA2; have h2 := a.2; omega))
                rw [hbij, Finset.sum_pair (by
                  intro h; have := congrArg Fin.val h; simp [a0, a1] at this)]
              have ha_cases : ax = a0 ∨ ax = a1 := by
                rcases eq_or_ne ax.1 0 with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext (by dsimp [a1]; have h1 := hA2; have h2 := ax.2; omega))
              rcases ha_cases with rfl | rfl
              · have h1 : (T.c x q a1 : ℝ) ≤ 1 := by exact_mod_cast (T.h_bounds x q a1).2
                dsimp only; rw [hsum2, hax]; norm_num; linarith
              · have h0 : (T.c x q a0 : ℝ) ≤ 1 := by exact_mod_cast (T.h_bounds x q a0).2
                dsimp only; rw [hsum2, hax]; norm_num; linarith }
      exact (theorem_G_exact_formula T 1 zero_lt_one t hspec D hD0 hD1).1
    · have hg0 : ∀ p, IsProbDist p → g T p = 0 := by
        intro p hp; apply le_antisymm _ (g_nonneg T hp.1)
        refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
        let a0 : Fin T.A := ⟨0, by omega⟩; let a1 : Fin T.A := ⟨1, by omega⟩
        have hcommon : ∃ a : Fin T.A, ∀ x : Fin T.X, T.c x q a = 0 := by
          by_contra hno
          have h0 : ∃ x1, T.c x1 q a0 ≠ 0 := by
            by_contra h; exact hno ⟨a0, fun x => by by_contra hx; exact h ⟨x, hx⟩⟩
          have h1 : ∃ x2, T.c x2 q a1 ≠ 0 := by
            by_contra h; exact hno ⟨a1, fun x => by by_contra hx; exact h ⟨x, hx⟩⟩
          obtain ⟨x1, hx1_nz⟩ := h0; obtain ⟨x2, hx2_nz⟩ := h1
          have hx1_c0 : T.c x1 q a0 = 1 := (hbin x1 q a0).elim (fun h => (hx1_nz h).elim) id
          have hx2_c1 : T.c x2 q a1 = 1 := (hbin x2 q a1).elim (fun h => (hx2_nz h).elim) id
          have hne : x1 ≠ x2 := by
            intro heq; subst heq; obtain ⟨ax, hax⟩ := T.h_row_min x1 q
            have ha_cases : ax = a0 ∨ ax = a1 := by
              rcases eq_or_ne ax.1 0 with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by dsimp [a1]; have h1 := hA2; have h2 := ax.2; omega))
            rcases ha_cases with rfl | rfl <;> [exact hx1_nz hax; exact hx2_nz hax]
          have hpair_q : ∀ a : Fin T.A, (1 : ℝ) ≤ (T.c x1 q a : ℝ) + (T.c x2 q a : ℝ) := by
            intro a; have ha_cases : a = a0 ∨ a = a1 := by
              rcases eq_or_ne a.1 0 with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by dsimp [a1]; have h1 := hA2; have h2 := a.2; omega))
            rcases ha_cases with rfl | rfl
            · have hnn := (T.h_bounds x2 q a0).1; rw [hx1_c0]; norm_num; exact_mod_cast hnn
            · have hnn := (T.h_bounds x1 q a1).1; rw [hx2_c1]; norm_num; exact_mod_cast hnn
          exact hedge ⟨x1, x2, decide_eq_true_iff.mpr ⟨hne, q, hpair_q⟩⟩
        obtain ⟨ac, hac⟩ := hcommon
        have hinf := Finset.inf'_le (fun a : Fin T.A => ∑ x : Fin T.X, p x * (T.c x q a : ℝ))
          (Finset.mem_univ ac)
        have hzero : (∑ x : Fin T.X, p x * (T.c x q ac : ℝ)) = 0 :=
          Finset.sum_eq_zero (fun x _ => by simp [hac x])
        have hq_le : h_q T p q ≤ ∑ x : Fin T.X, p x * (T.c x q ac : ℝ) := hinf; linarith
      refine concave_g_implies_additivity T D hD0 hD1 (fun p hp => ?_); rw [hg0 p hp]
      symm; apply le_antisymm
      · refine csSup_le (by
          refine ⟨0, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => p,
            ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp, fun _ => by simp⟩, ?_⟩
          simp [hg0 p hp]) ?_
        rintro v ⟨n, hn, _, lam, ps, ⟨_, _, hps, _⟩, rfl⟩
        exact le_of_eq (Finset.sum_eq_zero (fun i _ => by rw [hg0 (ps i) (hps i), mul_zero]))
      · exact gHat_nonneg T hp

/-- Shared §19.5–19.6 algebraic one-letter and two-letter curves `A`, `B`, `F`. -/
noncomputable def curveA (z : ℝ) : ℝ := (2 + 3 / z) / 5
noncomputable def curveB (z : ℝ) : ℝ := (4 * z + 96 / z ^ 2) / 100
noncomputable def curveF (z : ℝ) : ℝ := (1 + 4 / z ^ 2) / 5
noncomputable def curveB0 (z : ℝ) : ℝ := (z + 9 / z ^ 2) / 10
private lemma rpow_affine_le_endpoints {z : ℝ} (hz : 1 ≤ z) (a k t0 t1 t : ℝ)
    (ht0 : t0 ≤ t) (ht1 : t ≤ t1) (h01 : t0 < t1) :
    z ^ (a + k * t) ≤ ((t1 - t) / (t1 - t0)) * z ^ (a + k * t0) +
      ((t - t0) / (t1 - t0)) * z ^ (a + k * t1) := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hden_pos : 0 < t1 - t0 := sub_pos.mpr h01; let lam0 : ℝ := (t1 - t) / (t1 - t0)
  let lam1 : ℝ := (t - t0) / (t1 - t0)
  have hlam0 : 0 ≤ lam0 := div_nonneg (sub_nonneg.mpr ht1) hden_pos.le
  have hlam1 : 0 ≤ lam1 := div_nonneg (sub_nonneg.mpr ht0) hden_pos.le
  have hsum : lam0 + lam1 = 1 := by
    dsimp [lam0, lam1]; rw [← add_div, sub_add_sub_cancel, div_self hden_pos.ne']
  have hlin : a + k * t = lam0 * (a + k * t0) + lam1 * (a + k * t1) := by
    dsimp [lam0, lam1]; field [hden_pos.ne']
  have hconv := convexOn_exp.2 (Set.mem_univ ((a + k * t0) * Real.log z))
    (Set.mem_univ ((a + k * t1) * Real.log z)) hlam0 hlam1 hsum
  simp_rw [Real.rpow_def_of_pos hz_pos, mul_comm (Real.log z)]
  have heq : (a + k * t) * Real.log z =
      lam0 • ((a + k * t0) * Real.log z) + lam1 • ((a + k * t1) * Real.log z) := by
    rw [hlin, smul_eq_mul, smul_eq_mul]; ring
  rw [heq]; simpa [smul_eq_mul] using hconv

/-- Shared 5-cycle upper bound covering BOTH `table100` (§19.5) and `table50` (§19.6):
    for any `z ≥ 1`, if group bounds `f i` satisfy edge constraints `u i + u (i + 1) ≥ 1`,
    linear convex bound `(1 - 3 u) * max 1 (curveB0 z) + 3 u` on `[0, 1/3]`, and
    `z ^ (1 - 3 u)` on `[1/3, 1]`, then `(∑ i, f i) / 5 ≤ max (z^(-1/2)) (max A B)`. -/
private lemma five_cycle_rpow_pair_half (z x : ℝ) (hz : 1 ≤ z) (hx_def : x = z ^ (-(1 / 2 : ℝ)))
    (hx_sq : x ^ 2 = 1 / z) (a b : ℝ) (ha : 1 / 3 ≤ a) (ha_half : a ≤ 1 / 2) (hab : 1 ≤ a + b) :
    z ^ (1 - 3 * a) + z ^ (1 - 3 * b) ≤ 1 + x ^ 2 := by
  have h1 : z ^ (1 - 3 * a) ≤ (3 - 6 * a) * 1 + (6 * a - 2) * x := by
    have hlin := rpow_affine_le_endpoints hz 1 (-3) (1 / 3) (1 / 2) a ha ha_half (by norm_num)
    rw [show z ^ (1 + (-3 : ℝ) * (1 / 3)) = 1 by norm_num,
      show z ^ (1 + (-3 : ℝ) * (1 / 2)) = x by rw [hx_def]; congr 1; norm_num,
      show ((1 / 2 : ℝ) - a) / ((1 / 2 : ℝ) - 1 / 3) = 3 - 6 * a by ring,
      show (a - 1 / 3) / ((1 / 2 : ℝ) - 1 / 3) = 6 * a - 2 by ring] at hlin
    simpa [sub_eq_add_neg, neg_mul] using hlin
  have h2 : z ^ (1 - 3 * b) ≤ (3 - 6 * a) * x ^ 2 + (6 * a - 2) * x := by
    have hmono : z ^ (1 - 3 * b) ≤ z ^ (1 + (-3 : ℝ) * (1 - a)) :=
      Real.rpow_le_rpow_of_exponent_le hz (by linarith)
    have hlin := rpow_affine_le_endpoints hz 1 (-3) (1 / 2) (2 / 3) (1 - a)
      (by linarith) (by linarith) (by norm_num)
    rw [show z ^ (1 + (-3 : ℝ) * (1 / 2)) = x by rw [hx_def]; congr 1; norm_num,
      show z ^ (1 + (-3 : ℝ) * (2 / 3)) = x ^ 2 by
        rw [hx_sq, show 1 + (-3 : ℝ) * (2 / 3) = -1 by norm_num, Real.rpow_neg_one, one_div],
      show ((2 / 3 : ℝ) - (1 - a)) / ((2 / 3 : ℝ) - 1 / 2) = 6 * a - 2 by ring,
      show ((1 - a) - 1 / 2) / ((2 / 3 : ℝ) - 1 / 2) = 3 - 6 * a by ring] at hlin
    linarith
  have h2x : 2 * x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (1 - x)]
  nlinarith [show 0 ≤ 3 - 6 * a by linarith, show 0 ≤ 6 * a - 2 by linarith]
private lemma five_cycle_rpow_pair (z x : ℝ) (hz : 1 ≤ z) (hx_def : x = z ^ (-(1 / 2 : ℝ)))
    (hx_sq : x ^ 2 = 1 / z) (a b : ℝ) (ha : 1 / 3 ≤ a) (hb : 1 / 3 ≤ b) (hab : 1 ≤ a + b) :
    z ^ (1 - 3 * a) + z ^ (1 - 3 * b) ≤ 1 + x ^ 2 := by
  by_cases ha_half : a ≤ 1 / 2
  · exact five_cycle_rpow_pair_half z x hz hx_def hx_sq a b ha ha_half hab
  · by_cases hb_half : b ≤ 1 / 2
    · rw [add_comm]
      exact five_cycle_rpow_pair_half z x hz hx_def hx_sq b a hb hb_half (by linarith)
    · have ha_gt : 1 / 2 ≤ a := le_of_not_ge ha_half; have hb_gt : 1 / 2 ≤ b := le_of_not_ge hb_half
      have h1 : z ^ (1 - 3 * a) ≤ x := by
        rw [hx_def]; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
      have h2 : z ^ (1 - 3 * b) ≤ x := by
        rw [hx_def]; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
      have h2x : 2 * x ≤ 1 + x ^ 2 := by { nlinarith [sq_nonneg (1 - x)] }; linarith
private lemma five_cycle_comb_bound (A B M0 x2 x4 : ℝ) (hA_eq : A = (2 + 3 * x2) / 5)
    (hB_eq : (2 * M0 + 3 * x4) / 5 ≤ max A B) (hC_bound : (M0 + 1 + x2 + 2 * x4) / 5 ≤ max A B)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_hb0 : 0 ≤ b) (hba : b ≤ a) :
    (a * (M0 + 2 * x4 - 1 - 2 * x2) + b * (M0 + x4 - 1 - x2) + (2 + 3 * x2)) / 5 ≤ max A B := by
  let c1 := M0 + 2 * x4 - 1 - 2 * x2; let c2 := M0 + x4 - 1 - x2
  have hcorner : b * c2 + (a * c1 + (2 + 3 * x2)) ≤
      max (a * c1 + (2 + 3 * x2)) (a * (c1 + c2) + (2 + 3 * x2)) := by
    by_cases hsign : 0 ≤ c2
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hc1_end : (a * c1 + (2 + 3 * x2)) / 5 ≤ max A B := by
    by_cases hsign : 0 ≤ c1
    · have hle := mul_le_of_le_one_left hsign ha1
      have hc1' : c1 + (2 + 3 * x2) = M0 + 1 + x2 + 2 * x4 := by dsimp [c1]; ring
      exact le_trans (by linarith) hC_bound
    · have hle := mul_nonpos_of_nonneg_of_nonpos ha0 (le_of_not_ge hsign)
      exact le_trans (show (a * c1 + (2 + 3 * x2)) / 5 ≤ A by rw [hA_eq]; linarith)
        (le_max_left _ _)
  have hc2_end : (a * (c1 + c2) + (2 + 3 * x2)) / 5 ≤ max A B := by
    rw [show c1 + c2 = 2 * M0 + 3 * x4 - 2 - 3 * x2 by dsimp [c1, c2]; ring]
    by_cases hsign : 0 ≤ 2 * M0 + 3 * x4 - 2 - 3 * x2
    · have hle := mul_le_of_le_one_left hsign ha1
      exact le_trans (by linarith) hB_eq
    · have hle := mul_nonpos_of_nonneg_of_nonpos ha0 (le_of_not_ge hsign)
      exact le_trans (show (a * (2 * M0 + 3 * x4 - 2 - 3 * x2) + (2 + 3 * x2)) / 5 ≤ A by
        rw [hA_eq]; linarith) (le_max_left _ _)
  rw [show a * (M0 + 2 * x4 - 1 - 2 * x2) + b * (M0 + x4 - 1 - x2) + (2 + 3 * x2) =
    b * c2 + (a * c1 + (2 + 3 * x2)) by ring]
  have hmax : max (a * c1 + (2 + 3 * x2)) (a * (c1 + c2) + (2 + 3 * x2)) / 5 ≤ max A B := by
    rw [show max (a * c1 + (2 + 3 * x2)) (a * (c1 + c2) + (2 + 3 * x2)) / 5 =
      max ((a * c1 + (2 + 3 * x2)) / 5) ((a * (c1 + c2) + (2 + 3 * x2)) / 5) by
        simp only [div_eq_mul_inv]; exact max_mul_of_nonneg _ _ (by norm_num)]
    exact max_le hc1_end hc2_end
  exact le_trans (div_le_div_of_nonneg_right hcorner (by norm_num)) hmax
private lemma five_cycle_half_comb (A x x2 s0 s1 : ℝ)
    (hA : A = (2 + 3 * x2) / 5) (hxsq : x2 = x ^ 2)
    (hs00 : 0 ≤ s0) (hs01 : s0 ≤ 1) (_hs10 : 0 ≤ s1) (hs1s0 : s1 ≤ s0) :
    (5 * x + s0 * (1 + 2 * x2 - 3 * x) + s1 * (1 + x2 - 2 * x)) / 5 ≤ max x A := by
  have ht2_nn : 0 ≤ 1 + x2 - 2 * x := by rw [hxsq]; nlinarith [sq_nonneg (1 - x)]
  have hstep : 5 * x + s0 * (1 + 2 * x2 - 3 * x) + s1 * (1 + x2 - 2 * x) ≤
      (1 - s0) * (5 * x) + s0 * (2 + 3 * x2) := by
    have h1 : s1 * (1 + x2 - 2 * x) ≤ s0 * (1 + x2 - 2 * x) :=
      mul_le_mul_of_nonneg_right hs1s0 ht2_nn
    linarith
  have hm1 : 5 * x ≤ 5 * max x A := by linarith [le_max_left x A]
  have hm2 : 2 + 3 * x2 ≤ 5 * max x A := by linarith [hA, le_max_right x A]
  nlinarith
private lemma five_cycle_piecewise_max_bound (z : ℝ) (hz : 1 ≤ z)
    (u : Fin 5 → ℝ) (hu0 : ∀ i, 0 ≤ u i) (_hu1 : ∀ i, u i ≤ 1)
    (hedge : ∀ i : Fin 5, 1 ≤ u i + u ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩) (f : Fin 5 → ℝ)
    (hf_low : ∀ i, u i ≤ 1 / 3 → f i ≤ (1 - 3 * u i) * max 1 (curveB0 z) + 3 * u i)
    (hf_high : ∀ i, 1 / 3 ≤ u i → f i ≤ z ^ (1 - 3 * u i)) :
    (∑ i : Fin 5, f i) / 5 ≤ max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz; let x : ℝ := z ^ (-(1 / 2 : ℝ))
  have hx_pos : 0 < x := by positivity
  have hx_le1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz (by norm_num)
  have hx_sq : x ^ 2 = 1 / z := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
    norm_num [Real.rpow_neg hz_pos.le, one_div]
  have hpow4 : x ^ 4 = 1 / z ^ 2 := by
    have : x ^ 4 = (x ^ 2) ^ 2 := by { ring }; rw [this, hx_sq, one_div_pow]
  have hA_eq : curveA z = (2 + 3 * x ^ 2) / 5 := by dsimp [curveA]; rw [hx_sq]; ring
  let M0 := max 1 (curveB0 z); have hM0_ge1 : 1 ≤ M0 := le_max_left _ _
  have hB_eq : (2 * M0 + 3 * x ^ 4) / 5 ≤ max (curveA z) (curveB z) := by
    rw [hpow4]; by_cases hb : curveB0 z ≤ 1
    · have hM0 : M0 = 1 := max_eq_left hb
      rw [hM0]; refine le_trans ?_ (le_max_left _ _); dsimp [curveA]
      have hz_inv : 1 / z ^ 2 ≤ 1 / z := div_le_div_of_nonneg_left zero_le_one hz_pos (by nlinarith)
      calc (2 * 1 + 3 * (1 / z ^ 2)) / 5 ≤ (2 + 3 * (1 / z)) / 5 := by linarith
        _ = (2 + 3 / z) / 5 := by ring
    · have hM0 : M0 = curveB0 z := max_eq_right (le_of_not_ge hb)
      rw [hM0]; refine le_trans (le_of_eq ?_) (le_max_right _ _); dsimp [curveB0, curveB]; ring
  have hrpow_pair : ∀ a b : ℝ, 1 / 3 ≤ a → 1 / 3 ≤ b → 1 ≤ a + b →
      z ^ (1 - 3 * a) + z ^ (1 - 3 * b) ≤ 1 + x ^ 2 :=
    five_cycle_rpow_pair z x hz rfl hx_sq
  have hlow_edge : ∀ i : Fin 5, u i ≤ 1 / 3 → f i ≤ (1 - 3 * u i) * M0 + 3 * u i := hf_low
  have hnei_bound : ∀ i : Fin 5, ∀ m : ℝ, 0 ≤ m → m ≤ 1 / 3 → 1 - m ≤ u i →
      f i ≤ (1 - 3 * m) * x ^ 4 + (3 * m) * x ^ 2 := by
    intro i m hm0 hm1 hge; have hi_ge : 1 / 3 ≤ u i := by linarith
    refine le_trans (hf_high i hi_ge) ?_
    have hmono : z ^ (1 - 3 * u i) ≤ z ^ (1 + (-3 : ℝ) * (1 - m)) :=
      Real.rpow_le_rpow_of_exponent_le hz (by linarith)
    have hlin := rpow_affine_le_endpoints hz 1 (-3) (2 / 3) 1 (1 - m)
      (by linarith) (by linarith) (by norm_num)
    have hl1 : z ^ (1 + (-3 : ℝ) * (2 / 3)) = x ^ 2 := by
      rw [hx_sq]; rw [show (1 + (-3 : ℝ) * (2 / 3)) = -1 by norm_num, Real.rpow_neg_one, one_div]
    have hl2 : z ^ (1 + (-3 : ℝ) * 1) = x ^ 4 := by
      rw [hpow4]; rw [show (1 + (-3 : ℝ) * 1) = -2 by norm_num, Real.rpow_neg hz_pos.le]; norm_num
    rw [hl1, hl2] at hlin; have heq1 : (1 - (1 - m)) / (1 - 2 / 3) = 3 * m := by ring
    have heq2 : ((1 - m) - 2 / 3) / (1 - 2 / 3) = 1 - 3 * m := by { ring }; rw [heq1, heq2] at hlin
    linarith
  have hadj_ne : ∀ i j : Fin 5, (i.1 + 1) % 5 = j.1 → u i < 1 / 3 → 1 / 3 ≤ u j := by
    intro i j hij hi; have h1 := hedge i
    have hj_eq : (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = j := Fin.ext hij
    rw [hj_eq] at h1; linarith
  have h5_unpack : ∀ k : Fin 5,
      (∑ j : Fin 5, f j = f k + f ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ +
        f ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ + f ⟨(k.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩ +
        f ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      (1 - u k ≤ u ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      (1 - u k ≤ u ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      (1 ≤ u ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ +
        u ⟨(k.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩) := fun k => by
    let k1 : Fin 5 := ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
    let k2 : Fin 5 := ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩
    let k3 : Fin 5 := ⟨(k.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩
    let k4 : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
    have hk1 : 1 - u k ≤ u k1 := by have := hedge k; dsimp [k1] at *; linarith
    have hk4 : 1 - u k ≤ u k4 := by
      have := hedge k4; have hm : (⟨(k4.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k :=
        Fin.ext (by fin_cases k <;> simp [k4])
      rw [hm] at this; linarith
    have hk23 : 1 ≤ u k2 + u k3 := by
      have := hedge k2; have hm : (⟨(k2.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k3 :=
        Fin.ext (by fin_cases k <;> simp [k2, k3])
      rwa [hm] at this
    exact ⟨by fin_cases k <;> simp [Fin.sum_univ_five] <;> ring, hk1, hk4, hk23⟩
  have hsum_step : ∀ k : Fin 5,
      u k < 1 / 3 → (∑ j : Fin 5, f j) / 5 ≤ max x (max (curveA z) (curveB z)) := fun k hk => by
    let k1 : Fin 5 := ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
    let k2 : Fin 5 := ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩
    let k3 : Fin 5 := ⟨(k.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩
    let k4 : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
    obtain ⟨hsum5, hk1_ge, hk4_ge, hk23_edge⟩ := h5_unpack k; have hfk := hlow_edge k hk.le
    have hfk1 := hnei_bound k1 (u k) (hu0 k) hk.le hk1_ge
    have hfk4 := hnei_bound k4 (u k) (hu0 k) hk.le hk4_ge; let t0 := 1 - 3 * u k
    have ht0_0 : 0 ≤ t0 := by dsimp [t0]; linarith
    have ht0_1 : t0 ≤ 1 := by dsimp [t0]; linarith [hu0 k]
    have hC_bound : (M0 + 1 + x ^ 2 + 2 * x ^ 4) / 5 ≤ max (curveA z) (curveB z) := by
      have hdiff : x ^ 4 ≤ x ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hx_pos.le hx_le1 (n := 2)) (sq_nonneg x)]
      have havg : (M0 + 1 + x ^ 2 + 2 * x ^ 4) / 5 ≤
          ((2 + 3 * x ^ 2) / 5 + (2 * M0 + 3 * x ^ 4) / 5) / 2 := by linarith
      rw [← hA_eq] at havg
      exact le_trans havg (by have := le_max_left (curveA z) (curveB z); linarith [hB_eq])
    have hcomb_fn : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ a →
        (a * (M0 + 2 * x ^ 4 - 1 - 2 * x ^ 2) +
          b * (M0 + x ^ 4 - 1 - x ^ 2) + (2 + 3 * x ^ 2)) / 5 ≤
          max (curveA z) (curveB z) :=
      five_cycle_comb_bound (curveA z) (curveB z) M0 (x ^ 2) (x ^ 4) hA_eq hB_eq hC_bound
    have hsym_mid : ∀ (a b d e : Fin 5), u a < 1 / 3 → 1 - u a ≤ u b →
        1 - u a ≤ u d → 1 - u k ≤ u d →
        1 - u k ≤ u e → f k + f k1 + f k2 + f k3 + f k4 = f k + f d + f a + f b + f e →
        (∑ j : Fin 5, f j) / 5 ≤ max x (max (curveA z) (curveB z)) :=
      fun a b d e ha hab had hkd hke hperm => by
      have hfa := hlow_edge a ha.le; have hfb := hnei_bound b (u a) (hu0 a) ha.le hab
      have hfd := hnei_bound d (min (u k) (u a)) (le_min (hu0 k) (hu0 a))
        (le_trans (min_le_left _ _) hk.le)
        (by rcases le_total (u k) (u a) with h | h <;> simp [h, had, hkd])
      have hfe := hnei_bound e (u k) (hu0 k) hk.le hke; let ta := 1 - 3 * u a
      have hta0 : 0 ≤ ta := by dsimp [ta]; linarith
      have hta1 : ta ≤ 1 := by dsimp [ta]; linarith [hu0 a]
      rw [hsum5, hperm]; rcases le_total (u k) (u a) with hle | hle
      · rw [min_eq_left hle] at hfd
        exact le_trans (show (f k + f d + f a + f b + f e) / 5 ≤
          (t0 * (M0 + 2 * x ^ 4 - 1 - 2 * x ^ 2) + ta * (M0 + x ^ 4 - 1 - x ^ 2) +
            (2 + 3 * x ^ 2)) / 5 by dsimp [t0, ta]; linarith)
          (le_trans (hcomb_fn t0 ta ht0_0 ht0_1 hta0 (by dsimp [t0, ta]; linarith))
            (le_max_right x (max (curveA z) (curveB z))))
      · rw [min_eq_right hle] at hfd
        exact le_trans (show (f k + f d + f a + f b + f e) / 5 ≤
          (ta * (M0 + 2 * x ^ 4 - 1 - 2 * x ^ 2) + t0 * (M0 + x ^ 4 - 1 - x ^ 2) +
            (2 + 3 * x ^ 2)) / 5 by dsimp [t0, ta]; linarith)
          (le_trans (hcomb_fn ta t0 hta0 hta1 ht0_0 (by dsimp [t0, ta]; linarith))
            (le_max_right x (max (curveA z) (curveB z))))
    by_cases hk2 : u k2 < 1 / 3
    · have hk1_ge2 : 1 - u k2 ≤ u k1 := by
        have := hedge k1; have hm : (⟨(k1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k2 :=
          Fin.ext (by fin_cases k <;> simp [k1, k2])
        rw [hm] at this; linarith
      exact hsym_mid k2 k3 k1 k4 hk2 (by linarith) hk1_ge2 hk1_ge hk4_ge (by ring)
    · have hk2_ge : 1 / 3 ≤ u k2 := le_of_not_gt hk2
      by_cases hk3 : u k3 < 1 / 3
      · have hk4_ge3 : 1 - u k3 ≤ u k4 := by
          have := hedge k3; have hm : (⟨(k3.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k4 :=
            Fin.ext (by fin_cases k <;> simp [k3, k4])
          rw [hm] at this; linarith
        exact hsym_mid k3 k2 k4 k1 hk3 (by linarith) hk4_ge3 hk4_ge hk1_ge (by ring)
      · have hk3_ge : 1 / 3 ≤ u k3 := le_of_not_gt hk3
        have hfk23 : f k2 + f k3 ≤ 1 + x ^ 2 := by
          linarith [hrpow_pair (u k2) (u k3) hk2_ge hk3_ge hk23_edge,
            hf_high k2 hk2_ge, hf_high k3 hk3_ge]
        rw [hsum5]
        exact le_trans (show (f k + f k1 + f k2 + f k3 + f k4) / 5 ≤
          (t0 * (M0 + 2 * x ^ 4 - 1 - 2 * x ^ 2) + 0 * (M0 + x ^ 4 - 1 - x ^ 2) +
            (2 + 3 * x ^ 2)) / 5 by dsimp [t0]; linarith)
          (le_trans (hcomb_fn t0 0 ht0_0 ht0_1 le_rfl ht0_0)
            (le_max_right x (max (curveA z) (curveB z))))
  by_cases hlt : ∃ i : Fin 5, u i < 1 / 3
  · obtain ⟨k, hk⟩ := hlt; exact hsum_step k hk
  · have hall_ge : ∀ i : Fin 5, 1 / 3 ≤ u i := fun i => le_of_not_gt (fun h => hlt ⟨i, h⟩)
    have hlow_half : ∀ i : Fin 5, u i ≤ 1 / 2 →
        f i ≤ (3 - 6 * u i) * 1 + (6 * u i - 2) * x := fun i hi => by
      have hlin := rpow_affine_le_endpoints hz 1 (-3) (1 / 3) (1 / 2) (u i) (hall_ge i) hi
        (by norm_num)
      rw [show z ^ (1 + (-3 : ℝ) * (1 / 3)) = 1 by norm_num,
        show z ^ (1 + (-3 : ℝ) * (1 / 2)) = x by dsimp [x]; congr 1; norm_num,
        show ((1 / 2 : ℝ) - u i) / ((1 / 2 : ℝ) - 1 / 3) = 3 - 6 * u i by ring,
        show (u i - 1 / 3) / ((1 / 2 : ℝ) - 1 / 3) = 6 * u i - 2 by ring] at hlin
      exact le_trans (hf_high i (hall_ge i)) (by simpa [sub_eq_add_neg, neg_mul] using hlin)
    have hnei_half : ∀ i : Fin 5, ∀ m : ℝ, 1 / 3 ≤ m → m ≤ 1 / 2 → 1 - m ≤ u i →
        f i ≤ (3 - 6 * m) * x ^ 2 + (6 * m - 2) * x := fun i m hm1 hm2 hge => by
      have hmono : z ^ (1 - 3 * u i) ≤ z ^ (1 + (-3 : ℝ) * (1 - m)) :=
        Real.rpow_le_rpow_of_exponent_le hz (by linarith)
      have hlin := rpow_affine_le_endpoints hz 1 (-3) (1 / 2) (2 / 3) (1 - m)
        (by linarith) (by linarith) (by norm_num)
      rw [show z ^ (1 + (-3 : ℝ) * (1 / 2)) = x by dsimp [x]; congr 1; norm_num,
        show z ^ (1 + (-3 : ℝ) * (2 / 3)) = x ^ 2 by
          rw [hx_sq, show 1 + (-3 : ℝ) * (2 / 3) = -1 by norm_num, Real.rpow_neg_one, one_div],
        show ((2 / 3 : ℝ) - (1 - m)) / ((2 / 3 : ℝ) - 1 / 2) = 6 * m - 2 by ring,
        show ((1 - m) - 1 / 2) / ((2 / 3 : ℝ) - 1 / 2) = 3 - 6 * m by ring] at hlin
      linarith [hf_high i (hall_ge i)]
    have hsum_all_half : ∀ k : Fin 5, u k < 1 / 2 →
        (∑ j : Fin 5, f j) / 5 ≤ max x (max (curveA z) (curveB z)) := fun k hk => by
      let k1 : Fin 5 := ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
      let k2 : Fin 5 := ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩
      let k3 : Fin 5 := ⟨(k.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩
      let k4 : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
      obtain ⟨hsum5, hk1_ge, hk4_ge, hk23_edge⟩ := h5_unpack k; have hfk := hlow_half k hk.le
      have hfk1 := hnei_half k1 (u k) (hall_ge k) hk.le hk1_ge
      have hfk4 := hnei_half k4 (u k) (hall_ge k) hk.le hk4_ge; rw [hsum5]
      let t0 := 3 - 6 * u k; have ht0_0 : 0 ≤ t0 := by dsimp [t0]; linarith
      have ht0_1 : t0 ≤ 1 := by dsimp [t0]; linarith [hall_ge k]
      have hwrap : ∀ s0 s1 : ℝ, 0 ≤ s0 → s0 ≤ 1 → 0 ≤ s1 → s1 ≤ s0 →
          (5 * x + s0 * (1 + 2 * x ^ 2 - 3 * x) + s1 * (1 + x ^ 2 - 2 * x)) / 5 ≤
            max x (max (curveA z) (curveB z)) := fun s0 s1 hs00 hs01 hs10 hs1s0 =>
        le_trans (five_cycle_half_comb (curveA z) x (x ^ 2) s0 s1 hA_eq rfl hs00 hs01 hs10 hs1s0)
          (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      have hsym_half : ∀ a b d e : Fin 5, 1 / 3 ≤ u a → u a < 1 / 2 →
          1 - u a ≤ u b → 1 - u a ≤ u d → 1 - u k ≤ u d → 1 - u k ≤ u e →
          f k + f k1 + f k2 + f k3 + f k4 = f k + f d + f a + f b + f e →
          (f k + f k1 + f k2 + f k3 + f k4) / 5 ≤ max x (max (curveA z) (curveB z)) :=
        fun a b d e ha1 ha2 hab had hkd hke hperm => by
        have hfa := hlow_half a ha2.le; have hfb := hnei_half b (u a) ha1 ha2.le hab
        have hfd := hnei_half d (min (u k) (u a)) (le_min (hall_ge k) ha1)
          (le_trans (min_le_left _ _) hk.le)
          (by rcases le_total (u k) (u a) with h | h <;> simp [h, had, hkd])
        have hfe := hnei_half e (u k) (hall_ge k) hk.le hke; let ta := 3 - 6 * u a
        have hta0 : 0 ≤ ta := by dsimp [ta]; linarith
        have hta1 : ta ≤ 1 := by dsimp [ta]; linarith
        rw [hperm]; rcases le_total (u k) (u a) with hle | hle
        · rw [min_eq_left hle] at hfd
          exact le_trans (show (f k + f d + f a + f b + f e) / 5 ≤
            (5 * x + t0 * (1 + 2 * x ^ 2 - 3 * x) + ta * (1 + x ^ 2 - 2 * x)) / 5 by
            dsimp [t0, ta]; linarith) (hwrap t0 ta ht0_0 ht0_1 hta0 (by dsimp [t0, ta]; linarith))
        · rw [min_eq_right hle] at hfd
          exact le_trans (show (f k + f d + f a + f b + f e) / 5 ≤
            (5 * x + ta * (1 + 2 * x ^ 2 - 3 * x) + t0 * (1 + x ^ 2 - 2 * x)) / 5 by
            dsimp [t0, ta]; linarith) (hwrap ta t0 hta0 hta1 ht0_0 (by dsimp [t0, ta]; linarith))
      by_cases hk2 : u k2 < 1 / 2
      · have hk1_ge2 : 1 - u k2 ≤ u k1 := by
          have := hedge k1; have hm : (⟨(k1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k2 :=
            Fin.ext (by fin_cases k <;> simp [k1, k2])
          rw [hm] at this; linarith
        exact hsym_half k2 k3 k1 k4 (hall_ge k2) hk2 (by linarith) hk1_ge2 hk1_ge hk4_ge (by ring)
      · have hk2_ge : 1 / 2 ≤ u k2 := le_of_not_gt hk2
        by_cases hk3 : u k3 < 1 / 2
        · have hk4_ge3 : 1 - u k3 ≤ u k4 := by
            have := hedge k3; have hm : (⟨(k3.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k4 :=
              Fin.ext (by fin_cases k <;> simp [k3, k4])
            rw [hm] at this; linarith
          exact hsym_half k3 k2 k4 k1 (hall_ge k3) hk3 (by linarith) hk4_ge3 hk4_ge hk1_ge (by ring)
        · have hk3_ge : 1 / 2 ≤ u k3 := le_of_not_gt hk3
          have hfk2_le : f k2 ≤ x := le_trans (hf_high k2 (hall_ge k2))
            (by dsimp [x]; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith))
          have hfk3_le : f k3 ≤ x := le_trans (hf_high k3 (hall_ge k3))
            (by dsimp [x]; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith))
          exact le_trans (show (f k + f k1 + f k2 + f k3 + f k4) / 5 ≤
            (5 * x + t0 * (1 + 2 * x ^ 2 - 3 * x) + 0 * (1 + x ^ 2 - 2 * x)) / 5 by
            dsimp [t0]; linarith) (hwrap t0 0 ht0_0 ht0_1 le_rfl ht0_0)
    by_cases hlh : ∃ i : Fin 5, u i < 1 / 2
    · obtain ⟨k, hk⟩ := hlh; exact hsum_all_half k hk
    · have hall_half : ∀ i : Fin 5, 1 / 2 ≤ u i := fun i => le_of_not_gt (fun h => hlh ⟨i, h⟩)
      have hsum_le : ∑ i : Fin 5, f i ≤ 5 * x := by
        calc ∑ i : Fin 5, f i ≤ ∑ _i : Fin 5, x := Finset.sum_le_sum fun i _ =>
              le_trans (hf_high i (hall_ge i)) (by
                dsimp [x]; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith [hall_half i]))
          _ = 5 * x := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      have h5 : (∑ i : Fin 5, f i) / 5 ≤ x := by linarith
      exact le_trans h5 (le_max_left x (max (curveA z) (curveB z)))
section Witness100x30x3

/-- Arc sign function on `ℤ/20` for §19.5: `0` at `0, 10`, `1` on `11..19`, `-1` on `1..9`. -/
def arc100 (u : ℕ) : ℤ := if u % 10 = 0 then 0 else if 10 < u % 20 then 1 else -1
lemma arc100_mod20 (u : ℕ) : arc100 (u % 20) = arc100 u := by
  dsimp [arc100]; have h1 : (u % 20) % 10 = u % 10 := by omega
  have h2 : (u % 20) % 20 = u % 20 := Nat.mod_mod _ 20; rw [h1, h2]
lemma arc100_range (u : ℕ) : arc100 u = 0 ∨ arc100 u = 1 ∨ arc100 u = -1 := by
  dsimp [arc100]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

/-- Direct `100 × 30 × 3` binary witness table of §19.5 (`(ℤ/5) × (ℤ/20)`). -/
def table100 : LossTable where
  X := 100; Q := 30; A := 3; hX := by decide
  hQ := by decide
  hA := by decide
  c x' q' a' :=
    let iu := (finProdEquiv 5 20).symm x'; let jr := (finProdEquiv 5 6).symm q'
    let i := iu.1.1; let u := iu.2.1; let j := jr.1.1; let rIdx := jr.2.1
    if rIdx = 0 then if (i = j ∧ a'.1 ≠ 1) ∨ (i = (j + 1) % 5 ∧ a'.1 ≠ 0) then 1 else 0
    else
      let r := 2 * (rIdx - 1)
      if i = j then if ((a'.1 : ℤ) - arc100 ((u + 20 - r) % 20)) % 3 = 0 then 1 else 0
      else if i = (j + 1) % 5 then
        if ((a'.1 : ℤ) - arc100 ((u + 20 - (r + 1)) % 20)) % 3 = 0 then 1 else 0
      else 0
  h_bounds := fun _ _ _ => by dsimp; split_ifs <;> norm_num
  h_row_min := fun x' q' => by
    let iu := (finProdEquiv 5 20).symm x'; let jr := (finProdEquiv 5 6).symm q'
    by_cases hr : jr.2.1 = 0
    · by_cases hij : iu.1.1 = jr.1.1
      · refine ⟨⟨1, by decide⟩, ?_⟩
        have hne : iu.1.1 ≠ (jr.1.1 + 1) % 5 := by have := jr.1.2; omega
        dsimp [iu, jr] at hr hne; dsimp; simp [hr, hne]
      · refine ⟨⟨0, by decide⟩, ?_⟩
        dsimp [iu, jr] at hr hij; dsimp; simp [hr, hij]
    · have ha_ex : ∀ v : ℤ, ∃ a : Fin 3, ((a.1 : ℤ) - v) % 3 ≠ 0 := by
        intro v; by_cases h0 : ((0 : ℤ) - v) % 3 ≠ 0
        · exact ⟨⟨0, by decide⟩, h0⟩
        · refine ⟨⟨1, by decide⟩, ?_⟩; have h0e : (-v) % 3 = 0 := by simpa using h0
          dsimp; omega
      by_cases hij : iu.1.1 = jr.1.1
      · obtain ⟨a, ha⟩ := ha_ex (arc100 ((iu.2.1 + 20 - 2 * (jr.2.1 - 1)) % 20))
        refine ⟨a, ?_⟩; dsimp [iu, jr] at hr hij ha
        dsimp; simp only [hr, hij, ↓reduceIte, ha]
      · by_cases hij1 : iu.1.1 = (jr.1.1 + 1) % 5
        · obtain ⟨a, ha⟩ := ha_ex (arc100 ((iu.2.1 + 20 - (2 * (jr.2.1 - 1) + 1)) % 20))
          refine ⟨a, ?_⟩
          have hne : (((finProdEquiv 5 6).symm q').1.1 + 1) % 5 ≠
              ((finProdEquiv 5 6).symm q').1.1 := by
            have := ((finProdEquiv 5 6).symm q').1.2; omega
          dsimp [iu, jr] at hr hij1 ha
          dsimp; simp only [hr, hij1, hne, ↓reduceIte, ha]
        · refine ⟨⟨0, by decide⟩, ?_⟩
          dsimp [iu, jr] at hr hij hij1; dsimp; simp [hr, hij, hij1]
lemma table100_X : table100.X = 100 := rfl
lemma table100_Q : table100.Q = 30 := rfl
lemma table100_A : table100.A = 3 := rfl
lemma table100_c_apply (x' : Fin table100.X) (q' : Fin table100.Q)
    (a' : Fin table100.A) :
    table100.c x' q' a' =
      let iu := (finProdEquiv 5 20).symm (Fin.cast table100_X x')
      let jr := (finProdEquiv 5 6).symm (Fin.cast table100_Q q')
      let i := iu.1.1; let u := iu.2.1; let j := jr.1.1; let rIdx := jr.2.1
      if rIdx = 0 then
        if (i = j ∧ a'.1 ≠ 1) ∨ (i = (j + 1) % 5 ∧ a'.1 ≠ 0) then 1 else 0
      else
        let r := 2 * (rIdx - 1)
        if i = j then
          if ((a'.1 : ℤ) - arc100 ((u + 20 - r) % 20)) % 3 = 0 then 1 else 0
        else if i = (j + 1) % 5 then
          if ((a'.1 : ℤ) - arc100 ((u + 20 - (r + 1)) % 20)) % 3 = 0 then 1 else 0
        else 0 := rfl
lemma table100_edge_charge (i : Fin 5) (u : Fin 20) (j : Fin 5) (a : Fin 3) :
    table100.c (finProdEquiv 5 20 (i, u)) (finProdEquiv 5 6 (j, 0)) a =
      if (i.1 = j.1 ∧ a.1 ≠ 1) ∨ (i.1 = (j.1 + 1) % 5 ∧ a.1 ≠ 0) then 1 else 0 := by
  dsimp [table100]
  rw [(finProdEquiv 5 20).symm_apply_apply, (finProdEquiv 5 6).symm_apply_apply]; simp
private lemma table100_mark_sep_residue (u v w : ℕ) (hu : u < 20) (hv : v < 20) (hw : w < 20)
    (huv : u < v) (hvw : v < w) :
    ∃ x ∈ ({u, v, w} : Finset ℕ), ∃ y z : ℕ, {x, y, z} = ({u, v, w} : Finset ℕ) ∧
      (y + 20 - x) % 20 ≤ 9 ∧ 11 ≤ (z + 20 - x) % 20 ∧ (z + 20 - x) % 20 ≤ 19 ∧
      (1 ≤ (y + 20 - x) % 20) := by
  let d1 := v - u; let d2 := w - v
  let d3 := 20 + u - w; have hd_sum : d1 + d2 + d3 = 20 := by dsimp [d1, d2, d3]; omega
  by_cases h1 : d1 ≤ 9 ∧ d3 ≤ 9
  · refine ⟨u, by simp, v, w, by simp, by dsimp [d1] at h1; omega,
      by dsimp [d3] at h1; omega, by dsimp [d3] at h1; omega, by dsimp [d1] at h1; omega⟩
  · by_cases h2 : d1 ≤ 9 ∧ d2 ≤ 9
    · have hset2 : ({v, w, u} : Finset ℕ) = {u, v, w} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      refine ⟨v, by simp, w, u, hset2, by dsimp [d2] at h2; omega,
        by dsimp [d1] at h2; omega, by dsimp [d1] at h2; omega, by dsimp [d2] at h2; omega⟩
    · have h3 : d2 ≤ 9 ∧ d3 ≤ 9 := by dsimp [d1, d2, d3] at *; omega
      have hset3 : ({w, u, v} : Finset ℕ) = {u, v, w} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      refine ⟨w, by simp, u, v, hset3, by dsimp [d3] at h3; omega,
        by dsimp [d2] at h3; omega, by dsimp [d2] at h3; omega, by dsimp [d3] at h3; omega⟩
private lemma arc100_cut_distinct (k : ℕ) (hk : k < 10) (x y z : ℕ)
    (hx : x < 20) (hy : y < 20) (hz : z < 20) (hxk : x % 10 = k)
    (hy_lo : 1 ≤ (y + 20 - x) % 20) (hy_hi : (y + 20 - x) % 20 ≤ 9)
    (hz_lo : 11 ≤ (z + 20 - x) % 20) (_hz_hi : (z + 20 - x) % 20 ≤ 19) :
    arc100 ((x + 20 - k) % 20) ≠ arc100 ((y + 20 - k) % 20) ∧
    arc100 ((x + 20 - k) % 20) ≠ arc100 ((z + 20 - k) % 20) ∧
    arc100 ((y + 20 - k) % 20) ≠ arc100 ((z + 20 - k) % 20) := by
  have hx0 : ((x + 20 - k) % 20) % 10 = 0 := by omega
  have ha_x : arc100 ((x + 20 - k) % 20) = 0 := by dsimp [arc100]; simp [hx0]
  have hy_cases : x < 10 ∨ 10 ≤ x := by { omega }; rcases hy_cases with hx10 | hx10
  · have hxk_eq : k = x := by omega
    have hy10 : 1 ≤ (y + 20 - k) % 20 ∧ (y + 20 - k) % 20 ≤ 9 := by omega
    have hz10 : 11 ≤ (z + 20 - k) % 20 ∧ (z + 20 - k) % 20 ≤ 19 := by omega
    have ha_y : arc100 ((y + 20 - k) % 20) = -1 := by
      dsimp [arc100]; have h1 : (y + 20 - k) % 10 ≠ 0 := by omega
      have h2 : ¬ 10 < (y + 20 - k) % 20 := by { omega }; simp [h1, h2]
    have ha_z : arc100 ((z + 20 - k) % 20) = 1 := by
      dsimp [arc100]; have h1 : (z + 20 - k) % 10 ≠ 0 := by omega
      have h2 : 10 < (z + 20 - k) % 20 := by { omega }; simp [h1, h2]
    rw [ha_x, ha_y, ha_z]; norm_num
  · have hxk_eq : k + 10 = x := by omega
    have hy10 : 11 ≤ (y + 20 - k) % 20 ∧ (y + 20 - k) % 20 ≤ 19 := by omega
    have hz10 : 1 ≤ (z + 20 - k) % 20 ∧ (z + 20 - k) % 20 ≤ 9 := by omega
    have ha_y : arc100 ((y + 20 - k) % 20) = 1 := by
      dsimp [arc100]; have h1 : (y + 20 - k) % 10 ≠ 0 := by omega
      have h2 : 10 < (y + 20 - k) % 20 := by { omega }; simp [h1, h2]
    have ha_z : arc100 ((z + 20 - k) % 20) = -1 := by
      dsimp [arc100]; have h1 : (z + 20 - k) % 10 ≠ 0 := by omega
      have h2 : ¬ 10 < (z + 20 - k) % 20 := by { omega }; simp [h1, h2]
    rw [ha_x, ha_y, ha_z]; norm_num
lemma one_letter_two_point_lb (T : LossTable) (w1 w2 : Fin T.X) (hne : w1 ≠ w2)
    (c1 c2 rhs : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hcs : c1 + c2 = 1)
    (q : Fin T.Q) (l : Word T.X (1 : ℕ+).1 → ℝ) (hl : IsUpperVector T 1 l)
    (hact : ∀ a : Fin T.A, rhs ≤ c1 * (T.c w1 q a : ℝ) + c2 * (T.c w2 q a : ℝ)) :
    rhs ≤ c1 * l (fun _ => w1) + c2 * l (fun _ => w2) := by
  classical
  let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X := ⟨fun w => w 0, fun x _ => x,
    fun w => funext fun t => (word_pnat1_eq0 w t).symm, fun _ => rfl⟩
  let m0 : Fin T.X → ℝ := fun x => if x = w1 then c1 else if x = w2 then c2 else 0
  let μ : Word T.X (1 : ℕ+).1 → ℝ := fun w => m0 (w 0)
  have hμ : IsProbDist μ := ⟨fun w => by dsimp [μ, m0]; split_ifs <;> linarith, by
    refine (Fintype.sum_equiv e1 _ m0 (fun _ => rfl)).trans ?_
    calc ∑ x : Fin T.X, m0 x = ∑ x : Fin T.X, ((if x = w1 then c1 else 0) +
          if x = w2 then c2 else 0) := Finset.sum_congr rfl fun x _ => by
            dsimp [m0]; by_cases h1 : x = w1
            · subst h1; simp [hne]
            · by_cases h2 : x = w2
              · subst h2; simp [hne.symm]
              · simp [h1, h2]
      _ = c1 + c2 := by rw [Finset.sum_add_distrib]; simp
      _ = 1 := hcs⟩
  have hupp := hl.2.2 μ hμ; rw [ch05_fin_sum_pnat_one] at hupp
  have hm_eq : (fun x0 : Fin T.X => ∑ w : Word T.X (1 : ℕ+).1, if w 0 = x0 then μ w else 0) =
      m0 := by
    ext x0; exact (Fintype.sum_equiv e1 _ (fun x => if x = x0 then m0 x else 0)
      (fun _ => rfl)).trans (by simp)
  have hg_le : rhs ≤ g T (fun x0 => ∑ w, if w 0 = x0 then μ w else 0) := by
    rw [hm_eq]; refine le_trans ?_ (Finset.le_sup' (fun q' => h_q T _ q') (Finset.mem_univ q))
    refine Finset.le_inf' (fin_univ_nonempty T.hA) _ fun a _ => ?_
    have hsum : ∑ x : Fin T.X, m0 x * (T.c x q a : ℝ) =
        c1 * (T.c w1 q a : ℝ) + c2 * (T.c w2 q a : ℝ) := by
      calc ∑ x : Fin T.X, m0 x * (T.c x q a : ℝ) =
            ∑ x : Fin T.X, ((if x = w1 then c1 * (T.c w1 q a : ℝ) else 0) +
              if x = w2 then c2 * (T.c w2 q a : ℝ) else 0) := Finset.sum_congr rfl fun x _ => by
            dsimp [m0]; by_cases h1 : x = w1
            · subst h1; simp [hne]
            · by_cases h2 : x = w2
              · subst h2; simp [hne.symm]
              · simp [h1, h2]
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [hsum]; exact hact a
  have hrhs : ∑ w : Word T.X (1 : ℕ+).1, μ w * l w =
      c1 * l (fun _ => w1) + c2 * l (fun _ => w2) := by
    refine (Fintype.sum_equiv e1 _ (fun x => m0 x * l (fun _ => x)) (fun w => by
      dsimp [μ, e1]; congr 2; funext t; rw [word_pnat1_eq0 w t])).trans ?_
    calc ∑ x : Fin T.X, m0 x * l (fun _ => x) =
          ∑ x : Fin T.X, ((if x = w1 then c1 * l (fun _ => w1) else 0) +
            if x = w2 then c2 * l (fun _ => w2) else 0) := Finset.sum_congr rfl fun x _ => by
          dsimp [m0]; by_cases h1 : x = w1
          · subst h1; simp [hne]
          · by_cases h2 : x = w2
            · subst h2; simp [hne.symm]
            · simp [h1, h2]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  linarith
private lemma one_letter_three_point_lb (T : LossTable) (w1 w2 w3 : Fin T.X)
    (_h12 : w1 ≠ w2) (_h13 : w1 ≠ w3) (_h23 : w2 ≠ w3) (q : Fin T.Q)
    (l : Word T.X (1 : ℕ+).1 → ℝ) (hl : IsUpperVector T 1 l)
    (hact : ∀ a : Fin T.A, 1 ≤ (T.c w1 q a : ℝ) + (T.c w2 q a : ℝ) + (T.c w3 q a : ℝ)) :
    1 ≤ l (fun _ => w1) + l (fun _ => w2) + l (fun _ => w3) := by
  classical
  let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X := ⟨fun w => w 0, fun x _ => x,
    fun w => funext fun t => (word_pnat1_eq0 w t).symm, fun _ => rfl⟩
  let m0 : Fin T.X → ℝ := fun x =>
    (if x = w1 then 1 / 3 else 0) + (if x = w2 then 1 / 3 else 0) + (if x = w3 then 1 / 3 else 0)
  let μ : Word T.X (1 : ℕ+).1 → ℝ := fun w => m0 (w 0)
  have hm0_nn : ∀ x, 0 ≤ m0 x := fun x => by dsimp [m0]; split_ifs <;> norm_num
  have hμ : IsProbDist μ := ⟨fun w => hm0_nn (w 0),
    (Fintype.sum_equiv e1 _ m0 (fun _ => rfl)).trans (by
      dsimp [m0]; simp_rw [Finset.sum_add_distrib]; simp; norm_num)⟩
  have hupp := hl.2.2 μ hμ; rw [ch05_fin_sum_pnat_one] at hupp
  have hm_eq : (fun x0 : Fin T.X => ∑ w : Word T.X (1 : ℕ+).1, if w 0 = x0 then μ w else 0) =
      m0 := by
    ext x0; exact (Fintype.sum_equiv e1 _ (fun x => if x = x0 then m0 x else 0)
      (fun _ => rfl)).trans (by simp)
  have hg_le : (1 / 3 : ℝ) ≤ g T (fun x0 => ∑ w, if w 0 = x0 then μ w else 0) := by
    rw [hm_eq]; refine le_trans ?_ (Finset.le_sup' (fun q' => h_q T _ q') (Finset.mem_univ q))
    refine Finset.le_inf' (fin_univ_nonempty T.hA) _ fun a _ => ?_
    have hsum : ∑ x : Fin T.X, m0 x * (T.c x q a : ℝ) =
        (1 / 3 : ℝ) * ((T.c w1 q a : ℝ) + (T.c w2 q a : ℝ) + (T.c w3 q a : ℝ)) := by
      dsimp [m0]; simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]; simp; ring
    rw [hsum]; linarith [hact a]
  have hrhs : ∑ w : Word T.X (1 : ℕ+).1, μ w * l w =
      (1 / 3 : ℝ) * (l (fun _ => w1) + l (fun _ => w2) + l (fun _ => w3)) := by
    refine (Fintype.sum_equiv e1 _ (fun x => m0 x * l (fun _ => x)) (fun w => by
      dsimp [μ, e1]; congr 2; funext t; rw [word_pnat1_eq0 w t])).trans ?_
    dsimp [m0]; simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]; simp; ring
  linarith
private lemma fin3_arc100_cover (a : Fin 3) (v1 v2 v3 : ℤ)
    (hv1 : v1 = 0 ∨ v1 = 1 ∨ v1 = -1) (hv2 : v2 = 0 ∨ v2 = 1 ∨ v2 = -1)
    (hv3 : v3 = 0 ∨ v3 = 1 ∨ v3 = -1) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    (1 : ℝ) ≤ (if ((a.1 : ℤ) - v1) % 3 = 0 then 1 else 0) +
      (if ((a.1 : ℤ) - v2) % 3 = 0 then 1 else 0) +
      (if ((a.1 : ℤ) - v3) % 3 = 0 then 1 else 0) := by
  rcases hv1 with h1 | h1 | h1 <;> rcases hv2 with h2 | h2 | h2 <;>
    rcases hv3 with h3 | h3 | h3
  all_goals first
    | exact absurd (h1.trans h2.symm) h12 | exact absurd (h1.trans h3.symm) h13
    | exact absurd (h2.trans h3.symm) h23 | (fin_cases a <;> simp [h1, h2, h3])
private lemma table100_three_mark_sep (i : Fin 5) (a b c : Fin 20)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (l : Fin 100 → ℝ) (hl : IsUpperVector table100 1 (fun w => l ⟨(w 0).1, (w 0).2⟩)) :
    1 ≤ l (finProdEquiv 5 20 (i, a)) + l (finProdEquiv 5 20 (i, b)) +
      l (finProdEquiv 5 20 (i, c)) := by
  classical
  let S3 : Finset ℕ := {a.1, b.1, c.1}
  have hS3_card : S3.card = 3 := by
    have h1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h); have h2 : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
    have h3 : a.1 ≠ c.1 := fun h => hac (Fin.ext h); simp [S3, h1, h2, h3]
  let sorted := S3.sort (· ≤ ·)
  have hlen : sorted.length = 3 := by rw [Finset.length_sort, hS3_card]
  let s0 := sorted[0]'(by omega); let s1 := sorted[1]'(by omega); let s2 := sorted[2]'(by omega)
  have hmem : ∀ s ∈ sorted, s ∈ S3 := fun s hs => (Finset.mem_sort _).mp hs
  have hmem_lt : ∀ t ∈ S3, t < 20 := fun t ht => by
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> [exact a.2; exact b.2; exact c.2]
  have hs0_lt : s0 < 20 := hmem_lt s0 (hmem _ (List.getElem_mem _))
  have hs1_lt : s1 < 20 := hmem_lt s1 (hmem _ (List.getElem_mem _))
  have hs2_lt : s2 < 20 := hmem_lt s2 (hmem _ (List.getElem_mem _))
  have hnd : sorted.Nodup := Finset.sort_nodup S3 (· ≤ ·)
  have hlenS : (S3.sort (· ≤ ·)).length = 3 := hlen
  have hle01 : s0 ≤ s1 := List.pairwise_iff_getElem.mp (Finset.pairwise_sort S3 (· ≤ ·))
    0 1 (by omega) (by omega) (by omega)
  have hle12 : s1 ≤ s2 := List.pairwise_iff_getElem.mp (Finset.pairwise_sort S3 (· ≤ ·))
    1 2 (by omega) (by omega) (by omega)
  have hne01 : s0 ≠ s1 := (List.nodup_iff_injective_getElem.mp hnd).ne
    (mt (congrArg Fin.val) (by norm_num) : (⟨0, by omega⟩ : Fin sorted.length) ≠ ⟨1, by omega⟩)
  have hne12 : s1 ≠ s2 := (List.nodup_iff_injective_getElem.mp hnd).ne
    (mt (congrArg Fin.val) (by norm_num) : (⟨1, by omega⟩ : Fin sorted.length) ≠ ⟨2, by omega⟩)
  obtain ⟨x, hx_m, y, z, hxyz, hy1, hz1, hz2, hy0⟩ :=
    table100_mark_sep_residue s0 s1 s2 hs0_lt hs1_lt hs2_lt (lt_of_le_of_ne hle01 hne01)
      (lt_of_le_of_ne hle12 hne12)
  have hset_eq : ({s0, s1, s2} : Finset ℕ) = S3 := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact hmem _ (List.getElem_mem _)
    · rw [hS3_card]; simp [hne01, hne12, show s0 ≠ s2 from fun h => by omega]
  rw [hset_eq] at hxyz; have hx_lt : x < 20 := hmem_lt x (by rw [← hxyz]; simp)
  have hy_lt : y < 20 := hmem_lt y (by rw [← hxyz]; simp)
  have hz_lt : z < 20 := hmem_lt z (by rw [← hxyz]; simp); let k := x % 10
  have hk : k < 10 := Nat.mod_lt x (by decide)
  obtain ⟨hxy, hxz, hyz⟩ := arc100_cut_distinct k hk x y z hx_lt hy_lt hz_lt rfl hy0 hy1 hz1 hz2
  have hq_ex : ∃ q : Fin table100.Q, ∀ u : Fin 20,
      (fun a' : Fin table100.A => (table100.c (finProdEquiv 5 20 (i, u)) q a' : ℝ)) =
      fun a' : Fin table100.A =>
        if ((a'.1 : ℤ) - arc100 ((u.1 + 20 - k) % 20)) % 3 = 0 then 1 else 0 := by
    by_cases heven : k % 2 = 0
    · let rIdx : Fin 6 := ⟨k / 2 + 1, by omega⟩
      refine ⟨finProdEquiv 5 6 (i, rIdx), fun u => ?_⟩; ext a'; dsimp [table100]
      rw [(finProdEquiv 5 20).symm_apply_apply, (finProdEquiv 5 6).symm_apply_apply]
      have hne0 : rIdx.1 ≠ 0 := by dsimp [rIdx]; omega
      have h2k : 2 * (rIdx.1 - 1) = k := by dsimp [rIdx]; omega
      simp [hne0, h2k]; split_ifs <;> norm_num
    · let j : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
      let rIdx : Fin 6 := ⟨(k - 1) / 2 + 1, by omega⟩
      refine ⟨finProdEquiv 5 6 (j, rIdx), fun u => ?_⟩; ext a'; dsimp [table100]
      rw [(finProdEquiv 5 20).symm_apply_apply, (finProdEquiv 5 6).symm_apply_apply]
      have hne0 : rIdx.1 ≠ 0 := by dsimp [rIdx]; omega
      have hne_jj1 : (j.1 + 1) % 5 ≠ j.1 := by have := j.2; omega
      have heq_ij1 : i.1 = (j.1 + 1) % 5 := by dsimp [j]; omega
      have h2k1 : 2 * (rIdx.1 - 1) + 1 = k := by dsimp [rIdx]; omega
      simp [hne0, hne_jj1, heq_ij1, h2k1]; split_ifs <;> norm_num
  obtain ⟨q, hq_eq⟩ := hq_ex; let xF : Fin 20 := ⟨x, hx_lt⟩
  let yF : Fin 20 := ⟨y, hy_lt⟩; let zF : Fin 20 := ⟨z, hz_lt⟩
  have hxy_F : xF ≠ yF := fun h =>
    hxy (congrArg (fun t => arc100 ((t + 20 - k) % 20)) (Fin.ext_iff.mp h))
  have hxz_F : xF ≠ zF := fun h =>
    hxz (congrArg (fun t => arc100 ((t + 20 - k) % 20)) (Fin.ext_iff.mp h))
  have hyz_F : yF ≠ zF := fun h =>
    hyz (congrArg (fun t => arc100 ((t + 20 - k) % 20)) (Fin.ext_iff.mp h))
  let px : Fin table100.X := finProdEquiv 5 20 (i, xF)
  let py : Fin table100.X := finProdEquiv 5 20 (i, yF)
  let pz : Fin table100.X := finProdEquiv 5 20 (i, zF)
  have hx1 : px ≠ py := fun h => hxy_F (Prod.ext_iff.mp
    ((finProdEquiv 5 20).injective (Fin.ext (congrArg Fin.val h)))).2
  have hx2 : px ≠ pz := fun h => hxz_F (Prod.ext_iff.mp
    ((finProdEquiv 5 20).injective (Fin.ext (congrArg Fin.val h)))).2
  have hx3 : py ≠ pz := fun h => hyz_F (Prod.ext_iff.mp
    ((finProdEquiv 5 20).injective (Fin.ext (congrArg Fin.val h)))).2
  have hsum_xyz := one_letter_three_point_lb table100 px py pz hx1 hx2 hx3 q _ hl fun a' => by
    have hqa := congrFun (hq_eq xF) a'; have hqb := congrFun (hq_eq yF) a'
    have hqc := congrFun (hq_eq zF) a'
    change (table100.c px q a' : ℝ) = _ at hqa; change (table100.c py q a' : ℝ) = _ at hqb
    change (table100.c pz q a' : ℝ) = _ at hqc
    rw [hqa, hqb, hqc]; dsimp [xF, yF, zF] at hqa hqb hqc
    exact fin3_arc100_cover ⟨a'.1, a'.2⟩ _ _ _ (arc100_range _) (arc100_range _)
      (arc100_range _) hxy hxz hyz
  have hfinset : ({xF, yF, zF} : Finset (Fin 20)) = {a, b, c} := by
    ext t; have ht : t.1 ∈ ({x, y, z} : Finset ℕ) ↔ t.1 ∈ ({a.1, b.1, c.1} : Finset ℕ) := by
      rw [hxyz]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ht ⊢; exact ht
  have hs1 : ∑ t ∈ ({xF, yF, zF} : Finset (Fin 20)), l (finProdEquiv 5 20 (i, t)) =
      l (finProdEquiv 5 20 (i, xF)) + l (finProdEquiv 5 20 (i, yF)) +
        l (finProdEquiv 5 20 (i, zF)) := by
    rw [Finset.sum_insert (by simp [hxy_F, hxz_F]), Finset.sum_insert (by simp [hyz_F]),
      Finset.sum_singleton]; ring
  have hs2 : ∑ t ∈ ({a, b, c} : Finset (Fin 20)), l (finProdEquiv 5 20 (i, t)) =
      l (finProdEquiv 5 20 (i, a)) + l (finProdEquiv 5 20 (i, b)) +
        l (finProdEquiv 5 20 (i, c)) := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]; ring
  have hset_abc : l (finProdEquiv 5 20 (i, xF)) + l (finProdEquiv 5 20 (i, yF)) +
      l (finProdEquiv 5 20 (i, zF)) =
      l (finProdEquiv 5 20 (i, a)) + l (finProdEquiv 5 20 (i, b)) +
        l (finProdEquiv 5 20 (i, c)) := by
    rw [← hs1, ← hs2, hfinset]
  dsimp [px, py, pz] at hsum_xyz; linarith
private lemma table100_edge_sep (i : Fin 5) (a : Fin 20) (b : Fin 20)
    (l : Fin 100 → ℝ) (hl : IsUpperVector table100 1 (fun w => l ⟨(w 0).1, (w 0).2⟩)) :
    1 ≤ l (finProdEquiv 5 20 (i, a)) +
      l (finProdEquiv 5 20 (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, b)) := by
  let i1 : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
  let wa : Fin table100.X := finProdEquiv 5 20 (i, a)
  let wb : Fin table100.X := finProdEquiv 5 20 (i1, b)
  have hne_i : i ≠ i1 := fun h => by have := Fin.ext_iff.mp h; dsimp [i1] at this; omega
  have hne_w : wa ≠ wb := fun h => hne_i (Prod.ext_iff.mp
    ((finProdEquiv 5 20).injective (Fin.ext (congrArg Fin.val h)))).1
  let q : Fin table100.Q := finProdEquiv 5 6 (i, 0)
  have hlb := one_letter_two_point_lb table100 wa wb hne_w (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) q _ hl fun act => by
    have ha_c := table100_edge_charge i a i act; have hb_c := table100_edge_charge i1 b i act
    change table100.c wa q act = _ at ha_c; change table100.c wb q act = _ at hb_c
    rw [ha_c, hb_c]; have hi1_ne : i1.1 ≠ i.1 := fun h => hne_i (Fin.ext h.symm)
    have hi_ne : i.1 ≠ (i.1 + 1) % 5 := by have := i.2; omega
    simp only [show i1.1 = (i.1 + 1) % 5 from rfl, hi_ne, hi_ne.symm]; fin_cases act <;> norm_num
  dsimp [wa, wb] at hlb; linarith
lemma V_b_ge_avg_of_upperVectors (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s)
    {m : ℕ} (hm : 0 < m) (ls : Fin m → Word T.X b.1 → ℝ) (hls : ∀ k, IsUpperVector T b (ls k))
    (c : ℝ) (hc : ∀ u : Word T.X b.1, c ≤ (∑ k : Fin m, (2 : ℝ) ^ (-s * ls k u)) / (m : ℝ)) :
    c ≤ V_b T b s := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hne : { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
      v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } }.Nonempty := by
    obtain ⟨P0, hP0⟩ := exists_optimal_prior_V_b T b hs; exact ⟨_, P0, hP0.1, rfl⟩
  unfold V_b; refine le_csInf hne ?_; rintro v ⟨P, hP, rfl⟩
  have hbdd : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
    refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
    calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP.1 u))
      _ = 1 := by simp [hP.2]
  have havg_le : (∑ k : Fin m, ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * ls k u)) / (m : ℝ) ≤
      sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
    rw [div_le_iff₀ hmR]
    calc ∑ k : Fin m, ∑ u, P u * (2 : ℝ) ^ (-s * ls k u)
        ≤ ∑ _k : Fin m, sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
            w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } :=
          Finset.sum_le_sum (fun k _ => le_csSup hbdd ⟨ls k, hls k, rfl⟩)
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
  refine le_trans ?_ havg_le; rw [Finset.sum_comm, umt2_sum_div]
  calc c = ∑ u : Word T.X b.1, P u * c := by rw [← Finset.sum_mul, hP.2, one_mul]
    _ ≤ ∑ u : Word T.X b.1, P u * ((∑ k : Fin m, (2 : ℝ) ^ (-s * ls k u)) / (m : ℝ)) :=
        Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hc u) (hP.1 u))
    _ = ∑ u : Word T.X b.1, (∑ k : Fin m, P u * (2 : ℝ) ^ (-s * ls k u)) / (m : ℝ) := by
        refine Finset.sum_congr rfl (fun u _ => ?_); rw [mul_div_assoc', Finset.mul_sum]
private lemma two_rpow_mul_z (b : ℕ) (s t : ℝ) :
    ((2 : ℝ) ^ (s / 3)) ^ (b : ℝ) * (2 : ℝ) ^ (-s * t) =
      ((2 : ℝ) ^ (s / 3)) ^ ((b : ℝ) - 3 * t) := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1; ring
lemma z_mul_neg_s_half (s : ℝ) :
    (2 : ℝ) ^ (s / 3) * (2 : ℝ) ^ (-s * (1 / 2 : ℝ)) = ((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)) := by
  have h := two_rpow_mul_z 1 s (1 / 2); simp only [Nat.cast_one, Real.rpow_one] at h
  rw [h, show (1 : ℝ) - 3 * (1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
lemma z_mul_neg_s_13 (s : ℝ) :
    (2 : ℝ) ^ (s / 3) * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) = 1 := by
  have h := two_rpow_mul_z 1 s (1 / 3); simp only [Nat.cast_one, Real.rpow_one] at h
  rw [h, show (1 : ℝ) - 3 * (1 / 3 : ℝ) = 0 by norm_num, Real.rpow_zero]
lemma z_mul_neg_s_23 (s : ℝ) :
    (2 : ℝ) ^ (s / 3) * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) = 1 / (2 : ℝ) ^ (s / 3) := by
  have h := two_rpow_mul_z 1 s (2 / 3); simp only [Nat.cast_one, Real.rpow_one] at h
  rw [h, show (1 : ℝ) - 3 * (2 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
lemma z_mul_neg_s (s : ℝ) :
    (2 : ℝ) ^ (s / 3) * (2 : ℝ) ^ (-s) = 1 / ((2 : ℝ) ^ (s / 3)) ^ 2 := by
  have h := two_rpow_mul_z 1 s 1; simp only [Nat.cast_one, Real.rpow_one, mul_one] at h
  rw [h, show (1 : ℝ) - 3 = -2 by norm_num, Real.rpow_neg (by positivity), inv_eq_one_div,
    show ((2 : ℝ) ^ (s / 3)) ^ (2 : ℝ) = ((2 : ℝ) ^ (s / 3)) ^ 2 by norm_cast]
lemma z2_mul_neg_s_23 (s : ℝ) :
    ((2 : ℝ) ^ (s / 3)) ^ 2 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) = 1 := by
  have h := two_rpow_mul_z 2 s (2 / 3); simp only [Nat.cast_ofNat] at h
  rw [show ((2 : ℝ) ^ (s / 3)) ^ 2 = ((2 : ℝ) ^ (s / 3)) ^ (2 : ℝ) by norm_cast, h,
    show (2 : ℝ) - 3 * (2 / 3 : ℝ) = 0 by norm_num, Real.rpow_zero]
lemma z2_mul_neg_s_43 (s : ℝ) :
    ((2 : ℝ) ^ (s / 3)) ^ 2 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ)) = 1 / ((2 : ℝ) ^ (s / 3)) ^ 2 := by
  have h := two_rpow_mul_z 2 s (4 / 3); simp only [Nat.cast_ofNat] at h
  rw [show ((2 : ℝ) ^ (s / 3)) ^ 2 = ((2 : ℝ) ^ (s / 3)) ^ (2 : ℝ) by norm_cast, h,
    show (2 : ℝ) - 3 * (4 / 3 : ℝ) = -2 by norm_num, Real.rpow_neg (by positivity),
    inv_eq_one_div, show ((2 : ℝ) ^ (s / 3)) ^ (2 : ℝ) = ((2 : ℝ) ^ (s / 3)) ^ 2 by norm_cast]
lemma fin5_gap2_filter_card (x : Fin 5) :
    (Finset.univ.filter (fun k : Fin 5 => x.1 = k.1 ∨ x.1 = (k.1 + 2) % 5)).card = 2 := by
  fin_cases x <;> decide
lemma curveB_sq_le_Vb2 (T : LossTable) (s : ℝ) (hs : 0 ≤ s)
    (hB : curveB ((2 : ℝ) ^ (s / 3)) ≤ (2 : ℝ) ^ (s / 3) * V_b T 1 s) :
    curveB ((2 : ℝ) ^ (s / 3)) ^ 2 ≤ ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b T 2 s := by
  have hsup := V_b_supermultiplicative T 2 hs
  have hsq : curveB ((2 : ℝ) ^ (s / 3)) ^ 2 ≤ ((2 : ℝ) ^ (s / 3) * V_b T 1 s) ^ 2 :=
    pow_le_pow_left₀ (by dsimp [curveB]; positivity) hB 2
  have hV2 : ((2 : ℝ) ^ (s / 3) * V_b T 1 s) ^ 2 ≤ ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b T 2 s := by
    calc ((2 : ℝ) ^ (s / 3) * V_b T 1 s) ^ 2 = ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b T 1 s ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b T 2 s :=
          mul_le_mul_of_nonneg_left (by simpa [ch05_pnat_two_val] using hsup) (by positivity)
  exact le_trans hsq hV2
lemma two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  unfold log2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', Real.exp_log hx]
private lemma curveB0_poly_bound {z : ℝ} (hz : 1 ≤ z) :
    (z + 19 * z ^ (-(1 / 2 : ℝ))) / 20 ≤ max 1 (curveB0 z) := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz; let r := z ^ (1 / 2 : ℝ)
  have hr_ge1 : 1 ≤ r := Real.one_le_rpow hz (by norm_num)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  have hr2 : r ^ 2 = z := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
  have hr_inv : z ^ (-(1 / 2 : ℝ)) = 1 / r := by
    dsimp [r]; rw [Real.rpow_neg hz_pos.le, inv_eq_one_div]
  by_cases hz9 : z ≤ 9
  · refine le_trans ?_ (le_max_left _ _)
    have hr3 : r ≤ 3 := by { nlinarith }; have hpoly : r ^ 3 - 20 * r + 19 ≤ 0 := by
      have hfac : r ^ 3 - 20 * r + 19 = (r - 1) * (r ^ 2 + r - 19) := by { ring }; rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    rw [hr_inv, ← hr2]; have hmul : (r ^ 2 + 19 * (1 / r)) * r = r ^ 3 + 19 := by field [hr_pos.ne']
    have hdiv : r ^ 2 + 19 * (1 / r) ≤ 20 := by rw [← mul_le_mul_iff_left₀ hr_pos, hmul]; linarith
    linarith
  · have hz_gt9 : 9 ≤ z := le_of_not_ge hz9
    refine le_trans ?_ (le_max_right _ _); have hr3 : 3 ≤ r := by nlinarith
    have hr3_ge27 : 27 ≤ r ^ 3 := by nlinarith
    have hr6 : r ^ 6 = z ^ 3 := by have : r ^ 6 = (r ^ 2) ^ 3 := by { ring }; rw [this, hr2]
    have hpoly : 0 ≤ r ^ 6 - 19 * r ^ 3 + 18 := by
      have hfac : r ^ 6 - 19 * r ^ 3 + 18 = (r ^ 3 - 1) * (r ^ 3 - 18) := by { ring }; rw [hfac]
      exact mul_nonneg (by linarith) (by linarith)
    rw [hr_inv]; dsimp [curveB0]; have h_eq : (z + 9 / z ^ 2) / 10 - (z + 19 * (1 / r)) / 20 =
        (r ^ 6 - 19 * r ^ 3 + 18) / (20 * r ^ 4) := by
      have h4 : r ^ 4 = z ^ 2 := by have : r ^ 4 = (r ^ 2) ^ 2 := by { ring }; rw [this, hr2]
      rw [← h4, ← hr2]; field [hr_pos.ne']
    have hnn : 0 ≤ (r ^ 6 - 19 * r ^ 3 + 18) / (20 * r ^ 4) := div_nonneg hpoly (by positivity)
    linarith
lemma rpow_curveB0_le {z t : ℝ} (hz : 1 ≤ z) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (z ^ (1 - 3 * t) + 9 * z ^ (-2 + 6 * t)) / 10 ≤ (1 - 3 * t) * curveB0 z + 3 * t := by
  have hz_pos : 0 < z := by linarith
  have hc1 := rpow_affine_le_endpoints hz 1 (-3) 0 (1 / 3) t ht0 ht1 (by norm_num)
  have hc2 := rpow_affine_le_endpoints hz (-2) 6 0 (1 / 3) t ht0 ht1 (by norm_num)
  rw [show ((1 / 3 : ℝ) - t) / (1 / 3 - 0) = 1 - 3 * t by ring,
    show (t - 0) / (1 / 3 - 0) = 3 * t by ring] at hc1 hc2
  rw [show 1 + (-3 : ℝ) * 0 = 1 by norm_num, show 1 + (-3 : ℝ) * (1 / 3) = 0 by norm_num] at hc1
  rw [show (-2 : ℝ) + 6 * 0 = -2 by norm_num, show (-2 : ℝ) + 6 * (1 / 3) = 0 by norm_num] at hc2
  simp only [Real.rpow_one, Real.rpow_zero] at hc1 hc2
  have hz_inv2 : z ^ (-2 : ℝ) = 1 / z ^ 2 := by rw [Real.rpow_neg hz_pos.le, one_div]; norm_num
  rw [hz_inv2] at hc2
  have hc1' : z ^ (1 - 3 * t) ≤ (1 - 3 * t) * z + 3 * t := by
    simpa [sub_eq_add_neg, neg_mul] using hc1
  have hc2' : z ^ (-2 + 6 * t) ≤ (1 - 3 * t) * (1 / z ^ 2) + 3 * t := by
    simpa [sub_eq_add_neg, neg_mul] using hc2
  have h_eval : ((1 - 3 * t) * z + 3 * t + 9 * ((1 - 3 * t) * (1 / z ^ 2) + 3 * t)) / 10 =
      (1 - 3 * t) * curveB0 z + 3 * t := by dsimp [curveB0]; ring
  linarith
lemma sum_rpow_two_step {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (s : ℝ) (k n : ℕ) (hP : (Finset.univ.filter P).card = k) (hn : k + n = Fintype.card α) :
    ∑ x : α, (2 : ℝ) ^ (-s * (if P x then (0 : ℝ) else 1)) =
      (k : ℝ) + (n : ℝ) * (2 : ℝ) ^ (-s) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have h1 : (Finset.univ.filter (fun x => ¬ P x)).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
    rw [Finset.card_univ, hP] at this; omega
  have ha : ∑ x ∈ Finset.univ.filter P, (2 : ℝ) ^ (-s * (if P x then (0 : ℝ) else 1)) = k := by
    have hha : ∑ x ∈ Finset.univ.filter P, (2 : ℝ) ^ (-s * (if P x then (0 : ℝ) else 1)) =
        ∑ _x ∈ Finset.univ.filter P, (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [hha, Finset.sum_const, hP, nsmul_eq_mul, mul_one]
  have hb : ∑ x ∈ Finset.univ.filter (fun x => ¬ P x),
      (2 : ℝ) ^ (-s * (if P x then (0 : ℝ) else 1)) = (n : ℝ) * (2 : ℝ) ^ (-s) := by
    have hhb : ∑ x ∈ Finset.univ.filter (fun x => ¬ P x),
        (2 : ℝ) ^ (-s * (if P x then (0 : ℝ) else 1)) =
        ∑ _x ∈ Finset.univ.filter (fun x => ¬ P x), (2 : ℝ) ^ (-s) :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [hhb, Finset.sum_const, h1, nsmul_eq_mul]
  rw [ha, hb]
private lemma five_cycle_unif_split (M : ℕ) (hM : 0 < M) {s : ℝ} (hs : 0 ≤ s)
    (l : Word (5 * M) 1 → ℝ) (hl0 : ∀ w, 0 ≤ l w) (hl1 : ∀ w, l w ≤ 1)
    (hedge : ∀ (i : Fin 5) (a b : Fin M), 1 ≤ l (fun _ => finProdEquiv 5 M (i, a)) +
        l (fun _ => finProdEquiv 5 M (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, b)))
    (hlow_grp : ∀ (i : Fin 5),
      let uMin := Finset.univ.inf' (fin_univ_nonempty hM)
        (fun u : Fin M => l (fun _ => finProdEquiv 5 M (i, u)))
      uMin ≤ 1 / 3 →
        (∑ u : Fin M, ((2 : ℝ) ^ (s / 3)) ^ (1 - 3 * l (fun _ => finProdEquiv 5 M (i, u)))) /
          (M : ℝ) ≤ (1 - 3 * uMin) * max 1 (curveB0 ((2 : ℝ) ^ (s / 3))) + 3 * uMin) :
    (2 : ℝ) ^ (s / 3) * (∑ u : Word (5 * M) 1, (1 / ((5 * M : ℕ) : ℝ)) * (2 : ℝ) ^ (-s * l u)) ≤
      max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)))) := by
  let z := (2 : ℝ) ^ (s / 3); have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let l0 : Fin (5 * M) → ℝ := fun x0 => l (fun _ => x0)
  have hrew : z * (∑ u : Word (5 * M) 1, (1 / ((5 * M : ℕ) : ℝ)) * (2 : ℝ) ^ (-s * l u)) =
      (∑ i : Fin 5, (∑ u : Fin M, z ^ (1 - 3 * l0 (finProdEquiv 5 M (i, u)))) / M) / 5 := by
    have h1 : ∑ u : Word (5 * M) 1, (1 / ((5 * M : ℕ) : ℝ)) * (2 : ℝ) ^ (-s * l u) =
        (1 / ((5 * M : ℕ) : ℝ)) * ∑ x0 : Fin (5 * M), (2 : ℝ) ^ (-s * l0 x0) := by
      rw [← Finset.mul_sum]; congr 1
      exact Fintype.sum_equiv (word1Equiv (5 * M)) _ (fun x0 => (2 : ℝ) ^ (-s * l0 x0))
        (fun w => by
          dsimp [l0]; exact congrArg (fun a => (2 : ℝ) ^ (-s * l a))
            (funext fun t => by rw [Fin.eq_zero t]; rfl))
    rw [h1, ← Fintype.sum_equiv (finProdEquiv 5 M) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hz_term : ∀ i u, z * (2 : ℝ) ^ (-s * l0 (finProdEquiv 5 M (i, u))) =
        z ^ (1 - 3 * l0 (finProdEquiv 5 M (i, u))) := fun i u => by
      simpa [z] using two_rpow_mul_z 1 s (l0 (finProdEquiv 5 M (i, u)))
    have hdist : z * ((1 / ((5 * M : ℕ) : ℝ)) * ∑ i : Fin 5, ∑ u : Fin M,
        (2 : ℝ) ^ (-s * l0 (finProdEquiv 5 M (i, u)))) =
        (∑ i : Fin 5, (∑ u : Fin M,
          z * (2 : ℝ) ^ (-s * l0 (finProdEquiv 5 M (i, u)))) / M) / 5 := by
      simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]; push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hdist]; exact congrArg (· / 5) (Finset.sum_congr rfl fun i _ =>
      congrArg (· / (M : ℝ)) (Finset.sum_congr rfl fun u _ => hz_term i u))
  rw [hrew]
  let uMin : Fin 5 → ℝ := fun i =>
    Finset.univ.inf' (fin_univ_nonempty hM) (fun u : Fin M => l0 (finProdEquiv 5 M (i, u)))
  have hu0 : ∀ i, 0 ≤ uMin i := fun i => by
    obtain ⟨u0, _, hu0⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hM)
      (fun u : Fin M => l0 (finProdEquiv 5 M (i, u)))
    dsimp [uMin]; rw [hu0]; exact hl0 _
  have hu1 : ∀ i, uMin i ≤ 1 := fun i =>
    le_trans (Finset.inf'_le (fun u : Fin M => l0 (finProdEquiv 5 M (i, u)))
      (Finset.mem_univ ⟨0, hM⟩)) (hl1 _)
  have hedge' : ∀ i : Fin 5, 1 ≤ uMin i + uMin ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ :=
    fun i => by
    let i1 : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hM)
      (fun u : Fin M => l0 (finProdEquiv 5 M (i, u)))
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hM)
      (fun u : Fin M => l0 (finProdEquiv 5 M (i1, u)))
    dsimp [uMin]; rw [ha, hb]; exact hedge i a b
  refine five_cycle_piecewise_max_bound z hz uMin hu0 hu1 hedge'
    (fun i => (∑ u : Fin M, z ^ (1 - 3 * l0 (finProdEquiv 5 M (i, u)))) / M) hlow_grp ?_
  intro i _
  have hterm : ∀ u : Fin M, z ^ (1 - 3 * l0 (finProdEquiv 5 M (i, u))) ≤ z ^ (1 - 3 * uMin i) :=
    fun u => Real.rpow_le_rpow_of_exponent_le hz (by
      have hle := Finset.inf'_le (fun u' : Fin M => l0 (finProdEquiv 5 M (i, u')))
        (Finset.mem_univ u); linarith)
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hterm u
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  exact div_le_div_of_nonneg_right hsum (by positivity) |> le_trans <|
    le_of_eq (by field_simp [hM_ne])
private lemma five_cycle_unif_sum_bridge {X M : ℕ} (hX : X = 5 * M) (s : ℝ)
    (unif : Word X (1 : ℕ+).1 → ℝ) (hunif : ∀ u, unif u = 1 / (X : ℝ))
    (l : Word X (1 : ℕ+).1 → ℝ) (l0 : Fin (5 * M) → ℝ)
    (hl0 : ∀ x : Fin (5 * M), l0 x = l (fun _ => ⟨x.1, hX ▸ x.2⟩)) :
    (∑ u : Word X (1 : ℕ+).1, unif u * (2 : ℝ) ^ (-s * l u)) * (2 : ℝ) ^ (s / 3) =
      (2 : ℝ) ^ (s / 3) * ∑ u : Word (5 * M) 1,
        (1 / ((5 * M : ℕ) : ℝ)) * (2 : ℝ) ^ (-s * l0 (u 0)) := by
  rw [mul_comm]; congr 1
  let eW : Word X (1 : ℕ+).1 ≃ Fin (5 * M) :=
    { toFun := fun w => ⟨(w 0).1, hX ▸ (w 0).2⟩
      invFun := fun x _ => ⟨x.1, hX ▸ x.2⟩
      left_inv := fun w => funext fun t => by rw [word_pnat1_eq0 w t]
      right_inv := fun _ => Fin.ext rfl }
  have hL : ∑ u : Word X (1 : ℕ+).1, unif u * (2 : ℝ) ^ (-s * l u) =
      (1 / (X : ℝ)) * ∑ x0 : Fin (5 * M), (2 : ℝ) ^ (-s * l0 x0) := by
    simp_rw [hunif, ← Finset.mul_sum]; congr 1
    exact Fintype.sum_equiv eW _ (fun x0 => (2 : ℝ) ^ (-s * l0 x0)) fun w => by
      rw [hl0 (eW w)]; congr 3; funext t; dsimp [eW]
      exact Fin.ext (congrArg Fin.val (word_pnat1_eq0 w t))
  have hR : ∑ u : Word (5 * M) 1, (1 / ((5 * M : ℕ) : ℝ)) * (2 : ℝ) ^ (-s * l0 (u 0)) =
      (1 / (X : ℝ)) * ∑ x0 : Fin (5 * M), (2 : ℝ) ^ (-s * l0 x0) := by
    rw [show (1 / ((5 * M : ℕ) : ℝ)) = 1 / (X : ℝ) by rw [hX], ← Finset.mul_sum]; congr 1
    exact Fintype.sum_equiv (word1Equiv (5 * M)) _ (fun x0 => (2 : ℝ) ^ (-s * l0 x0)) fun _ => rfl
  exact hL.trans hR.symm
lemma five_cycle_Vb1_le_of_group (T : LossTable) (M : ℕ) (hM : 0 < M) (hX : T.X = 5 * M)
    {s : ℝ} (hs : 0 ≤ s)
    (hsep : ∀ (i : Fin 5) (a b : Fin M) (l0 : Fin (5 * M) → ℝ),
      IsUpperVector T 1 (fun w => l0 ⟨(w 0).1, hX ▸ (w 0).2⟩) →
      1 ≤ l0 (finProdEquiv 5 M (i, a)) +
        l0 (finProdEquiv 5 M (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, b)))
    (hgrp : ∀ (l0 : Fin (5 * M) → ℝ), (∀ x0, 0 ≤ l0 x0) →
      IsUpperVector T 1 (fun w => l0 ⟨(w 0).1, hX ▸ (w 0).2⟩) →
      ∀ (i : Fin 5),
        let uMin := Finset.univ.inf' (fin_univ_nonempty hM)
          (fun u : Fin M => l0 (finProdEquiv 5 M (i, u)))
        uMin ≤ 1 / 3 →
          (∑ u : Fin M, ((2 : ℝ) ^ (s / 3)) ^ (1 - 3 * l0 (finProdEquiv 5 M (i, u)))) /
            (M : ℝ) ≤ (1 - 3 * uMin) * max 1 (curveB0 ((2 : ℝ) ^ (s / 3))) + 3 * uMin) :
    let z := (2 : ℝ) ^ (s / 3)
    z * V_b T 1 s ≤ max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) := by
  have hz_pos : 0 < (2 : ℝ) ^ (s / 3) := by positivity
  let unif : Word T.X (1 : ℕ+).1 → ℝ := fun _ => 1 / (T.X : ℝ)
  have hunif : IsProbDist unif := by
    refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
    have hXpos : (0 : ℝ) < T.X := by exact_mod_cast (show 0 < T.X by rw [hX]; positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ch05_pnat_one_val, pow_one, nsmul_eq_mul, mul_one_div_cancel hXpos.ne']
  have hV_le : V_b T 1 s ≤ sSup { w : ℝ | ∃ l : Word T.X (1 : ℕ+).1 → ℝ,
      IsUpperVector T 1 l ∧ w = ∑ u : Word T.X (1 : ℕ+).1, unif u * (2 : ℝ) ^ (-s * l u) } :=
    csInf_le (outer_Vb_bddBelow' T 1 hs) ⟨unif, hunif, rfl⟩
  have hsup_le : sSup { w : ℝ | ∃ l : Word T.X (1 : ℕ+).1 → ℝ,
      IsUpperVector T 1 l ∧ w = ∑ u : Word T.X (1 : ℕ+).1, unif u * (2 : ℝ) ^ (-s * l u) } ≤
      max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)))) / (2 : ℝ) ^ (s / 3) := by
    refine csSup_le ⟨_, fun _ => (1 : ℝ), by
      rw [show (1 : ℝ) = ((1 : ℕ+).1 : ℝ) by simp [ch05_pnat_one_val]]
      exact const_upperVector _ 1, rfl⟩ ?_
    rintro w ⟨l, hl, rfl⟩; rw [le_div_iff₀ hz_pos, mul_comm]
    let l0 : Fin (5 * M) → ℝ := fun x0 => l (fun _ => Fin.cast hX.symm x0)
    let lW : Word (5 * M) 1 → ℝ := fun w => l0 (w 0)
    have hlW0 : ∀ w, 0 ≤ lW w := fun w => hl.1 _; have hlW1 : ∀ w, lW w ≤ 1 := fun w =>
      le_trans (hl.2.1 (fun _ => Fin.cast hX.symm (w 0))) (by rw [ch05_pnat_one_val, Nat.cast_one])
    have hl0 : IsUpperVector T 1 (fun w => l0 ⟨(w 0).1, hX ▸ (w 0).2⟩) := by
      have heq : ∀ w : Word T.X (1 : ℕ+).1, l0 ⟨(w 0).1, hX ▸ (w 0).2⟩ = l w := fun w => by
        dsimp [l0]; congr 1; funext t; exact Fin.ext (congrArg Fin.val (word_pnat1_eq0 w t).symm)
      exact ⟨fun w => by dsimp only; rw [heq w]; exact hl.1 w,
        fun w => by dsimp only; rw [heq w]; exact hl.2.1 w,
        fun μ hμ => by dsimp only; simp_rw [heq]; exact hl.2.2 μ hμ⟩
    have hsum_eq := five_cycle_unif_sum_bridge hX s unif (fun _ => rfl) l l0 (fun _ => rfl)
    refine le_trans (le_of_eq ((mul_comm _ _).trans hsum_eq))
      (five_cycle_unif_split M hM hs lW hlW0 hlW1 (fun i a b => hsep i a b l0 hl0)
        (by intro i; exact hgrp l0 (fun _ => hl.1 _) hl0 i))
  exact (le_div_iff₀ hz_pos).mp (le_trans hV_le hsup_le) |> le_trans (le_of_eq (mul_comm _ _))
lemma five_cycle_edge_simplex_le (u j : Fin 5) (c : Bool) :
    (if c then (2 / 3 : ℝ) else 1 / 3) * (if u.1 = j.1 then 1 else 0) +
    (if c then (1 / 3 : ℝ) else 2 / 3) * (if u.1 = (j.1 + 1) % 5 then 1 else 0) ≤
      if u.1 = j.1 ∨ u.1 = (j.1 + 1) % 5 then
        if (u.1 = (j.1 + 1) % 5) ↔ c = true then (1 / 3 : ℝ) else 2 / 3 else 0 := by
  have hne : j.1 ≠ (j.1 + 1) % 5 := by have := j.2; omega
  by_cases h0 : u.1 = j.1
  · cases c <;> simp [h0, hne]
  · by_cases h1 : u.1 = (j.1 + 1) % 5
    · cases c <;> simp [h1, hne.symm]
    · cases c <;> simp [h0, h1]
lemma sum_t100_A (f : Fin table100.A → ℝ) : (∑ a : Fin table100.A, f a) =
    f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  sum_fin_eq_three (rfl : table100.A = 3) f
private lemma table100_nonedge_third (w0 : Fin table100.X) (q0 : Fin table100.Q)
    (hr : ¬ ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).2.1 = 0) :
    ∑ a : Fin table100.A, (1 / 3 : ℝ) * (table100.c w0 q0 a : ℝ) =
      if ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 =
          ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 ∨
         ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 =
           (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 + 1) % 5
      then 1 / 3 else 0 := by
  let jr := (finProdEquiv 5 6).symm (Fin.cast table100_Q q0)
  let iu := (finProdEquiv 5 20).symm (Fin.cast table100_X w0)
  rw [sum_t100_A]
  simp_rw [table100_c_apply]
  simp only [hr, ↓reduceIte]
  by_cases hij : iu.1.1 = jr.1.1
  · have hij' : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 =
        ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 := hij
    simp only [hij', true_or, ↓reduceIte]
    have hv := sum_fin3_arc_third (arc100 ((iu.2.1 + 20 - 2 * (jr.2.1 - 1)) % 20))
      (arc100_range _)
    simpa only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_one,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using hv
  · by_cases hij1 : iu.1.1 = (jr.1.1 + 1) % 5
    · have hij' : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 ≠
          ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 := hij
      have hij1' : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 =
          (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 + 1) % 5 := hij1
      simp only [hij', ↓reduceIte]; simp only [hij1', false_or, ↓reduceIte]
      have hv := sum_fin3_arc_third
        (arc100 ((iu.2.1 + 20 - (2 * (jr.2.1 - 1) + 1)) % 20)) (arc100_range _)
      simpa only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_one,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using hv
    · have hij' : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 ≠
          ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 := hij
      have hij1' : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 ≠
          (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 + 1) % 5 := hij1
      simp [hij', hij1']
lemma table100_S1_eq (s : ℝ) (hs : 0 ≤ s) : let z := (2 : ℝ) ^ (s / 3)
    z * V_b table100 1 s = max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) := by
  intro z; have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz; apply le_antisymm
  · refine five_cycle_Vb1_le_of_group table100 20 (by decide) rfl hs
      (fun i a b l0 hl0 => table100_edge_sep i a b l0 hl0) ?_
    intro l0 hl0_nn hl0 i _uMin_val hi_le
    let uMin := Finset.univ.inf' (fin_univ_nonempty (by decide : 0 < 20))
      (fun u : Fin 20 => l0 (finProdEquiv 5 20 (i, u)))
    have hi : uMin ≤ 1 / 3 := hi_le
    obtain ⟨u0, _, hu0_eq⟩ := Finset.exists_mem_eq_inf'
      (fin_univ_nonempty (by decide : 0 < 20)) (fun u : Fin 20 => l0 (finProdEquiv 5 20 (i, u)))
    have hu0_m : l0 (finProdEquiv 5 20 (i, u0)) = uMin := hu0_eq.symm
    have hu0_nn : 0 ≤ uMin := by rw [← hu0_m]; exact hl0_nn _
    let S_er := (Finset.univ : Finset (Fin 20)).erase u0; have hS_ne : S_er.Nonempty := by
      let u1 : Fin 20 := if u0 = 0 then 1 else 0
      refine ⟨u1, Finset.mem_erase.mpr ⟨by
        dsimp [u1]; split_ifs with h0
        · subst h0; decide
        · exact Ne.symm h0, Finset.mem_univ _⟩⟩
    obtain ⟨u1, hu1_m, hu1_eq⟩ := Finset.exists_mem_eq_inf' hS_ne
      (fun u : Fin 20 => l0 (finProdEquiv 5 20 (i, u)))
    have hu1_ne : u1 ≠ u0 := (Finset.mem_erase.mp hu1_m).1
    let w := l0 (finProdEquiv 5 20 (i, u1))
    have hm_le_w : uMin ≤ w :=
      Finset.inf'_le (fun u : Fin 20 => l0 (finProdEquiv 5 20 (i, u))) (Finset.mem_univ u1)
    have hgroup_le : (∑ u : Fin 20, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u)))) / 20 ≤
        max ((2 * z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) / 20)
            ((z ^ (1 - 3 * uMin) + 19 * z ^ ((-1 + 3 * uMin) / 2)) / 20) := by
      by_cases hw : (1 - uMin) / 2 ≤ w
      · refine le_trans ?_ (le_max_right _ _)
        have hsum_er : ∑ u ∈ S_er, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u))) ≤
            19 * z ^ ((-1 + 3 * uMin) / 2) := by
          have hterm : ∀ u ∈ S_er, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u))) ≤
              z ^ ((-1 + 3 * uMin) / 2) := fun u hu => by
            have hw_le : w ≤ l0 (finProdEquiv 5 20 (i, u)) := by
              dsimp [w]; rw [← hu1_eq]; exact Finset.inf'_le _ hu
            exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
          have hcard_er : S_er.card = 19 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_fin]
          simpa [Finset.sum_const, hcard_er, nsmul_eq_mul] using Finset.sum_le_sum hterm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0), hu0_m]
        exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
      · have hw_lt : w < (1 - uMin) / 2 := lt_of_not_ge hw
        let S_er2 := S_er.erase u1; have hcard_er2 : S_er2.card = 18 := by
          rw [Finset.card_erase_of_mem hu1_m, Finset.card_erase_of_mem (Finset.mem_univ u0),
            Finset.card_fin]
        have hsum_er2 : ∑ u ∈ S_er2, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u))) ≤
            18 * z ^ (-2 + 3 * uMin + 3 * w) := by
          have hterm : ∀ u ∈ S_er2, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u))) ≤
              z ^ (-2 + 3 * uMin + 3 * w) := fun u hu => by
            have hu_ne1 : u ≠ u1 := (Finset.mem_erase.mp hu).1
            have hu_ne0 : u ≠ u0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
            have hsep := table100_three_mark_sep i u0 u1 u hu1_ne.symm hu_ne1.symm hu_ne0.symm
              l0 hl0
            rw [hu0_m] at hsep; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
          simpa [Finset.sum_const, hcard_er2, nsmul_eq_mul] using Finset.sum_le_sum hterm
        have hconv_w : z ^ (1 - 3 * w) + 18 * z ^ (-2 + 3 * uMin + 3 * w) ≤
            max (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
                (19 * z ^ ((-1 + 3 * uMin) / 2)) := by
          have hc1 := rpow_affine_le_endpoints hz 1 (-3) uMin ((1 - uMin) / 2) w
            hm_le_w hw_lt.le (by linarith)
          have hc2 := rpow_affine_le_endpoints hz (-2 + 3 * uMin) 3 uMin
            ((1 - uMin) / 2) w hm_le_w hw_lt.le (by linarith)
          rw [show 1 + (-3 : ℝ) * w = 1 - 3 * w by ring,
            show 1 + (-3 : ℝ) * uMin = 1 - 3 * uMin by ring,
            show 1 + (-3 : ℝ) * ((1 - uMin) / 2) = (-1 + 3 * uMin) / 2 by ring] at hc1
          rw [show (-2 + 3 * uMin) + (3 : ℝ) * w = -2 + 3 * uMin + 3 * w by ring,
            show (-2 + 3 * uMin) + (3 : ℝ) * uMin = -2 + 6 * uMin by ring,
            show (-2 + 3 * uMin) + (3 : ℝ) * ((1 - uMin) / 2) =
              (-1 + 3 * uMin) / 2 by ring] at hc2
          let l0w := ((1 - uMin) / 2 - w) / ((1 - uMin) / 2 - uMin)
          let l1w := (w - uMin) / ((1 - uMin) / 2 - uMin)
          have hl0w : 0 ≤ l0w := div_nonneg (by linarith) (by linarith)
          have hl1w : 0 ≤ l1w := div_nonneg (by linarith) (by linarith)
          have hls : l0w + l1w = 1 := by
            dsimp [l0w, l1w]; rw [← add_div, sub_add_sub_cancel, div_self (by linarith)]
          have hm1 := le_max_left (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
            (19 * z ^ ((-1 + 3 * uMin) / 2))
          have hm2 := le_max_right (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
            (19 * z ^ ((-1 + 3 * uMin) / 2))
          have hcomb : z ^ (1 - 3 * w) + 18 * z ^ (-2 + 3 * uMin + 3 * w) ≤
              l0w * (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) +
                l1w * (19 * z ^ ((-1 + 3 * uMin) / 2)) := by
            have h1' := mul_le_mul_of_nonneg_left hc1 hl0w
            have h2' := mul_le_mul_of_nonneg_left hc2 hl1w
            have h18' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc2 hl0w)
              (by norm_num : (0 : ℝ) ≤ 18)
            linarith [hls, hc1, hc2, h1', h2', h18']
          have hfin_m : l0w * (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) +
              l1w * (19 * z ^ ((-1 + 3 * uMin) / 2)) ≤
              max (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
                (19 * z ^ ((-1 + 3 * uMin) / 2)) := by
            calc l0w * _ + l1w * _
                ≤ l0w * max _ _ + l1w * max _ _ :=
                  add_le_add (mul_le_mul_of_nonneg_left hm1 hl0w)
                    (mul_le_mul_of_nonneg_left hm2 hl1w)
              _ = max _ _ := by rw [← add_mul, hls, one_mul]
          exact le_trans hcomb hfin_m
        have htot : ∑ u : Fin 20, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u))) ≤
            z ^ (1 - 3 * uMin) + (z ^ (1 - 3 * w) + 18 * z ^ (-2 + 3 * uMin + 3 * w)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0),
            ← Finset.add_sum_erase S_er _ hu1_m, hu0_m]
          linarith
        have hmax_split : (z ^ (1 - 3 * uMin) +
            max (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
                (19 * z ^ ((-1 + 3 * uMin) / 2))) / 20 ≤
            max ((2 * z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) / 20)
                ((z ^ (1 - 3 * uMin) + 19 * z ^ ((-1 + 3 * uMin) / 2)) / 20) := by
          rcases max_choice (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
              (19 * z ^ ((-1 + 3 * uMin) / 2)) with h | h <;> rw [h]
          · exact le_trans (le_of_eq (by ring)) (le_max_left _ _)
          · exact le_max_right _ _
        exact le_trans (div_le_div_of_nonneg_right (by linarith) (by norm_num)) hmax_split
    have hlin_b1 : (2 * z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) / 20 ≤
        (1 - 3 * uMin) * max 1 (curveB0 z) + 3 * uMin := by
      have hb0 := rpow_curveB0_le hz hu0_nn hi
      have hB0_le : curveB0 z ≤ max 1 (curveB0 z) := le_max_right _ _
      have h1m : 0 ≤ 1 - 3 * uMin := by linarith
      nlinarith [show (2 * z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) / 20 =
        (z ^ (1 - 3 * uMin) + 9 * z ^ (-2 + 6 * uMin)) / 10 by ring]
    have hlin_b2 : (z ^ (1 - 3 * uMin) + 19 * z ^ ((-1 + 3 * uMin) / 2)) / 20 ≤
        (1 - 3 * uMin) * max 1 (curveB0 z) + 3 * uMin := by
      have hc1 := rpow_affine_le_endpoints hz 1 (-3) 0 (1 / 3) uMin hu0_nn hi (by norm_num)
      have hc2 := rpow_affine_le_endpoints hz (-1 / 2) (3 / 2) 0 (1 / 3) uMin
        hu0_nn hi (by norm_num)
      rw [show ((1 / 3 : ℝ) - uMin) / (1 / 3 - 0) = 1 - 3 * uMin by ring,
        show (uMin - 0) / (1 / 3 - 0) = 3 * uMin by ring,
        show (1 : ℝ) + (-3 : ℝ) * 0 = 1 by norm_num,
        show (1 : ℝ) + (-3 : ℝ) * (1 / 3) = 0 by norm_num] at hc1
      rw [show ((1 / 3 : ℝ) - uMin) / (1 / 3 - 0) = 1 - 3 * uMin by ring,
        show (uMin - 0) / (1 / 3 - 0) = 3 * uMin by ring,
        show (-1 / 2 : ℝ) + 3 / 2 * 0 = -(1 / 2 : ℝ) by ring,
        show (-1 / 2 : ℝ) + 3 / 2 * (1 / 3) = 0 by norm_num] at hc2
      simp only [Real.rpow_one, Real.rpow_zero, mul_one] at hc1
      simp only [Real.rpow_zero, mul_one] at hc2
      have hc2' : z ^ ((-1 + 3 * uMin) / 2) ≤
          (1 - 3 * uMin) * z ^ (-(1 / 2 : ℝ)) + 3 * uMin := by
        rwa [show (-1 + 3 * uMin) / 2 = -1 / 2 + 3 / 2 * uMin by ring]
      have h0_bd := curveB0_poly_bound hz; have h1m : 0 ≤ 1 - 3 * uMin := by linarith
      nlinarith [show z ^ (1 - 3 * uMin) ≤ (1 - 3 * uMin) * z + 3 * uMin by
        simpa [sub_eq_add_neg, neg_mul] using hc1]
    exact le_trans hgroup_le (max_le hlin_b1 hlin_b2)
  · -- Lower bounds via explicit 1-letter upper vector families
    have hV_half : z ^ (-(1 / 2 : ℝ)) ≤ z * V_b table100 1 s := by
      let lHalf : Fin 1 → Word table100.X 1 → ℝ := fun _ _ => 1 / 2
      have hlHalf : IsUpperVector table100 1 (lHalf 0) := by
        refine (upperVector_duality table100 1 (lHalf 0)).mpr
          ⟨fun _ => by norm_num, fun _ => by norm_num [ch05_pnat_one_val], ?_⟩
        refine ⟨fun q _ => ?_, fun w q => ?_⟩
        · by_cases hr : ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).2.1 = 0
          · exact ⟨fun a => if a.1 = 0 ∨ a.1 = 1 then 1 / 2 else 0,
              fun a => by split_ifs <;> norm_num, by rw [sum_t100_A]; norm_num⟩
          · exact ⟨fun _ => 1 / 3, fun _ => by norm_num, by rw [sum_t100_A]; norm_num⟩
        · rw [ch05_fin_sum_pnat_one]
          let jr := (finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))
          let iu := (finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))
          dsimp [lHalf]; by_cases hr : jr.2.1 = 0
          · rw [sum_t100_A]
            simp_rw [table100_c_apply]
            have hr' : ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).2.1 = 0 := hr
            simp only [hr', ↓reduceIte]
            have hne' : ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 ≠
                (((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 + 1) % 5 := by
              have := jr.1.2; omega
            by_cases h1 : iu.1.1 = jr.1.1
            · have h1' : ((finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))).1.1 =
                  ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 := h1
              simp [h1', hne']
            · by_cases h2 : iu.1.1 = (jr.1.1 + 1) % 5
              · have h2' : ((finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))).1.1 =
                    (((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 + 1) % 5 := h2
                simp [h2', hne'.symm]
              · have h1' : ((finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))).1.1 ≠
                    ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 := h1
                have h2' : ((finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))).1.1 ≠
                    (((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 + 1) % 5 := h2
                simp [h1', h2']
          · have hr' : ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).2.1 ≠ 0 := hr
            simp only [hr', ↓reduceIte]
            rw [table100_nonedge_third (w 0) (q 0) hr]
            split_ifs <;> norm_num
      have hVb := V_b_ge_avg_of_upperVectors table100 1 hs Nat.one_pos lHalf
        (fun _ => hlHalf) ((2 : ℝ) ^ (-s * (1 / 2 : ℝ))) (fun _ => by simp [lHalf])
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      exact le_trans (le_of_eq (z_mul_neg_s_half s).symm) hmul
    have hV_A : curveA z ≤ z * V_b table100 1 s := by
      let lA : Fin 5 → Word table100.X 1 → ℝ := fun k w =>
        let i := ((finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))).1.1
        if i = k.1 ∨ i = (k.1 + 2) % 5 then 1 / 3 else 2 / 3
      have hlA : ∀ k, IsUpperVector table100 1 (lA k) := by
        intro k; refine (upperVector_duality table100 1 (lA k)).mpr
          ⟨fun _ => by dsimp [lA]; split_ifs <;> norm_num,
           fun _ => by dsimp [lA]; split_ifs <;> norm_num [ch05_pnat_one_val], ?_⟩
        refine ⟨fun q _ => ?_, fun w q => ?_⟩
        · let jr := (finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))
          by_cases hr : jr.2.1 = 0
          · by_cases h1 : (jr.1.1 + 1) % 5 = k.1 ∨ (jr.1.1 + 1) % 5 = (k.1 + 2) % 5
            · exact ⟨fun a => if a.1 = 0 then 2 / 3 else if a.1 = 1 then 1 / 3 else 0,
                fun a => by fin_cases a <;> norm_num, by rw [sum_t100_A]; norm_num⟩
            · exact ⟨fun a => if a.1 = 0 then 1 / 3 else if a.1 = 1 then 2 / 3 else 0,
                fun a => by fin_cases a <;> norm_num, by rw [sum_t100_A]; norm_num⟩
          · exact ⟨fun _ => 1 / 3, fun _ => by norm_num, by rw [sum_t100_A]; norm_num⟩
        · rw [ch05_fin_sum_pnat_one]
          let jr := (finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))
          let iu := (finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))
          dsimp [lA]; by_cases hr : jr.2.1 = 0
          · rw [sum_t100_A]
            simp_rw [table100_c_apply]
            have hr' : ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).2.1 = 0 := hr
            simp only [hr', ↓reduceIte]
            have hne_pair : ¬ (jr.1.1 = k.1 ∨ jr.1.1 = (k.1 + 2) % 5) ∨
                ¬ ((jr.1.1 + 1) % 5 = k.1 ∨ (jr.1.1 + 1) % 5 = (k.1 + 2) % 5) := by
              have hk5 := k.2; have hj5 := jr.1.2; omega
            have hne_j' : ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 ≠
                (((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 + 1) % 5 := by
              have := jr.1.2; omega
            by_cases hj0 : iu.1.1 = jr.1.1
            · have h0' : ((finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))).1.1 =
                  ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 := hj0
              by_cases hc : (jr.1.1 + 1) % 5 = k.1 ∨ (jr.1.1 + 1) % 5 = (k.1 + 2) % 5
              · have h_not_j : ¬ (((finProdEquiv 5 6).symm
                    (Fin.cast table100_Q (q 0))).1.1 = k.1 ∨
                    ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 =
                      (k.1 + 2) % 5) := fun h => by
                  rcases hne_pair with hn | hn <;> [exact hn h; exact hn hc]
                dsimp [jr] at hc; simp [h0', hne_j', hc, h_not_j]
              · dsimp [jr] at hc; simp [h0', hne_j', hc]; split_ifs <;> norm_num
            · by_cases hj1 : iu.1.1 = (jr.1.1 + 1) % 5
              · have h1' : ((finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))).1.1 =
                    (((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 + 1) % 5 := hj1
                by_cases hc : (jr.1.1 + 1) % 5 = k.1 ∨ (jr.1.1 + 1) % 5 = (k.1 + 2) % 5
                · dsimp [jr] at hc; simp [h1', hne_j'.symm, hc]
                · dsimp [jr] at hc; simp [h1', hne_j'.symm, hc]
              · have h0' : ((finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))).1.1 ≠
                    ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 := hj0
                have h1' : ((finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))).1.1 ≠
                    (((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).1.1 + 1) % 5 := hj1
                simp [h0', h1']; split_ifs <;> norm_num
          · have hr' : ((finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))).2.1 ≠ 0 := hr
            simp only [hr', ↓reduceIte]
            rw [table100_nonedge_third (w 0) (q 0) hr]
            split_ifs <;> norm_num
      have hVb := V_b_ge_avg_of_upperVectors table100 1 hs (by decide) lA hlA
        ((2 * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) + 3 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ))) / 5) (fun w => by
          obtain ⟨i, hi⟩ :
              ∃ i : Fin 5, ((finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))).1 = i :=
            ⟨_, rfl⟩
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
    have hV_B : curveB z ≤ z * V_b table100 1 s := by
      let lB : Fin 100 → Word table100.X (1 : ℕ+).1 → ℝ := fun ku w =>
        let pku := (finProdEquiv 5 20).symm ku; let k := pku.1.1
        let u0 := pku.2.1; let iu := (finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))
        if (iu.1.1 = k ∨ iu.1.1 = (k + 2) % 5) ∧
           (iu.2.1 = u0 ∨ iu.2.1 = (u0 + 1) % 20) then 0 else 1
      have hlB : ∀ ku, IsUpperVector table100 1 (lB ku) := by
        intro ku; refine (upperVector_duality table100 1 (lB ku)).mpr
          ⟨fun _ => by dsimp [lB]; split_ifs <;> norm_num,
           fun _ => by dsimp [lB]; split_ifs <;> norm_num [ch05_pnat_one_val], ?_⟩
        let pku := (finProdEquiv 5 20).symm ku; let k := pku.1.1; let u0 := pku.2.1
        have havoid2 : ∀ (v1 v2 : Fin 3), ∃ a : Fin 3, a ≠ v1 ∧ a ≠ v2 := fun v1 v2 => by
          fin_cases v1 <;> fin_cases v2 <;>
            first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
              exact ⟨2, by decide, by decide⟩
        have hA1 : 1 < table100.A := by rw [table100_A]; norm_num
        refine ⟨fun q _ => ?_, fun w q => ?_⟩
        · let jr := (finProdEquiv 5 6).symm (Fin.cast table100_Q (q 0))
          exact if jr.2.1 = 0 then
            if (jr.1.1 + 1) % 5 = k ∨ (jr.1.1 + 1) % 5 = (k + 2) % 5 then
              diracSimplex table100.hA ⟨0, table100.hA⟩
            else diracSimplex table100.hA ⟨1, hA1⟩
          else
            let r := 2 * (jr.2.1 - 1)
            let sh : ℕ := if jr.1.1 = k ∨ jr.1.1 = (k + 2) % 5 then r else r + 1
            let m1 : ℤ := arc100 ((u0 + 20 - sh) % 20)
            let m2 : ℤ := arc100 (((u0 + 1) % 20 + 20 - sh) % 20)
            let f3 : ℤ → Fin 3 := fun m => if m = 0 then 0 else if m = 1 then 1 else 2
            let a0 : Fin table100.A :=
              Fin.cast table100_A.symm (Classical.choose (havoid2 (f3 m1) (f3 m2)))
            diracSimplex table100.hA a0
        · rw [ch05_fin_sum_pnat_one]
          dsimp only [lB]
          generalize w 0 = w0; generalize q 0 = q0
          let jr := (finProdEquiv 5 6).symm (Fin.cast table100_Q q0)
          let iu := (finProdEquiv 5 20).symm (Fin.cast table100_X w0)
          by_cases hprot : (iu.1.1 = k ∨ iu.1.1 = (k + 2) % 5) ∧
              (iu.2.1 = u0 ∨ iu.2.1 = (u0 + 1) % 20)
          · have hprot_ite :
                ((iu.1.1 = k ∨ iu.1.1 = (k + 2) % 5) ∧
                  (iu.2.1 = u0 ∨ iu.2.1 = (u0 + 1) % 20)) = True := eq_true hprot
            dsimp only [iu, k, u0, pku] at hprot_ite
            simp only [hprot_ite, ↓reduceIte]
            by_cases hr : jr.2.1 = 0
            · have hr_d : ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).2.1 = 0 := hr
              simp only [hr_d, ↓reduceIte]
              have hne_pair : ¬ (jr.1.1 = k ∨ jr.1.1 = (k + 2) % 5) ∨
                  ¬ ((jr.1.1 + 1) % 5 = k ∨ (jr.1.1 + 1) % 5 = (k + 2) % 5) := by
                have hk5 := pku.1.2; have hj5 := jr.1.2; omega
              by_cases h1 : (jr.1.1 + 1) % 5 = k ∨ (jr.1.1 + 1) % 5 = (k + 2) % 5
              · have h1_d : ((jr.1.1 + 1) % 5 = k ∨
                    (jr.1.1 + 1) % 5 = (k + 2) % 5) = True := eq_true h1
                dsimp only [jr] at h1_d; simp only [h1_d, ↓reduceIte]
                have hsum0 : (∑ a : Fin table100.A,
                    (diracSimplex table100.hA ⟨0, table100.hA⟩).probs a *
                      (table100.c w0 q0 a : ℝ)) =
                    (table100.c w0 q0 ⟨0, table100.hA⟩ : ℝ) := by simp [diracSimplex]
                rw [hsum0, table100_c_apply]; dsimp only
                have hne_j : jr.1.1 ≠ iu.1.1 := fun h => by
                  rcases hne_pair with hn | hn
                  · exact hn (h ▸ hprot.1)
                  · exact hn h1
                have hr' : ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).2.1 = 0 := hr
                have hne_j' : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 ≠
                    ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 := hne_j.symm
                simp [hr', hne_j']
              · have h1_d := h1; dsimp only [jr] at h1_d; simp only [h1_d, ↓reduceIte]
                have hsum1 : (∑ a : Fin table100.A,
                    (diracSimplex table100.hA ⟨1, hA1⟩).probs a *
                      (table100.c w0 q0 a : ℝ)) =
                    (table100.c w0 q0 ⟨1, hA1⟩ : ℝ) := by simp [diracSimplex]
                rw [hsum1, table100_c_apply]; dsimp only
                have hr' : ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).2.1 = 0 := hr
                have hne_j1 : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 ≠
                    (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 + 1) % 5 :=
                  fun h => h1 (h ▸ hprot.1)
                simp [hr', hne_j1]
            · have hr_d : ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).2.1 ≠ 0 := hr
              simp only [hr_d, ↓reduceIte]
              let r := 2 * (jr.2.1 - 1)
              let sh : ℕ := if jr.1.1 = k ∨ jr.1.1 = (k + 2) % 5 then r else r + 1
              let m1 : ℤ := arc100 ((u0 + 20 - sh) % 20)
              let m2 : ℤ := arc100 (((u0 + 1) % 20 + 20 - sh) % 20)
              let f3 : ℤ → Fin 3 := fun m => if m = 0 then 0 else if m = 1 then 1 else 2
              have ha0 := havoid2 (f3 m1) (f3 m2); let a0 := Classical.choose ha0
              have ha0_spec := Classical.choose_spec ha0
              have hmod_ne : ∀ (m : ℤ) (a : Fin 3), (m = 0 ∨ m = 1 ∨ m = -1) → a ≠ f3 m →
                  ((a.1 : ℤ) - m) % 3 ≠ 0 := by
                intro m a hm hne
                fin_cases a <;> rcases hm with rfl | rfl | rfl <;> simp [f3] at hne ⊢ <;> omega
              dsimp only [diracSimplex]
              have hsum_dir' : (∑ a : Fin table100.A,
                  (if a = Fin.cast table100_A.symm a0 then (1 : ℝ) else 0) *
                    (table100.c w0 q0 a : ℝ)) =
                  (table100.c w0 q0 (Fin.cast table100_A.symm a0) : ℝ) := by simp
              have ha0_val : (Fin.cast table100_A.symm a0).1 = a0.1 := rfl
              rw [hsum_dir', table100_c_apply]; dsimp only
              have hr' : ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).2.1 ≠ 0 := hr
              simp only [hr', ↓reduceIte, ha0_val]
              by_cases hij : iu.1.1 = jr.1.1
              · have hsh : sh = r := by dsimp [sh]; simp [hij ▸ hprot.1]
                have hne_mod : ((a0.1 : ℤ) - arc100 ((iu.2.1 + 20 - r) % 20)) % 3 ≠ 0 := by
                  rcases hprot.2 with hu | hu
                  · rw [hu, ← hsh]; exact hmod_ne m1 a0 (arc100_range _) ha0_spec.1
                  · rw [hu, ← hsh]; exact hmod_ne m2 a0 (arc100_range _) ha0_spec.2
                have hij' : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 =
                    ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 := hij
                dsimp only [iu, r] at hne_mod
                have hndvd : ¬ (3 : ℤ) ∣ ((a0.1 : ℤ) - arc100
                    ((((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).2.1 + 20 -
                      2 * (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).2.1 - 1)) % 20)) :=
                  fun hd => hne_mod (Int.dvd_iff_emod_eq_zero.mp hd)
                simp only [hij', ↓reduceIte]; simp only [hndvd, ↓reduceIte]; norm_num
              · by_cases hij1 : iu.1.1 = (jr.1.1 + 1) % 5
                · have hne_j : ¬ (jr.1.1 = k ∨ jr.1.1 = (k + 2) % 5) := by
                    have hk5 := pku.1.2; have hj5 := jr.1.2; have hi5 := iu.1.2
                    have := hprot.1; omega
                  have hsh : sh = r + 1 := by dsimp [sh]; simp [hne_j]
                  have hne_mod : ((a0.1 : ℤ) - arc100 ((iu.2.1 + 20 - (r + 1)) % 20)) % 3 ≠ 0 := by
                    rcases hprot.2 with hu | hu
                    · rw [hu, ← hsh]; exact hmod_ne m1 a0 (arc100_range _) ha0_spec.1
                    · rw [hu, ← hsh]; exact hmod_ne m2 a0 (arc100_range _) ha0_spec.2
                  have hj_ne : (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 + 1) % 5 ≠
                      ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 := by
                    have := jr.1.2; omega
                  have hij1' : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 =
                      (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 + 1) % 5 := hij1
                  dsimp only [iu, r] at hne_mod
                  have hndvd : ¬ (3 : ℤ) ∣ ((a0.1 : ℤ) - arc100
                      ((((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).2.1 + 19 -
                        2 * (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).2.1 - 1)) %
                        20)) := by
                    intro hd
                    rw [show (((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).2.1 + 19 -
                          2 * (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).2.1 - 1)) =
                        (((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).2.1 + 20 -
                          (2 * (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).2.1 - 1) + 1))
                        by omega] at hd
                    exact hne_mod (Int.dvd_iff_emod_eq_zero.mp hd)
                  simp only [hij1', hj_ne, ↓reduceIte]; simp only [hndvd, ↓reduceIte]; norm_num
                · have hij' : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 ≠
                      ((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 := hij
                  have hij1' : ((finProdEquiv 5 20).symm (Fin.cast table100_X w0)).1.1 ≠
                      (((finProdEquiv 5 6).symm (Fin.cast table100_Q q0)).1.1 + 1) % 5 := hij1
                  simp [hij', hij1']
          · have hprot_ite := hprot; dsimp only [iu, k, u0, pku] at hprot_ite
            simp only [hprot_ite, ↓reduceIte]
            calc ∑ a : Fin table100.A, _ ≤ ∑ a : Fin table100.A, _ * (1 : ℝ) :=
                  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                    (by exact_mod_cast (table100.h_bounds _ _ a).2)
                    (Simplex.nonneg _ a))
              _ = 1 := by simp only [mul_one]; exact Simplex.sum_one _
      have hVb := V_b_ge_avg_of_upperVectors table100 1 hs (by decide : 0 < 100) lB hlB
        ((4 * (1 : ℝ) + 96 * (2 : ℝ) ^ (-s)) / 100) (fun w => by
          let iu := (finProdEquiv 5 20).symm (Fin.cast table100_X (w 0))
          have hcard_prot : (Finset.univ.filter (fun ku : Fin 100 =>
              let pku := (finProdEquiv 5 20).symm ku
              (iu.1.1 = pku.1.1 ∨ iu.1.1 = (pku.1.1 + 2) % 5) ∧
              (iu.2.1 = pku.2.1 ∨ iu.2.1 = (pku.2.1 + 1) % 20))).card = 4 := by
            let eP : Fin 100 ≃ Fin 5 × Fin 20 := (finProdEquiv 5 20).symm
            have hbi : (Finset.univ.filter (fun ku : Fin 100 =>
                (iu.1.1 = (eP ku).1.1 ∨ iu.1.1 = ((eP ku).1.1 + 2) % 5) ∧
                (iu.2.1 = (eP ku).2.1 ∨ iu.2.1 = ((eP ku).2.1 + 1) % 20))).card =
                (Finset.univ.filter (fun k : Fin 5 => iu.1.1 = k.1 ∨ iu.1.1 = (k.1 + 2) % 5)).card *
                (Finset.univ.filter (fun u0 : Fin 20 =>
                  iu.2.1 = u0.1 ∨ iu.2.1 = (u0.1 + 1) % 20)).card := by
              rw [← Finset.card_product]
              refine Finset.card_bij (fun ku _ => ((eP ku).1, (eP ku).2))
                (fun ku hku => ?_) (fun a b _ _ hab => ?_) (fun p hp => ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_product] at hku ⊢; exact hku
              · exact eP.injective (Prod.ext (Prod.ext_iff.mp hab).1 (Prod.ext_iff.mp hab).2)
              · refine ⟨eP.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  simpa [eP] using hp
                · ext <;> simp [eP]
            have hc20 : (Finset.univ.filter (fun u0 : Fin 20 =>
                iu.2.1 = u0.1 ∨ iu.2.1 = (u0.1 + 1) % 20)).card = 2 := by
              have hpair : Finset.univ.filter (fun u0 : Fin 20 =>
                  iu.2.1 = u0.1 ∨ iu.2.1 = (u0.1 + 1) % 20) =
                  {iu.2, ⟨(iu.2.1 + 19) % 20, Nat.mod_lt _ (by decide)⟩} := by
                ext u0; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff]; have := iu.2.2; have := u0.2; omega
              rw [hpair, Finset.card_pair (by
                intro h; have h' := congrArg Fin.val h; dsimp at h'; have := iu.2.2; omega)]
            rw [hbi, fin5_gap2_filter_card iu.1, hc20]
          have hsum_eq : ∑ ku : Fin 100, (2 : ℝ) ^ (-s * lB ku w) =
              4 * (1 : ℝ) + 96 * (2 : ℝ) ^ (-s) := by
            let P_f : Fin 100 → Prop := fun ku => (iu.1.1 = ((finProdEquiv 5 20).symm ku).1.1 ∨
                iu.1.1 = (((finProdEquiv 5 20).symm ku).1.1 + 2) % 5) ∧
              (iu.2.1 = ((finProdEquiv 5 20).symm ku).2.1 ∨
                iu.2.1 = (((finProdEquiv 5 20).symm ku).2.1 + 1) % 20)
            simpa [lB, P_f] using sum_rpow_two_step P_f s 4 96 hcard_prot (by decide)
          rw [hsum_eq]; norm_num)
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      rw [show z * ((4 * (1 : ℝ) + 96 * (2 : ℝ) ^ (-s)) / 100) =
        (4 * z + 96 * (z * (2 : ℝ) ^ (-s))) / 100 by ring, z_mul_neg_s s] at hmul
      refine le_trans (le_of_eq ?_) hmul; dsimp [curveB]; ring
    exact max_le hV_half (max_le hV_A hV_B)
private def lFStep0Num (k j0 j1 u0 : Fin 5) (r0 : Bool) : ℕ :=
  if u0.1 = j0.1 ∨ u0.1 = (j0.1 + 1) % 5 then
    if r0 then
      if (u0.1 = (j0.1 + 1) % 5) ↔
         ((2 * ((j0.1 + 1) % 5) + k.1) % 5 = j1.1 ∨
          (2 * ((j0.1 + 1) % 5) + k.1) % 5 = (j1.1 + 1) % 5)
      then 1 else 2
    else 1
  else 0
private def lFStep1Num (k j0 j1 u1 : Fin 5) (r1 : Bool) : ℕ :=
  if u1.1 = j1.1 ∨ u1.1 = (j1.1 + 1) % 5 then
    if r1 then
      if (u1.1 = (j1.1 + 1) % 5) ↔
         ((j1.1 + 1) % 5 = (2 * j0.1 + k.1) % 5 ∨
          (j1.1 + 1) % 5 = (2 * ((j0.1 + 1) % 5) + k.1) % 5)
      then 1 else 2
    else 1
  else 0
private def lFTargetNum (k u0 u1 : Fin 5) : ℕ := if u1.1 = (2 * u0.1 + k.1) % 5 then 2 else 4
private lemma lF_num_le (k j0 j1 u0 u1 : Fin 5) (r0 r1 : Bool) :
    lFStep0Num k j0 j1 u0 r0 + lFStep1Num k j0 j1 u1 r1 ≤ lFTargetNum k u0 u1 := by
  revert k j0 j1 u0 u1 r0 r1; decide
lemma lF_five_cycle_step_le (k j0 j1 u0 u1 : Fin 5) (r0 r1 : Bool) :
    (if u0.1 = j0.1 ∨ u0.1 = (j0.1 + 1) % 5 then
      if r0 then
        if (u0.1 = (j0.1 + 1) % 5) ↔
           ((2 * ((j0.1 + 1) % 5) + k.1) % 5 = j1.1 ∨
            (2 * ((j0.1 + 1) % 5) + k.1) % 5 = (j1.1 + 1) % 5)
        then (1 / 3 : ℝ) else (2 / 3 : ℝ)
      else 1 / 3
    else 0) +
    (if u1.1 = j1.1 ∨ u1.1 = (j1.1 + 1) % 5 then
      if r1 then
        if (u1.1 = (j1.1 + 1) % 5) ↔
           ((j1.1 + 1) % 5 = (2 * j0.1 + k.1) % 5 ∨
            (j1.1 + 1) % 5 = (2 * ((j0.1 + 1) % 5) + k.1) % 5)
        then (1 / 3 : ℝ) else (2 / 3 : ℝ)
      else 1 / 3
    else 0) ≤
    (if u1.1 = (2 * u0.1 + k.1) % 5 then (2 / 3 : ℝ) else (4 / 3 : ℝ)) := by
  have h0 : (if u0.1 = j0.1 ∨ u0.1 = (j0.1 + 1) % 5 then
        if r0 then
          if (u0.1 = (j0.1 + 1) % 5) ↔
             ((2 * ((j0.1 + 1) % 5) + k.1) % 5 = j1.1 ∨
              (2 * ((j0.1 + 1) % 5) + k.1) % 5 = (j1.1 + 1) % 5)
          then (1 / 3 : ℝ) else (2 / 3 : ℝ)
        else 1 / 3
      else 0) = (lFStep0Num k j0 j1 u0 r0 : ℝ) / 3 := by
    dsimp [lFStep0Num]; split_ifs <;> norm_num
  have h1 : (if u1.1 = j1.1 ∨ u1.1 = (j1.1 + 1) % 5 then
        if r1 then
          if (u1.1 = (j1.1 + 1) % 5) ↔
             ((j1.1 + 1) % 5 = (2 * j0.1 + k.1) % 5 ∨
              (j1.1 + 1) % 5 = (2 * ((j0.1 + 1) % 5) + k.1) % 5)
          then (1 / 3 : ℝ) else (2 / 3 : ℝ)
        else 1 / 3
      else 0) = (lFStep1Num k j0 j1 u1 r1 : ℝ) / 3 := by
    dsimp [lFStep1Num]; split_ifs <;> norm_num
  have hT : (if u1.1 = (2 * u0.1 + k.1) % 5 then (2 / 3 : ℝ) else (4 / 3 : ℝ)) =
      (lFTargetNum k u0 u1 : ℝ) / 3 := by
    dsimp [lFTargetNum]; split_ifs <;> norm_num
  rw [h0, h1, hT, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast lF_num_le k j0 j1 u0 u1 r0 r1) (by norm_num)
lemma table100_S2_ge (s : ℝ) (hs : 0 ≤ s) : let z := (2 : ℝ) ^ (s / 3)
    max (curveF z) (curveB z ^ 2) ≤ z ^ 2 * V_b table100 2 s := by
  intro z; have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz; refine max_le ?_ ?_
  · let lF : Fin 5 → Word table100.X (2 : ℕ+).1 → ℝ := fun k w =>
      let i0 := ((finProdEquiv 5 20).symm (w 0)).1.1; let i1 := ((finProdEquiv 5 20).symm (w 1)).1.1
      if i1 = (2 * i0 + k.1) % 5 then 2 / 3 else 4 / 3
    have hlF : ∀ k, IsUpperVector table100 2 (lF k) := by
      have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by erw [ch05_pnat_two_val, Nat.cast_two]
      intro k; refine (upperVector_duality table100 2 (lF k)).mpr
        ⟨fun _ => by dsimp [lF]; split_ifs <;> norm_num,
         fun _ => by dsimp [lF]; split_ifs <;> norm_num [h2_eq], ?_⟩
      let s23 : Simplex table100.A table100.hA :=
        ⟨fun a => if a.1 = 0 then 2 / 3 else if a.1 = 1 then 1 / 3 else 0,
        fun a => by fin_cases a <;> norm_num, by erw [Fin.sum_univ_three]; norm_num⟩
      let s13 : Simplex table100.A table100.hA :=
        ⟨fun a => if a.1 = 0 then 1 / 3 else if a.1 = 1 then 2 / 3 else 0,
        fun a => by fin_cases a <;> norm_num, by erw [Fin.sum_univ_three]; norm_num⟩
      let sU : Simplex table100.A table100.hA :=
        ⟨fun _ => 1 / 3, fun _ => by norm_num, by erw [Fin.sum_univ_three]; norm_num⟩
      let dec : JDecoder table100 2 := fun q coord =>
        let jr0 := (finProdEquiv 5 6).symm (q 0); let jr1 := (finProdEquiv 5 6).symm (q 1)
        let j0 := jr0.1.1; let j1 := jr1.1.1
        if coord.1 = 0 then
          if jr0.2.1 = 0 then
            if (2 * ((j0 + 1) % 5) + k.1) % 5 = j1 ∨
               (2 * ((j0 + 1) % 5) + k.1) % 5 = (j1 + 1) % 5 then s23 else s13
          else sU
        else
          if jr1.2.1 = 0 then
            if (j1 + 1) % 5 = (2 * j0 + k.1) % 5 ∨
               (j1 + 1) % 5 = (2 * ((j0 + 1) % 5) + k.1) % 5 then s23 else s13
          else sU
      refine ⟨dec, fun u q => ?_⟩; rw [ch05_fin_sum_pnat_two]
      let jr0 := (finProdEquiv 5 6).symm (q 0); let jr1 := (finProdEquiv 5 6).symm (q 1)
      let iu0 := (finProdEquiv 5 20).symm (u 0); let iu1 := (finProdEquiv 5 20).symm (u 1)
      have hstep0 : ∑ a : Fin 3, (dec q 0).probs a * (table100.c (u 0) (q 0) a : ℝ) ≤
          if iu0.1.1 = jr0.1.1 ∨ iu0.1.1 = (jr0.1.1 + 1) % 5 then
            if jr0.2.1 = 0 then
              if (iu0.1.1 = (jr0.1.1 + 1) % 5) ↔
                 ((2 * ((jr0.1.1 + 1) % 5) + k.1) % 5 = jr1.1.1 ∨
                  (2 * ((jr0.1.1 + 1) % 5) + k.1) % 5 = (jr1.1.1 + 1) % 5)
              then (1 / 3 : ℝ) else (2 / 3 : ℝ)
            else 1 / 3
          else 0 := by
        dsimp [dec, s23, s13, sU]; by_cases hr : jr0.2.1 = 0
        · dsimp [table100]; rw [Fin.sum_univ_three]
          by_cases hc : (2 * ((jr0.1.1 + 1) % 5) + k.1) % 5 = jr1.1.1 ∨
              (2 * ((jr0.1.1 + 1) % 5) + k.1) % 5 = (jr1.1.1 + 1) % 5
          · have he := five_cycle_edge_simplex_le iu0.1 jr0.1 true
            dsimp only [jr0, jr1, iu0] at hc hr he ⊢
            simpa [hr, hc, apply_ite (Rat.cast (K := ℝ))] using he
          · have he := five_cycle_edge_simplex_le iu0.1 jr0.1 false
            dsimp only [jr0, jr1, iu0] at hc hr he ⊢
            simpa [hr, hc, apply_ite (Rat.cast (K := ℝ))] using he
        · simp only [jr0, iu0, hr, ↓reduceIte]
          change ∑ a : Fin table100.A, (1 / 3 : ℝ) * (table100.c (u 0) (q 0) a : ℝ) ≤ _
          rw [table100_nonedge_third (u 0) (q 0) hr]
          have hcX : Fin.cast table100_X (u 0) = u 0 := Fin.ext rfl
          have hcQ : Fin.cast table100_Q (q 0) = q 0 := Fin.ext rfl
          rw [hcX, hcQ]
      have hstep1 : ∑ a : Fin 3, (dec q 1).probs a * (table100.c (u 1) (q 1) a : ℝ) ≤
          if iu1.1.1 = jr1.1.1 ∨ iu1.1.1 = (jr1.1.1 + 1) % 5 then
            if jr1.2.1 = 0 then
              if (iu1.1.1 = (jr1.1.1 + 1) % 5) ↔
                 ((jr1.1.1 + 1) % 5 = (2 * jr0.1.1 + k.1) % 5 ∨
                  (jr1.1.1 + 1) % 5 = (2 * ((jr0.1.1 + 1) % 5) + k.1) % 5)
              then (1 / 3 : ℝ) else (2 / 3 : ℝ)
            else 1 / 3
          else 0 := by
        dsimp [dec, s23, s13, sU]; by_cases hr : jr1.2.1 = 0
        · dsimp [table100]; rw [Fin.sum_univ_three]
          by_cases hc : (jr1.1.1 + 1) % 5 = (2 * jr0.1.1 + k.1) % 5 ∨
              (jr1.1.1 + 1) % 5 = (2 * ((jr0.1.1 + 1) % 5) + k.1) % 5
          · have he := five_cycle_edge_simplex_le iu1.1 jr1.1 true
            dsimp only [jr0, jr1, iu1] at hc hr he ⊢
            simpa [hr, hc, apply_ite (Rat.cast (K := ℝ))] using he
          · have he := five_cycle_edge_simplex_le iu1.1 jr1.1 false
            dsimp only [jr0, jr1, iu1] at hc hr he ⊢
            simpa [hr, hc, apply_ite (Rat.cast (K := ℝ))] using he
        · simp only [jr1, iu1, hr, ↓reduceIte]
          change ∑ a : Fin table100.A, (1 / 3 : ℝ) * (table100.c (u 1) (q 1) a : ℝ) ≤ _
          rw [table100_nonedge_third (u 1) (q 1) hr]
          have hcX : Fin.cast table100_X (u 1) = u 1 := Fin.ext rfl
          have hcQ : Fin.cast table100_Q (q 1) = q 1 := Fin.ext rfl
          rw [hcX, hcQ]
      dsimp [lF]; refine le_trans (add_le_add hstep0 hstep1) ?_
      simpa [decide_eq_true_eq] using lF_five_cycle_step_le k jr0.1 jr1.1 iu0.1 iu1.1
        (decide (jr0.2.1 = 0)) (decide (jr1.2.1 = 0))
    have hVb := V_b_ge_avg_of_upperVectors table100 2 hs (by decide : 0 < 5) lF hlF
      (((2 : ℝ) ^ (-s * (2 / 3 : ℝ)) + 4 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ))) / 5) (fun u => by
        obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 5, ((finProdEquiv 5 20).symm (u 0)).1 = i0 := ⟨_, rfl⟩
        obtain ⟨i1, hi1⟩ : ∃ i1 : Fin 5, ((finProdEquiv 5 20).symm (u 1)).1 = i1 := ⟨_, rfl⟩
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
  · have hB := table100_S1_eq s hs; dsimp at hB
    exact curveB_sq_le_Vb2 table100 s hs
      (by rw [hB]; exact le_trans (le_max_right _ _) (le_max_right _ _))

private lemma curveA_half_diff {z : ℝ} (hz_pos : 0 < z) :
    let r := z ^ (1 / 2 : ℝ)
    (2 + 3 / z) / 5 - r⁻¹ = (r - 1) * (2 * r - 3) / (5 * r ^ 2) ∧ r ^ 2 = z := by
  intro r; have hr2 : r ^ 2 = z := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
  refine ⟨?_, hr2⟩; rw [← hr2]; field [(by positivity : 0 < r).ne']

private lemma curveA_ge_inv_sqrt {z : ℝ} (hz : 9 / 4 ≤ z) :
    z ^ (-(1 / 2 : ℝ)) ≤ curveA z := by
  have hz_pos : 0 < z := by linarith
  obtain ⟨hdiff, _⟩ := curveA_half_diff hz_pos
  have hr_ge : (3 / 2 : ℝ) ≤ z ^ (1 / 2 : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ z ^ (1 / 2 : ℝ) by positivity]
  rw [Real.rpow_neg hz_pos.le]; dsimp [curveA]
  have hnn : 0 ≤ (z ^ (1 / 2 : ℝ) - 1) * (2 * z ^ (1 / 2 : ℝ) - 3) /
      (5 * (z ^ (1 / 2 : ℝ)) ^ 2) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith [hdiff, hnn]

private lemma curveA_le_inv_sqrt {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z ≤ 9 / 4) :
    curveA z ≤ z ^ (-(1 / 2 : ℝ)) := by
  have hz_pos : 0 < z := by linarith
  obtain ⟨hdiff, _⟩ := curveA_half_diff hz_pos
  have hr1 : 1 ≤ z ^ (1 / 2 : ℝ) := Real.one_le_rpow hz1 (by norm_num)
  have hr_le : z ^ (1 / 2 : ℝ) ≤ 3 / 2 := by nlinarith
  rw [Real.rpow_neg hz_pos.le]; dsimp [curveA]
  have hnp : (z ^ (1 / 2 : ℝ) - 1) * (2 * z ^ (1 / 2 : ℝ) - 3) /
      (5 * (z ^ (1 / 2 : ℝ)) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (by positivity)
  linarith [hdiff, hnp]

private lemma curveAB_diff {z : ℝ} (hz : z ≠ 0) :
    curveA z - curveB z = 4 * (z - 1) * (9 * z - z ^ 2 + 24) / (100 * z ^ 2) := by
  dsimp [curveA, curveB]; field [hz]

private lemma curveB_le_curveA {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z ≤ 1102 / 100) :
    curveB z ≤ curveA z := by
  have hdiff := curveAB_diff (by linarith : z ≠ 0)
  have h9z : 0 < 9 * z - z ^ 2 + 24 := by
    have : (z - 9 / 2) ^ 2 ≤ (1102 / 100 - 9 / 2 : ℝ) ^ 2 := by nlinarith
    linarith
  have hnn : 0 ≤ 4 * (z - 1) * (9 * z - z ^ 2 + 24) / (100 * z ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hz1)) h9z.le)
      (by positivity)
  linarith [hdiff, hnn]

private lemma curveA_lt_curveB {z : ℝ} (hz : 2789 / 250 ≤ z) : curveA z < curveB z := by
  have hdiff := curveAB_diff (by linarith : z ≠ 0)
  have hquad : 0 < z ^ 2 - 9 * z - 24 := by
    have : (z - 9 / 2) ^ 2 ≥ (2789 / 250 - 9 / 2 : ℝ) ^ 2 := by nlinarith
    linarith
  have hneg : 4 * (z - 1) * (9 * z - z ^ 2 + 24) / (100 * z ^ 2) < 0 := by
    have hpos : 0 < 4 * (z - 1) * (z ^ 2 - 9 * z - 24) / (100 * z ^ 2) :=
      div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hquad) (by positivity)
    linarith [show 4 * (z - 1) * (9 * z - z ^ 2 + 24) / (100 * z ^ 2) =
      -(4 * (z - 1) * (z ^ 2 - 9 * z - 24) / (100 * z ^ 2)) by ring]
  linarith [hdiff, hneg]

private lemma curveF_gt_curveA_sq {z : ℝ} (hz11 : 11 < z) : curveA z ^ 2 < curveF z := by
  have hz_pos : 0 < z := lt_trans (by norm_num) hz11
  dsimp [curveA, curveF]
  have hdiff : (1 + 4 / z ^ 2) / 5 - ((2 + 3 / z) / 5) ^ 2 =
      (z - 1) * (z - 11) / (25 * z ^ 2) := by field [hz_pos.ne']
  have hpos : 0 < (z - 1) * (z - 11) / (25 * z ^ 2) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  linarith

private lemma curveF_gt_curveB_sq {z : ℝ} (hz11 : 11 < z) (hzu : z ≤ 279 / 25) :
    curveB z ^ 2 < curveF z := by
  have hz_pos : 0 < z := lt_trans (by norm_num) hz11
  let u : ℝ := 279 / 25
  have hF_ge : curveF u ≤ curveF z := by
    dsimp [curveF]
    have hsq : z ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hz_pos.le hzu 2
    have hdiv : 4 / u ^ 2 ≤ 4 / z ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hz_pos 2) hsq
    linarith
  have hB_le : curveB z ≤ curveB u := by
    dsimp [curveB]
    have hdiff : (4 * u + 96 / u ^ 2) / 100 - (4 * z + 96 / z ^ 2) / 100 =
        (u - z) * (4 * u ^ 2 * z ^ 2 - 96 * (u + z)) / (100 * u ^ 2 * z ^ 2) := by
      field [hz_pos.ne', (by dsimp [u]; norm_num : u ≠ 0)]
    have hpoly : 0 ≤ 4 * u ^ 2 * z ^ 2 - 96 * (u + z) := by dsimp [u] at *; nlinarith
    have hnn : 0 ≤ (u - z) * (4 * u ^ 2 * z ^ 2 - 96 * (u + z)) / (100 * u ^ 2 * z ^ 2) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hzu) hpoly) (by positivity)
    linarith
  have hB2_le := pow_le_pow_left₀ (by dsimp [curveB]; positivity) hB_le 2
  have hFu : curveB u ^ 2 < curveF u := by dsimp [curveB, curveF, u]; norm_num
  linarith

/-- Shared §19.5–19.6 rate-separation derivation from the exact `S_1` equality and `S_2` lower
    bounds: yields BOTH the sharp `D = 1/3` chain `R_J ≤ R_2/2 < log2 (185/84) < R_C` AND
    strict separation `R_J ≤ R_2/2 < R_C` on the entire interval `[17/1000, 28/75)`. -/
lemma separation_100_50_from_curves (T : LossTable)
    (hS1 : ∀ s : ℝ, 0 ≤ s → (2 : ℝ) ^ (s / 3) * V_b T 1 s =
      max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)))))
    (hS2 : ∀ s : ℝ, 0 ≤ s → max (curveF ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)) ^ 2) ≤
        ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b T 2 s) :
    (let h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
     R_J T (1 / 3) h13 ≤ R_b T 2 (1 / 3) / 2 ∧
     R_b T 2 (1 / 3) / 2 < log2 (185 / 84) ∧ log2 (185 / 84) < R_C T (1 / 3) h13) ∧
    (∀ (D : ℚ) (hD_lo : 17 / 1000 ≤ D), D < 28 / 75 →
      let hD0 : 0 ≤ D := by linarith [hD_lo]
      R_J T D hD0 ≤ R_b T 2 D / 2 ∧ R_b T 2 D / 2 < R_C T D hD0) := by
  have hCb1_rew : ∀ s : ℝ, 0 ≤ s → C_b T 1 s =
      s / 3 - log2 (max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3))))) := by
    intro s hs; have hz_pos : 0 < (2 : ℝ) ^ (s / 3) := by positivity
    have hV_pos := V_b_pos T 1 hs; have heq := hS1 s hs
    have hM_pos : 0 < max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)))) := by positivity
    unfold C_b; have hV_eq : V_b T 1 s = max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)))) / (2 : ℝ) ^ (s / 3) := by
      field_simp [hz_pos.ne']; linarith [heq]
    rw [hV_eq, log2_div_sub hM_pos hz_pos, log2_two_rpow]; ring
  have hCb2_rew : ∀ s : ℝ, 0 ≤ s → C_b T 2 s ≤
      2 * (s / 3) - log2 (max (curveF ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)) ^ 2)) := by
    intro s hs; have hz_pos : 0 < (2 : ℝ) ^ (s / 3) := by positivity
    have hV_pos := V_b_pos T 2 hs; have hle := hS2 s hs
    have hM_pos : 0 < max (curveF ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)) ^ 2) := by
      dsimp [curveF]; positivity
    have hlog := log2_le_log2 hM_pos hle
    rw [log2_mul_add (pow_pos hz_pos 2) hV_pos, log2_pow_eq hz_pos 2, log2_two_rpow] at hlog
    unfold C_b; linarith
  have hR1_eq_RC : ∀ (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1), R_b T 1 D = R_C T D hD0 := by
    intro D hD0 hD1; have := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
    linarith [this.1, this.2.1]
  have h_13 : let h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
      R_J T (1 / 3) h13 ≤ R_b T 2 (1 / 3) / 2 ∧
      R_b T 2 (1 / 3) / 2 < log2 (185 / 84) ∧
      log2 (185 / 84) < R_C T (1 / 3) h13 := by
    intro h13
    have hRJ_le : R_J T (1 / 3) h13 ≤ R_b T 2 (1 / 3) / 2 := R_J_le_R_b_div T 2 (by norm_num)
    have hRC_gt : log2 (185 / 84) < R_C T (1 / 3) h13 := by
      rw [← hR1_eq_RC (1 / 3) h13 (by norm_num)]; let s1 : ℝ := 3 * log2 (1111 / 100)
      have hs1_nn : 0 ≤ s1 := mul_nonneg (by norm_num) (log2_nonneg (by norm_num))
      have hz1 : (2 : ℝ) ^ (s1 / 3) = 1111 / 100 := by
        dsimp [s1]; rw [show 3 * log2 (1111 / 100) / 3 = log2 (1111 / 100) by ring]
        exact two_rpow_log2 (by norm_num)
      have hmax1 : max (((1111 / 100 : ℝ)) ^ (-(1 / 2 : ℝ)))
          (max (curveA (1111 / 100)) (curveB (1111 / 100))) = curveA (1111 / 100) := by
        have hB1 : curveB (1111 / 100) ≤ curveA (1111 / 100) := by dsimp [curveA, curveB]; norm_num
        have hh1 : (1111 / 100 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ curveA (1111 / 100) := by
          have hA_ge : (2 / 5 : ℝ) ≤ curveA (1111 / 100) := by dsimp [curveA]; norm_num
          have hsq_r : ((1111 / 100 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1111 / 100 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have hle_r : (5 / 2 : ℝ) ≤ (1111 / 100 : ℝ) ^ (1 / 2 : ℝ) := by
            have : (0 : ℝ) ≤ (1111 / 100 : ℝ) ^ (1 / 2 : ℝ) := by positivity
            nlinarith [show (5 / 2 : ℝ) ^ 2 ≤ 1111 / 100 by norm_num]
          rw [Real.rpow_neg (by norm_num)]
          exact le_trans (inv_le_of_inv_le₀ (by norm_num) (by linarith)) hA_ge
        rw [max_eq_left hB1, max_eq_right hh1]
      have hobj1_gt : log2 (185 / 84) < C_b T 1 s1 - s1 * ((1 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ) := by
        rw [hCb1_rew s1 hs1_nn, hz1, hmax1]; have hsimp : s1 / 3 - log2 (curveA (1111 / 100)) -
            s1 * (((1 : ℕ+) : ℕ) : ℝ) * ((1 / 3 : ℚ) : ℝ) = -log2 (curveA (1111 / 100)) := by
          rw [ch05_pnat_one_coe]; push_cast; ring
        rw [hsimp]; have hA_pos : 0 < curveA (1111 / 100) := by dsimp [curveA]; norm_num
        have hstrict : log2 (curveA (1111 / 100)) < log2 (84 / 185) := by
          unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log hA_pos
            (by dsimp [curveA]; norm_num)) log_two_pos
        have hlog_inv : -log2 (84 / 185) = log2 (185 / 84) := by
          rw [log2_div_sub (by norm_num) (by norm_num), log2_div_sub (by norm_num) (by norm_num)]
          ring
        linarith
      exact lt_of_lt_of_le hobj1_gt (le_csSup (R_b_obj_bddAbove T 1 h13) ⟨s1, hs1_nn, rfl⟩)
    have hR2_lt : R_b T 2 (1 / 3) / 2 < log2 (185 / 84) := by
      have hu : curveF (45 / 4) > (84 / 185 : ℝ) ^ 2 ∧ curveB (45 / 4) > 84 / 185 := by
        dsimp [curveF, curveB]; constructor <;> norm_num
      have hobj2_le : ∀ s : ℝ, 0 ≤ s →
          (C_b T 2 s - s * ((2 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ)) / 2 ≤
            -(1 / 2 : ℝ) * log2 (min (curveF (45 / 4)) (curveB (45 / 4) ^ 2)) := by
        intro s hs; let z := (2 : ℝ) ^ (s / 3)
        have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
        have hM : min (curveF (45 / 4)) (curveB (45 / 4) ^ 2) ≤ max (curveF z) (curveB z ^ 2) := by
          by_cases hzu : z ≤ 45 / 4
          · refine le_trans (min_le_left _ _) (le_trans ?_ (le_max_left _ _))
            dsimp [curveF]; have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz; gcongr
          · have huz : 45 / 4 ≤ z := le_of_not_ge hzu
            refine le_trans (min_le_right _ _) (le_trans ?_ (le_max_right _ _))
            refine pow_le_pow_left₀ (by dsimp [curveB]; positivity) ?_ 2; dsimp [curveB]
            have hdiff : (4 * z + 96 / z ^ 2) / 100 - (4 * (45 / 4) + 96 / (45 / 4) ^ 2) / 100 =
                (z - 45 / 4) * (4 * (45 / 4) ^ 2 * z ^ 2 - 96 * (z + 45 / 4)) /
                  (100 * (45 / 4) ^ 2 * z ^ 2) := by
              field [show (45 / 4 : ℝ) ≠ 0 by norm_num, (lt_of_lt_of_le zero_lt_one hz).ne']
            have hpoly : 0 ≤ 4 * (45 / 4 : ℝ) ^ 2 * z ^ 2 - 96 * (z + 45 / 4) := by nlinarith
            have hnn : 0 ≤ (z - 45 / 4) * (4 * (45 / 4) ^ 2 * z ^ 2 - 96 * (z + 45 / 4)) /
                (100 * (45 / 4) ^ 2 * z ^ 2) :=
              div_nonneg (mul_nonneg (sub_nonneg.mpr huz) hpoly) (by positivity)
            linarith
        have hM_pos : 0 < min (curveF (45 / 4)) (curveB (45 / 4) ^ 2) := by
          dsimp [curveF, curveB]; positivity
        have hlog := log2_le_log2 hM_pos hM; have h2c := hCb2_rew s hs
        have hcancel : (2 * (s / 3) - s * (((2 : ℕ+) : ℕ) : ℝ) * ((1 / 3 : ℚ) : ℝ)) = 0 := by
          rw [ch05_pnat_two_coe]; push_cast; ring
        linarith
      have hR2_le : R_b T 2 (1 / 3) / 2 ≤
          -(1 / 2 : ℝ) * log2 (min (curveF (45 / 4)) (curveB (45 / 4) ^ 2)) := by
        rw [div_le_iff₀ (by norm_num)]
        refine csSup_le ⟨0, 0, le_rfl, by unfold C_b; simp [V_b_zero]⟩ ?_
        rintro v ⟨s, hs, rfl⟩
        have h2s := hobj2_le s hs
        have h2s' : C_b T 2 s - s * ((2 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ) =
            C_b T 2 s - s * (2 : ℕ+).1 * ((1 / 3 : ℚ) : ℝ) := by
          rw [ch05_pnat_two_coe, ch05_pnat_two_val, Nat.cast_two]
        linarith [h2s, h2s']
      have hstrict : -(1 / 2 : ℝ) * log2 (min (curveF (45 / 4)) (curveB (45 / 4) ^ 2)) <
          log2 (185 / 84) := by
        have hgt_sq : (84 / 185 : ℝ) ^ 2 < min (curveF (45 / 4)) (curveB (45 / 4) ^ 2) :=
          lt_min hu.1 (pow_lt_pow_left₀ hu.2 (by norm_num) (by decide : 2 ≠ 0))
        have hlog_lt : log2 ((84 / 185 : ℝ) ^ 2) <
            log2 (min (curveF (45 / 4)) (curveB (45 / 4) ^ 2)) := by
          unfold log2
          exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hgt_sq) log_two_pos
        rw [log2_pow_eq (by norm_num) 2] at hlog_lt
        have hlog_inv : -log2 (84 / 185) = log2 (185 / 84) := by
          rw [log2_div_sub (by norm_num) (by norm_num), log2_div_sub (by norm_num) (by norm_num)]
          ring
        linarith
      exact lt_of_le_of_lt hR2_le hstrict
    exact ⟨hRJ_le, hR2_lt, hRC_gt⟩
  refine ⟨h_13, ?_⟩; intro D hD_lo hD_hi hD0
  have hD_pos : 0 < D := by { linarith }; have hD_le1 : D ≤ 1 := by linarith
  refine ⟨R_J_le_R_b_div T 2 hD_pos, ?_⟩; rw [← hR1_eq_RC D hD0 hD_le1]
  let DR := (D : ℝ)
  have hDR_lo : (17 / 1000 : ℝ) ≤ DR := by simpa [DR] using (Rat.cast_le (K := ℝ)).mpr hD_lo
  have hDR_hi : DR < (28 / 75 : ℝ) := by simpa [DR] using (Rat.cast_lt (K := ℝ)).mpr hD_hi
  let z0 : ℝ := min (1101 / 100) (11 + (28 - 75 * DR) / 2)
  let z0' : ℝ := min (1102 / 100) (11 + 3 * (28 - 75 * DR) / 4)
  have hz0_gt11 : 11 < z0 := lt_min (by norm_num) (by linarith); have hz0'_gt_z0 : z0 < z0' := by
    dsimp [z0, z0']; exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hz0'_le_u : z0' ≤ 1102 / 100 := min_le_left _ _; let u0 : ℝ := 2789 / 250
  let u : ℝ := 279 / 25; have hz0'_lt_u0 : z0' < u0 := lt_of_le_of_lt hz0'_le_u (by norm_num [u0])
  have hu0_lt_u : u0 < u := by norm_num [u0, u]
  let Φ1 : ℝ → ℝ := fun z =>
    (1 - 3 * DR) * log2 z - log2 (max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)))
  let Φ2 : ℝ → ℝ := fun z =>
    (1 - 3 * DR) * log2 z - (1 / 2 : ℝ) * log2 (max (curveF z) (curveB z ^ 2))
  have hObj1 : ∀ s : ℝ, 0 ≤ s →
      C_b T 1 s - s * ((1 : ℕ+).1 : ℝ) * DR = Φ1 ((2 : ℝ) ^ (s / 3)) := by
    intro s hs; dsimp [Φ1]
    rw [hCb1_rew s hs, log2_two_rpow, ch05_pnat_one_val, Nat.cast_one]; ring
  have hObj2 : ∀ s : ℝ, 0 ≤ s →
      (C_b T 2 s - s * ((2 : ℕ+).1 : ℝ) * DR) / 2 ≤ Φ2 ((2 : ℝ) ^ (s / 3)) := by
    intro s hs; dsimp [Φ2]
    have hcb := hCb2_rew s hs
    rw [log2_two_rpow, ch05_pnat_two_val, Nat.cast_two]
    linarith
  have hObj2_le_Phi1 : ∀ s : ℝ, 0 ≤ s →
      (C_b T 2 s - s * ((2 : ℕ+).1 : ℝ) * DR) / 2 ≤ Φ1 ((2 : ℝ) ^ (s / 3)) := by
    intro s hs; have hsup := V_b_supermultiplicative T 2 hs; have hV1_pos := V_b_pos T 1 hs
    have hlog : log2 (V_b T 1 s ^ 2) ≤ log2 (V_b T 2 s) :=
      log2_le_log2 (pow_pos hV1_pos 2) (by simpa [ch05_pnat_two_val] using hsup)
    rw [log2_pow_eq hV1_pos 2] at hlog; push_cast at hlog
    have hC2 : C_b T 2 s ≤ 2 * C_b T 1 s := by unfold C_b; linarith
    have h1 := hObj1 s hs; rw [ch05_pnat_one_val, Nat.cast_one] at h1
    rw [ch05_pnat_two_val, Nat.cast_two]; linarith
  have hA_ge_half : ∀ z : ℝ, 9 / 4 ≤ z → z ^ (-(1 / 2 : ℝ)) ≤ curveA z :=
    fun _ hz => curveA_ge_inv_sqrt hz
  have hA_le_half : ∀ z : ℝ, 1 ≤ z → z ≤ 9 / 4 → curveA z ≤ z ^ (-(1 / 2 : ℝ)) :=
    fun _ hz1 hz2 => curveA_le_inv_sqrt hz1 hz2
  have hB_le_A : ∀ z : ℝ, 1 ≤ z → z ≤ 1102 / 100 → curveB z ≤ curveA z :=
    fun _ hz1 hz2 => curveB_le_curveA hz1 hz2
  have hA_lt_B : ∀ z : ℝ, u0 ≤ z → curveA z < curveB z :=
    fun _ hz => curveA_lt_curveB hz
  have hPhi1_left_mono : ∀ z1 z2 : ℝ, 1 ≤ z1 → z1 ≤ z2 → z2 ≤ z0' →
      Φ1 z1 ≤ Φ1 z2 ∧ (z1 < z2 → Φ1 z1 < Φ1 z2) := by
    let gL : ℝ → ℝ := fun z => (3 / 2 - 3 * DR) * log2 z
    let gR : ℝ → ℝ := fun z => (2 - 3 * DR) * log2 z - log2 (2 * z + 3) + log2 5
    have hgL_eq : ∀ z : ℝ, 1 ≤ z → z ≤ 9 / 4 → Φ1 z = gL z := by
      intro z hz1 hz2
      have hmax : max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) = z ^ (-(1 / 2 : ℝ)) := by
        have hBA : curveB z ≤ curveA z := hB_le_A z hz1 (by linarith)
        rw [max_eq_left hBA, max_eq_left (hA_le_half z hz1 hz2)]
      dsimp [Φ1, gL]; rw [hmax]; have hz_pos : 0 < z := by linarith
      unfold log2; rw [Real.log_rpow hz_pos]; ring
    have hgR_eq : ∀ z : ℝ, 9 / 4 ≤ z → z ≤ z0' → Φ1 z = gR z := by
      intro z hz1 hz2; have hle_u : z ≤ 1102 / 100 := le_trans hz2 hz0'_le_u
      have hz_1 : 1 ≤ z := by linarith
      have hmax : max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) = curveA z := by
        have hBA : curveB z ≤ curveA z := hB_le_A z hz_1 hle_u
        rw [max_eq_left hBA, max_eq_right (hA_ge_half z hz1)]
      dsimp [Φ1, gR]; rw [hmax]; dsimp [curveA]; have hz_pos : 0 < z := by linarith
      have hA_eq : (2 + 3 / z) / 5 = (2 * z + 3) / (5 * z) := by field_simp [hz_pos.ne']
      rw [hA_eq, log2_div_sub (by linarith) (by linarith), log2_mul_add (by norm_num) hz_pos]; ring
    have hgL_strict : ∀ a b : ℝ, 1 ≤ a → a < b → b ≤ 9 / 4 → gL a < gL b := by
      intro a b ha1 hab hb2; dsimp [gL]; have hcoef : 0 < 3 / 2 - 3 * DR := by linarith
      have hlog_lt : log2 a < log2 b := by
        unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith) hab) log_two_pos
      exact mul_lt_mul_of_pos_left hlog_lt hcoef
    have hgR_strict : ∀ a b : ℝ, 9 / 4 ≤ a → a < b → b ≤ z0' → gR a < gR b :=
      fun a b ha1 hab hb2 => by
      let fR : ℝ → ℝ := fun z => (2 - 3 * DR) * Real.log z - Real.log (2 * z + 3)
      have hderiv : ∀ z ∈ Set.Icc a b, HasDerivAt fR ((2 - 3 * DR) / z - 2 / (2 * z + 3)) z :=
        fun z hz => by
        have hz_pos : 0 < z := by linarith [hz.1]
        have h1 := (Real.hasDerivAt_log hz_pos.ne').const_mul (2 - 3 * DR)
        have h2 := (Real.hasDerivAt_log (by linarith : (0 : ℝ) < 2 * z + 3).ne').comp z
          (by simpa using ((hasDerivAt_id z).const_mul 2).add_const 3 :
            HasDerivAt (fun t : ℝ => 2 * t + 3) 2 z)
        exact (h1.fun_sub h2).congr_deriv (by ring)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope fR _ hab
        (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt)
        fun z hz => hderiv z (Set.Ioo_subset_Icc_self hz)
      have hc_pos : 0 < c := by linarith [hc_mem.1]
      have hnum_pos : 0 < (2 - 6 * DR) * c + (6 - 9 * DR) := by
        rw [show (2 - 6 * DR) * c + (6 - 9 * DR) = (28 - 75 * DR) + (2 - 6 * DR) * (c - 11) by ring]
        by_cases h26 : 0 ≤ 2 - 6 * DR
        · by_cases hc11 : 11 ≤ c
          · nlinarith
          · have := mul_le_mul_of_nonneg_left (by linarith [hc_mem.1] : 9 / 4 - 11 ≤ c - 11) h26
            linarith
        · have hc_ub : c - 11 ≤ 3 * (28 - 75 * DR) / 4 := by
            have := le_trans (le_trans hc_mem.2.le hb2) (min_le_right _ _); linarith
          by_cases hc11 : 11 ≤ c
          · have := mul_le_mul (by linarith : 6 * DR - 2 ≤ 6 / 25) hc_ub (by linarith) (by norm_num)
            linarith
          · linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : 2 - 6 * DR ≤ 0)
              (by linarith : c - 11 ≤ 0)]
      have hd_pos : 0 < (2 - 3 * DR) / c - 2 / (2 * c + 3) := by
        rw [show (2 - 3 * DR) / c - 2 / (2 * c + 3) =
          ((2 - 6 * DR) * c + (6 - 9 * DR)) / (c * (2 * c + 3)) by
          field [hc_pos.ne', (by linarith : (0 : ℝ) < 2 * c + 3).ne']]
        exact div_pos hnum_pos (mul_pos hc_pos (by linarith))
      have hf_lt : fR a < fR b := by
        rcases div_pos_iff.mp (hc_eq ▸ hd_pos) with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      dsimp [gR, fR] at hf_lt ⊢; unfold log2
      have hdiv := div_lt_div_of_pos_right hf_lt log_two_pos
      simp only [sub_div, mul_div_assoc] at hdiv; linarith
    intro z1 z2 hz1 hz12 hz2; by_cases h1 : z2 ≤ 9 / 4
    · rw [hgL_eq z1 hz1 (le_trans hz12 h1), hgL_eq z2 (le_trans hz1 hz12) h1]
      exact ⟨hz12.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hgL_strict z1 z2 hz1 h h1).le,
        fun h => hgL_strict z1 z2 hz1 h h1⟩
    · have hz2_gt : 9 / 4 ≤ z2 := le_of_not_ge h1
      by_cases h2 : 9 / 4 ≤ z1
      · rw [hgR_eq z1 h2 (le_trans hz12 hz2), hgR_eq z2 hz2_gt hz2]
        exact ⟨hz12.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hgR_strict z1 z2 h2 h hz2).le,
          fun h => hgR_strict z1 z2 h2 h hz2⟩
      · have hz1_lt : z1 ≤ 9 / 4 := le_of_not_ge h2
        have h94_le_z0' : (9 / 4 : ℝ) ≤ z0' :=
          (le_trans (by norm_num) hz0_gt11.le).trans hz0'_gt_z0.le
        rw [hgL_eq z1 hz1 hz1_lt, hgR_eq z2 hz2_gt hz2]
        have h1_le : gL z1 ≤ gL (9 / 4) := hz1_lt.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h =>
          (hgL_strict z1 (9 / 4) hz1 h le_rfl).le
        have heq94 : gL (9 / 4) = gR (9 / 4) := by
          rw [← hgL_eq (9 / 4) (by norm_num) le_rfl, ← hgR_eq (9 / 4) le_rfl h94_le_z0']
        have h2_le := hgR_strict (9 / 4) z2 le_rfl (by linarith) hz2
        exact ⟨by linarith, fun _ => by linarith⟩
  have hPhi1_right_anti : ∀ z1 z2 : ℝ, u0 ≤ z1 → z1 ≤ z2 →
      Φ1 z2 ≤ Φ1 z1 ∧ (z1 < z2 → Φ1 z2 < Φ1 z1) := by
    let gB : ℝ → ℝ := fun z => (3 - 3 * DR) * log2 z - log2 (4 * z ^ 3 + 96) + log2 100
    have hgB_eq : ∀ z : ℝ, u0 ≤ z → Φ1 z = gB z := fun z hz => by
      have hz_pos : 0 < z := by { dsimp [u0] at hz; linarith }; have hA_B := (hA_lt_B z hz).le
      have hmax : max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) = curveB z := by
        rw [max_eq_right hA_B,
          max_eq_right (le_trans (hA_ge_half z (by dsimp [u0] at hz; linarith)) hA_B)]
      dsimp [Φ1, gB]; rw [hmax]; dsimp [curveB]
      rw [show (4 * z + 96 / z ^ 2) / 100 = (4 * z ^ 3 + 96) / (100 * z ^ 2) by
        field_simp [hz_pos.ne'], log2_div_sub (by positivity) (by positivity),
        log2_mul_add (by norm_num) (pow_pos hz_pos 2), log2_pow_eq hz_pos 2]; ring
    have hgB_strict : ∀ a b : ℝ, u0 ≤ a → a < b → gB b < gB a := fun a b ha hab => by
      let fB : ℝ → ℝ := fun z => (3 - 3 * DR) * Real.log z - Real.log (4 * z ^ 3 + 96)
      have hderiv : ∀ z ∈ Set.Icc a b,
          HasDerivAt fB ((3 - 3 * DR) / z - 12 * z ^ 2 / (4 * z ^ 3 + 96)) z := fun z hz => by
        have hz_pos : 0 < z := by dsimp [u0] at ha; linarith [hz.1]
        have hpow : HasDerivAt (fun t : ℝ => 4 * t ^ 3 + 96) (12 * z ^ 2) z :=
          (((hasDerivAt_pow 3 z).const_mul 4).add_const 96).congr_deriv (by ring)
        have h1 := (Real.hasDerivAt_log hz_pos.ne').const_mul (3 - 3 * DR)
        have h2 := (Real.hasDerivAt_log (by positivity : (0 : ℝ) < 4 * z ^ 3 + 96).ne').comp z
          hpow
        refine (h1.fun_sub h2).congr_deriv ?_
        simp only [div_eq_mul_inv]; ring
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope fB _ hab
        (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt)
        fun z hz => hderiv z (Set.Ioo_subset_Icc_self hz)
      have hc_ge : u0 ≤ c := le_trans ha hc_mem.1.le
      have hc_pos : 0 < c := by dsimp [u0] at hc_ge; linarith
      have hc3 : u0 ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by dsimp [u0]; norm_num) hc_ge 3
      have hnum_neg : 24 - DR * (c ^ 3 + 24) < 0 := by
        have h1 : (17 / 1000 : ℝ) * (u0 ^ 3 + 24) ≤ DR * (c ^ 3 + 24) :=
          mul_le_mul hDR_lo (by linarith) (by positivity) (by linarith)
        have h2 : 24 < (17 / 1000 : ℝ) * (u0 ^ 3 + 24) := by { dsimp [u0]; norm_num }; linarith
      have hd_neg : (3 - 3 * DR) / c - 12 * c ^ 2 / (4 * c ^ 3 + 96) < 0 := by
        rw [show (3 - 3 * DR) / c - 12 * c ^ 2 / (4 * c ^ 3 + 96) =
          3 * (24 - DR * (c ^ 3 + 24)) / (c * (c ^ 3 + 24)) by
          field [hc_pos.ne', (by positivity : (0 : ℝ) < 4 * c ^ 3 + 96).ne']]
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos hc_pos (by positivity))
      have hf_lt : fB b < fB a := by
        rcases div_neg_iff.mp (hc_eq ▸ hd_neg) with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      dsimp [gB, fB] at *; unfold log2
      have hdiv := div_lt_div_of_pos_right hf_lt log_two_pos
      simp only [sub_div, mul_div_assoc] at hdiv; linarith
    intro z1 z2 hz1 hz12; rw [hgB_eq z1 hz1, hgB_eq z2 (le_trans hz1 hz12)]
    exact ⟨hz12.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hgB_strict z1 z2 hz1 h).le,
      fun hlt => hgB_strict z1 z2 hz1 hlt⟩
  let Φ2_ub : ℝ → ℝ := fun z =>
    (1 - 3 * DR) * log2 z - (1 / 2 : ℝ) * log2 (max (curveF z) (curveB z ^ 2))
  have hPhi2_ub_cont : ContinuousOn Φ2_ub (Set.Icc z0 u) := by
    have hz_pos : ∀ z ∈ Set.Icc z0 u, z ≠ 0 := fun z hz => by linarith [hz.1, hz0_gt11]
    have hmax_pos : ∀ z ∈ Set.Icc z0 u, max (curveF z) (curveB z ^ 2) ≠ 0 := fun z _ =>
      ne_of_gt (lt_of_lt_of_le (by dsimp [curveF]; positivity) (le_max_left _ _))
    refine ContinuousOn.sub (continuousOn_const.mul (ContinuousOn.div (continuousOn_id.log hz_pos)
      continuousOn_const fun _ _ => log_two_pos.ne')) (continuousOn_const.mul (ContinuousOn.div
      (ContinuousOn.log (ContinuousOn.sup
        (by
          unfold curveF; exact ((continuousOn_const.add (continuousOn_const.div
            (continuousOn_id.pow 2) fun z hz => pow_ne_zero 2 (hz_pos z hz))).div
            continuousOn_const fun _ _ => by norm_num))
        (ContinuousOn.pow
          (by
            unfold curveB; exact (((continuousOn_const.mul continuousOn_id).add
              (continuousOn_const.div (continuousOn_id.pow 2)
                fun z hz => pow_ne_zero 2 (hz_pos z hz))).div
              continuousOn_const fun _ _ => by norm_num)) 2)) hmax_pos)
      continuousOn_const fun _ _ => log_two_pos.ne'))
  obtain ⟨zm, hzm_mem, hzm_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨u, (by linarith : z0 ≤ u), le_rfl⟩ hPhi2_ub_cont
  have hΦ1_le_R1 : ∀ z : ℝ, 1 ≤ z → Φ1 z ≤ R_b T 1 D := fun z hz => by
    let s := 3 * log2 z; have hs_nn : 0 ≤ s := mul_nonneg (by norm_num) (log2_nonneg hz)
    have hz_eq : (2 : ℝ) ^ (s / 3) = z := by
      dsimp [s]; rw [show 3 * log2 z / 3 = log2 z by ring]
      exact two_rpow_log2 (lt_of_lt_of_le zero_lt_one hz)
    have hmem := le_csSup (R_b_obj_bddAbove T 1 hD0) ⟨s, hs_nn, rfl⟩
    rw [show (D : ℝ) = DR from rfl, hObj1 s hs_nn, hz_eq] at hmem; exact hmem
  have hzm_lt_Phi1 : Φ2_ub zm < Φ1 zm := by
    have hzm_gt11 : 11 < zm := lt_of_lt_of_le hz0_gt11 hzm_mem.1
    have hzm_pos : 0 < zm := lt_trans (by norm_num) hzm_gt11
    have hF_gt_A2 : curveA zm ^ 2 < curveF zm := curveF_gt_curveA_sq hzm_gt11
    have hF_gt_B2 : curveB zm ^ 2 < curveF zm := curveF_gt_curveB_sq hzm_gt11 hzm_mem.2
    have hF_gt_half2 : (zm ^ (-(1 / 2 : ℝ))) ^ 2 < curveF zm :=
      lt_of_le_of_lt (pow_le_pow_left₀ (Real.rpow_nonneg hzm_pos.le _)
        (hA_ge_half zm (le_trans (by norm_num) hzm_gt11.le)) 2) hF_gt_A2
    have hS1_pos : 0 < max (zm ^ (-(1 / 2 : ℝ))) (max (curveA zm) (curveB zm)) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hzm_pos _) (le_max_left _ _)
    have hS1_sq_lt : max (zm ^ (-(1 / 2 : ℝ))) (max (curveA zm) (curveB zm)) ^ 2 <
        max (curveF zm) (curveB zm ^ 2) := by
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      rcases max_choice (zm ^ (-(1 / 2 : ℝ))) (max (curveA zm) (curveB zm)) with h1 | h1 <;> rw [h1]
      · exact hF_gt_half2
      · rcases max_choice (curveA zm) (curveB zm) with h2 | h2 <;> rw [h2]
        · exact hF_gt_A2
        · exact hF_gt_B2
    have hlog_lt : log2 (max (zm ^ (-(1 / 2 : ℝ))) (max (curveA zm) (curveB zm)) ^ 2) <
        log2 (max (curveF zm) (curveB zm ^ 2)) := by
      unfold log2
      exact div_lt_div_of_pos_right (Real.log_lt_log (pow_pos hS1_pos 2) hS1_sq_lt) log_two_pos
    rw [log2_pow_eq hS1_pos 2] at hlog_lt; dsimp [Φ2_ub, Φ1]; linarith [hlog_lt]
  let M_cap := max (Φ1 z0) (max (Φ2_ub zm) (Φ1 u))
  have hM_lt : M_cap < R_b T 1 D := by
    refine max_lt ?_ (max_lt ?_ ?_)
    · exact lt_of_lt_of_le
        ((hPhi1_left_mono z0 z0' (by linarith [hz0_gt11]) hz0'_gt_z0.le le_rfl).2 hz0'_gt_z0)
        (hΦ1_le_R1 z0' (by linarith [hz0_gt11, hz0'_gt_z0]))
    · exact lt_of_lt_of_le hzm_lt_Phi1 (hΦ1_le_R1 zm (by linarith [hz0_gt11, hzm_mem.1]))
    · exact lt_of_lt_of_le ((hPhi1_right_anti u0 u le_rfl hu0_lt_u.le).2 hu0_lt_u)
        (hΦ1_le_R1 u0 (by dsimp [u0]; norm_num))
  have hR2_le_M : R_b T 2 D / 2 ≤ M_cap := by
    rw [div_le_iff₀ (by norm_num)]
    refine csSup_le ⟨0, 0, le_rfl, by unfold C_b; simp [V_b_zero]⟩ ?_; rintro v ⟨s, hs, rfl⟩
    let z := (2 : ℝ) ^ (s / 3); have hz1 : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
    have hstep1 : (C_b T 2 s - s * ((2 : ℕ+).1 : ℝ) * DR) / 2 ≤ M_cap := by
      by_cases h1 : z ≤ z0
      · have hPhi := (hPhi1_left_mono z z0 hz1 h1 hz0'_gt_z0.le).1
        have := hObj2_le_Phi1 s hs; exact le_trans (le_trans this hPhi) (le_max_left _ _)
      · have hz_gt_z0 : z0 ≤ z := le_of_not_ge h1
        by_cases h2 : z ≤ u
        · have h2ub : (C_b T 2 s - s * ((2 : ℕ+).1 : ℝ) * DR) / 2 ≤ Φ2_ub z := hObj2 s hs
          have hm := hzm_max ⟨hz_gt_z0, h2⟩
          exact le_trans (le_trans h2ub hm) (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hz_ge_u : u ≤ z := le_of_not_ge h2
          have hPhi := (hPhi1_right_anti u z hu0_lt_u.le hz_ge_u).1; have := hObj2_le_Phi1 s hs
          exact le_trans (le_trans this hPhi) (le_trans (le_max_right _ _) (le_max_right _ _))
    dsimp only [DR] at hstep1; exact (div_le_iff₀ (by norm_num)).mp hstep1
  exact lt_of_le_of_lt hR2_le_M hM_lt

/-- Direct `100 × 30 × 3` binary gap witness (§19.5):
    exact curves `S_1(z) = max(z^(-1/2), A(z), B(z))`, `S_2(z) ≥ max(F(z), B(z)^2)`, and strict
    separation `R_J ≤ R_2/2 < log2 (185/84) < R_C` at `D = 1/3` (plus across `[17/1000, 28/75)`). -/
theorem witness_100x30x3_gap_core : (∀ x q a, table100.c x q a = 0 ∨ table100.c x q a = 1) ∧
    (∀ s : ℝ, 0 ≤ s → (2 : ℝ) ^ (s / 3) * V_b table100 1 s =
      max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3))))) ∧
    (∀ s : ℝ, 0 ≤ s → max (curveF ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)) ^ 2) ≤
        ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b table100 2 s) ∧
    (let h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
     R_J table100 (1 / 3) h13 ≤ R_b table100 2 (1 / 3) / 2 ∧
     R_b table100 2 (1 / 3) / 2 < log2 (185 / 84) ∧ log2 (185 / 84) < R_C table100 (1 / 3) h13) ∧
    (∀ (D : ℚ) (hD_lo : 17 / 1000 ≤ D), D < 28 / 75 →
      let hD0 : 0 ≤ D := by linarith [hD_lo]
      R_J table100 D hD0 ≤ R_b table100 2 D / 2 ∧ R_b table100 2 D / 2 < R_C table100 D hD0) := by
  have hbin : ∀ x q a, table100.c x q a = 0 ∨ table100.c x q a = 1 := by
    intro x q a; rw [table100_c_apply]; dsimp only
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  obtain ⟨h1, h2⟩ := separation_100_50_from_curves table100 table100_S1_eq table100_S2_ge
  exact ⟨hbin, table100_S1_eq, table100_S2_ge, h1, h2⟩
end Witness100x30x3
end TwoActionAnd100x30x3
end UMT2
