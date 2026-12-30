/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Real
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Field

/-!
# UMT-2 Chapter 3: Hypergraph Coloring, Fractional Cover LP & Minimal Witnesses

Formalizes:
1. Weak & strong fractional-cover minimax duality and minimal forbidden-set bound (`≤ |A|`).
2. General Hahn-Banach upper-vector realization, causal converse, and `R_J`, `R_L` bridges.
3. Single-price conflict graph tensor inequality (`conflict_graph_tensor_ineq`) and
   exact rate formula (`theorem_G_exact_formula`).
4. Minimality lemmas (`single_action_zero_rate`, `single_question_g_concave`) and the
   `2 × 1 × 2` Hamming witness (`hamming_2x1x2_witness`).
5. The `6 × 6 × 3` witness `A` at `D = 7/24` with `ℤ/3` cyclic symmetry reduction and
   truncated polynomial certificate at `N = 240` (`witness_A_L2_separation`).
6. The `3 × 4 × 2` minimal-action witness at `H = 10^50`, `d = 3749/500` using monotone
   fixed-point binary squaring (`witness_3x4x2_minimal_action`).
7. The `3 × 2 × 3` minimal-question witness at `H = 10^16`, `d = 991/100` with deletion
   minimality and 1-price control (`witness_3x2x3_minimal_question`).
-/

@[expose] public section

namespace UMT2

open scoped BigOperators Pointwise

lemma pnat_one_val : (1 : ℕ+).1 = 1 := rfl
lemma pnat_two_val : (2 : ℕ+).1 = 2 := rfl

private lemma ch03_sum_fin1 {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ := by
  subst hn; exact Fin.sum_univ_one f

private lemma ch03_sum_fin2 {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; exact Fin.sum_univ_two f

private lemma ch03_sum_fin3 {n : ℕ} (hn : n = 3) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hn; exact Fin.sum_univ_three f

private lemma ch03_inner_Vb_nonempty (T : LossTable) (b : ℕ+) (s : ℝ) (P : Word T.X b.1 → ℝ) :
    { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
      IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) }.Nonempty :=
  ⟨_, fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩

private lemma ch03_outer_Vb_nonempty (T : LossTable) (b : ℕ+) (s : ℝ) :
    { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
      v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } }.Nonempty := by
  let u0 : Word T.X b.1 := (word_nonempty T b).some
  exact ⟨_, fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩

private lemma ch03_exists_linear_le_rpow (C : ℝ) (_hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → (n : ℝ) * C ≤ (2 : ℝ) ^ ((n : ℝ) * δ) := by
  let a : ℝ := δ * Real.log 2
  have ha_pos : 0 < a := mul_pos hδ log_two_pos
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * C / a ^ 2)
  refine ⟨m, fun n hn => ?_⟩
  have hn_ge : 2 * C / a ^ 2 ≤ (n : ℝ) := le_trans hm (by exact_mod_cast hn)
  have hna_nn : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg n) ha_pos.le
  have hexp := Real.quadratic_le_exp_of_nonneg hna_nn
  have hrpow : (2 : ℝ) ^ ((n : ℝ) * δ) = Real.exp ((n : ℝ) * a) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp [a]; ring
  rw [hrpow]
  have hsq_le : (n : ℝ) * C ≤ ((n : ℝ) * a) ^ 2 / 2 := by
    have h1 : 2 * C ≤ (n : ℝ) * a ^ 2 := (div_le_iff₀ (pow_pos ha_pos 2)).mp hn_ge
    have h2 : (n : ℝ) * (2 * C) ≤ (n : ℝ) * ((n : ℝ) * a ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    linarith [show ((n : ℝ) * a) ^ 2 / 2 = ((n : ℝ) * ((n : ℝ) * a ^ 2)) / 2 by ring]
  linarith [show (0 : ℝ) ≤ 1 + (n : ℝ) * a by linarith]

/-!
## Section 1: Elementary Helpers, Linear Dependence, Fixed-Point Powers & Truncated Polynomials
-/

section Helpers

/-- Linear dependence of `m > k` vectors in `Fin k → ℝ` by Gaussian elimination induction. -/
theorem exists_nontrivial_linear_dep {k m : ℕ} (hk : k < m) (v : Fin m → Fin k → ℝ) :
    ∃ c : Fin m → ℝ, (∃ i₀ : Fin m, c i₀ ≠ 0) ∧ ∀ j : Fin k, ∑ i : Fin m, c i * v i j = 0 := by
  induction k generalizing m with
  | zero =>
    let i0 : Fin m := ⟨0, Nat.zero_lt_of_lt hk⟩
    refine ⟨fun i => if i = i0 then 1 else 0, ⟨i0, by simp⟩, ?_⟩
    intro j
    exact Fin.elim0 j
  | succ k ih =>
    let lastJ : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    by_cases hall : ∀ i : Fin m, v i lastJ = 0
    · have hk' : k < m := Nat.lt_of_succ_lt hk
      obtain ⟨c, hc_nz, hc_eq⟩ := ih hk' (fun i j => v i ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      refine ⟨c, hc_nz, fun j => ?_⟩
      by_cases hj : j.1 < k
      · have hj_eq : j = ⟨j.1, Nat.lt_succ_of_lt hj⟩ := by ext; rfl
        rw [hj_eq]
        exact hc_eq ⟨j.1, hj⟩
      · have hj_eq : j = lastJ := by
          ext
          change j.1 = k
          have : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
          omega
        rw [hj_eq]
        exact Finset.sum_eq_zero (fun i _ => by rw [hall i, mul_zero])
    · push Not at hall
      obtain ⟨iStar, hiStar⟩ := hall
      have hm_pos : 0 < m := Nat.zero_lt_of_lt hk
      have hk_lt : k < m - 1 := by omega
      let emb : Fin (m - 1) → Fin m := fun r =>
        if h : r.1 < iStar.1 then ⟨r.1, Nat.lt_trans h iStar.2⟩
        else ⟨r.1 + 1, by omega⟩
      have hemb_inj : Function.Injective emb := by
        intro r1 r2 hr
        dsimp [emb] at hr
        by_cases h1 : r1.1 < iStar.1 <;> by_cases h2 : r2.1 < iStar.1
        · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at hr
          exact Fin.ext hr
        · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at hr
          omega
        · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at hr
          omega
        · simp only [h1, ↓reduceDIte, h2, Fin.ext_iff] at hr
          exact Fin.ext (by omega)
      have hemb_ne : ∀ r : Fin (m - 1), emb r ≠ iStar := by
        intro r hr
        dsimp [emb] at hr
        by_cases h1 : r.1 < iStar.1
        · simp only [h1, ↓reduceDIte, Fin.ext_iff] at hr
          omega
        · simp only [h1, ↓reduceDIte, Fin.ext_iff] at hr
          omega
      let w : Fin (m - 1) → Fin k → ℝ := fun r j =>
        v (emb r) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ -
          (v (emb r) lastJ / v iStar lastJ) * v iStar ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      obtain ⟨d, ⟨r0, hr0⟩, hd_eq⟩ := ih hk_lt w
      let c : Fin m → ℝ := fun i =>
        if i = iStar then -(∑ r : Fin (m - 1), d r * (v (emb r) lastJ / v iStar lastJ))
        else ∑ r : Fin (m - 1), if emb r = i then d r else 0
      refine ⟨c, ⟨emb r0, ?_⟩, fun j => ?_⟩
      · have hne := hemb_ne r0
        dsimp [c]
        simp only [hne, ↓reduceIte]
        have hsum : (∑ r : Fin (m - 1), if emb r = emb r0 then d r else 0) = d r0 := by
          rw [Finset.sum_eq_single r0]
          · simp
          · intro r _ hr
            simp [hemb_inj.ne hr]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ r0))
        rw [hsum]
        exact hr0
      · have hsplit :
            ∑ i : Fin m, c i * v i j =
              c iStar * v iStar j +
                ∑ r : Fin (m - 1), d r * v (emb r) j := by
          have h_emb_sum :
              ∑ r : Fin (m - 1), d r * v (emb r) j =
                ∑ i ∈ Finset.univ.erase iStar, c i * v i j := by
            have hbi :
                Finset.image emb Finset.univ = Finset.univ.erase iStar := by
              ext i
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
              constructor
              · rintro ⟨r, rfl⟩
                exact ⟨hemb_ne r, trivial⟩
              · rintro ⟨hne, _⟩
                by_cases hlt : i.1 < iStar.1
                · refine ⟨⟨i.1, Nat.lt_of_lt_of_le hlt (Nat.le_pred_of_lt iStar.2)⟩, ?_⟩
                  dsimp [emb]
                  simp [hlt]
                · have hgt : iStar.1 < i.1 :=
                    Nat.lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hne (Fin.ext heq.symm))
                  refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
                  dsimp [emb]
                  have hnot : ¬ (i.1 - 1 < iStar.1) := by omega
                  simp only [hnot, ↓reduceDIte]
                  ext
                  dsimp
                  omega
            rw [← hbi, Finset.sum_image (fun r1 _ r2 _ hr => hemb_inj hr)]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            dsimp [c]
            simp only [hemb_ne r, ↓reduceIte]
            have hsum_single : (∑ r' : Fin (m - 1), if emb r' = emb r then d r' else 0) = d r := by
              rw [Finset.sum_eq_single r]
              · simp
              · intro r' _ hr'
                simp [hemb_inj.ne hr']
              · intro hmem
                exact False.elim (hmem (Finset.mem_univ r))
            rw [hsum_single]
          rw [h_emb_sum, ← Finset.add_sum_erase Finset.univ (fun i =>
            c i * v i j) (Finset.mem_univ iStar)]
        rw [hsplit]
        dsimp [c]
        simp only [↓reduceIte]
        by_cases hj : j.1 < k
        · have hd_j := hd_eq ⟨j.1, hj⟩
          have hsum_w :
              ∑ r : Fin (m - 1), d r * w r ⟨j.1, hj⟩ =
                (∑ r : Fin (m - 1), d r * v (emb r) j) -
                  (∑ r : Fin (m - 1), d r * (v (emb r) lastJ / v iStar lastJ)) * v iStar j := by
            dsimp [w]
            calc
              ∑ r : Fin (m - 1), d r * (v (emb r) j - (v (emb r) lastJ / v iStar lastJ) * v iStar j)
                  = ∑ r : Fin (m - 1),
                      (d r * v (emb r) j - (d r * (v (emb r) lastJ / v iStar lastJ)) * v iStar j) :=
                        by
                    refine Finset.sum_congr rfl (fun r _ => by ring)
              _ = (∑ r : Fin (m - 1), d r * v (emb r) j) -
                    ∑ r : Fin (m - 1), (d r * (v (emb r) lastJ / v iStar lastJ)) * v iStar j := by
                    rw [Finset.sum_sub_distrib]
              _ = (∑ r : Fin (m - 1), d r * v (emb r) j) -
                    (∑ r : Fin (m - 1), d r * (v (emb r) lastJ / v iStar lastJ)) * v iStar j := by
                    rw [Finset.sum_mul]
          linarith
        · have hj_eq : j = lastJ := by
            ext
            change j.1 = k
            have : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
            omega
          rw [hj_eq]
          have hterm :
              ∑ r : Fin (m - 1), d r * v (emb r) lastJ =
                (∑ r : Fin (m - 1), d r * (v (emb r) lastJ / v iStar lastJ)) * v iStar lastJ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun r _ => ?_)
            field_simp [hiStar]
          linarith

lemma isProbDist_one_iff {α : Type*} [Fintype α] [Subsingleton α] (x0 : α) (p : α → ℝ) :
    IsProbDist p ↔ p x0 = 1 := by
  constructor
  · intro hp
    have hsum : ∑ x : α, p x = p x0 :=
      Finset.sum_eq_single x0 (fun y _ hy => False.elim (hy (Subsingleton.elim y x0))) (fun h =>
        False.elim (h (Finset.mem_univ x0)))
    linarith [hp.2]
  · intro hx
    refine ⟨fun x => by rw [Subsingleton.elim x x0, hx]; exact zero_le_one, ?_⟩
    rw [Finset.sum_eq_single x0 (fun y _ hy => False.elim (hy (Subsingleton.elim y x0)))
      (fun h => False.elim (h (Finset.mem_univ x0))), hx]

lemma isUpperVector_one_iff (T : LossTable) (l : Fin T.X → ℝ) :
    IsUpperVector T 1 (fun u : Word T.X 1 => l (u 0)) ↔
      (∀ x, 0 ≤ l x ∧ l x ≤ 1) ∧
      ∀ p : Fin T.X → ℝ, IsProbDist p → g T p ≤ ∑ x : Fin T.X, p x * l x := by
  constructor
  · rintro ⟨hl0, hl1, hmu⟩
    refine ⟨fun x => ⟨hl0 (fun _ => x), ?_⟩, fun p hp => ?_⟩
    · have h1 : l x ≤ ((1 : ℕ+).1 : ℝ) := hl1 (fun _ => x)
      rw [pnat_one_val, Nat.cast_one] at h1
      exact h1
    let z0 : Fin (1 : ℕ+).1 := ⟨0, PNat.pos 1⟩
    have hi0 : ∀ i : Fin (1 : ℕ+).1, i = z0 := fun i =>
      Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 pnat_one_val))
    let μ : Word T.X (1 : ℕ+).1 → ℝ := fun u => p (u z0)
    have hμ : IsProbDist μ := by
      refine ⟨fun u => hp.1 (u z0), ?_⟩
      let e : Word T.X (1 : ℕ+).1 ≃ Fin T.X :=
        { toFun := fun u => u z0
          invFun := fun x _ => x
          left_inv := fun u => by ext i; rw [hi0 i]
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e.symm]
      simpa [μ, e] using hp.2
    have hspec := hmu μ hμ
    have hm_eq :
        (fun x : Fin T.X => ∑ u : Word T.X (1 : ℕ+).1, if u z0 = x then μ u else 0) = p := by
      funext x
      let u0 : Word T.X (1 : ℕ+).1 := fun _ => x
      rw [Finset.sum_eq_single u0]
      · simp [u0, μ]
      · intro u _ hu
        have hne : u z0 ≠ x := fun h => hu (by ext i; rw [hi0 i, h])
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ u0))
    have hrhs : ∑ u : Word T.X (1 : ℕ+).1, μ u * l (u 0) = ∑ x : Fin T.X, p x * l x := by
      let e : Word T.X (1 : ℕ+).1 ≃ Fin T.X :=
        { toFun := fun u => u z0
          invFun := fun x _ => x
          left_inv := fun u => by ext i; rw [hi0 i]
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp [μ, e]
    have hsum1 :
        ∑ i : Fin (1 : ℕ+).1,
          g T (fun x => ∑ u : Word T.X (1 : ℕ+).1, if u i = x then μ u else 0) = g T p := by
      rw [Finset.sum_eq_single z0]
      · rw [hm_eq]
      · intro i _ hi
        exact False.elim (hi (hi0 i))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ z0))
    rw [hsum1, hrhs] at hspec
    exact hspec
  · rintro ⟨hlb, hgp⟩
    refine ⟨fun u => (hlb (u 0)).1, ?_, fun μ hμ => ?_⟩
    · intro u
      have h2 := (hlb (u 0)).2
      rw [pnat_one_val, Nat.cast_one]
      exact h2
    let z0 : Fin (1 : ℕ+).1 := ⟨0, PNat.pos 1⟩
    have hi0 : ∀ i : Fin (1 : ℕ+).1, i = z0 := fun i =>
      Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 pnat_one_val))
    have hm :
        IsProbDist (fun x : Fin T.X =>
          ∑ u : Word T.X (1 : ℕ+).1, if u z0 = x then μ u else 0) :=
      marginal_isProbDist hμ z0
    have hsum1 :
        ∑ i : Fin (1 : ℕ+).1,
          g T (fun x => ∑ u : Word T.X (1 : ℕ+).1, if u i = x then μ u else 0) =
        g T (fun x => ∑ u : Word T.X (1 : ℕ+).1, if u z0 = x then μ u else 0) := by
      rw [Finset.sum_eq_single z0]
      · intro i _ hi; exact False.elim (hi (hi0 i))
      · intro hmem; exact False.elim (hmem (Finset.mem_univ z0))
    rw [hsum1]
    have hle := hgp _ hm
    have hrhs :
        ∑ x : Fin T.X, (∑ u : Word T.X (1 : ℕ+).1, if u z0 = x then μ u else 0) * l x =
        ∑ u : Word T.X (1 : ℕ+).1, μ u * l (u 0) := by
      calc
        ∑ x : Fin T.X, (∑ u : Word T.X (1 : ℕ+).1, if u z0 = x then μ u else 0) * l x
            = ∑ x : Fin T.X,
                ∑ u : Word T.X (1 : ℕ+).1, (if u z0 = x then μ u * l x else 0) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun u _ => by by_cases h : u z0 = x <;> simp [h])
        _ = ∑ u : Word T.X (1 : ℕ+).1,
              ∑ x : Fin T.X, (if u z0 = x then μ u * l x else 0) := Finset.sum_comm
        _ = ∑ u : Word T.X (1 : ℕ+).1, μ u * l (u z0) :=
              Finset.sum_congr rfl (fun u _ => by simp)
        _ = ∑ u : Word T.X (1 : ℕ+).1, μ u * l (u 0) :=
              Finset.sum_congr rfl (fun u _ => rfl)
    rw [← hrhs]
    exact hle

lemma pi_eq_sum_single {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℝ) :
    v = ∑ x : α, v x • Pi.single x (1 : ℝ) := by
  ext y
  simp [Pi.single_apply]

lemma linear_functional_apply {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → ℝ) →L[ℝ] ℝ) (v : α → ℝ) :
    f v = ∑ x : α, v x * f (Pi.single x 1) := by
  conv_lhs => rw [pi_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [map_smul, smul_eq_mul]

/-- Base `2^40` fixed-point rational power bounding (avoids raw `10^50` power expansion). -/
def fpBase : ℕ := 2 ^ 40

lemma fpBase_pos : 0 < fpBase := by
  unfold fpBase
  positivity

def ratUp (q : ℚ) : ℕ := (q.num.toNat * fpBase + q.den - 1) / q.den

def ratDn (q : ℚ) : ℕ := (q.num.toNat * fpBase) / q.den

def natDivUp (num den : ℕ) : ℕ := (num * fpBase + den - 1) / den

def natDivDn (num den : ℕ) : ℕ := (num * fpBase) / den

def mulUp (a b : ℕ) : ℕ := (a * b + fpBase - 1) / fpBase

def mulDn (a b : ℕ) : ℕ := (a * b) / fpBase

def powUpFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, a, n =>
    if n = 0 then acc
    else
      let acc' := if n % 2 = 1 then mulUp acc a else acc
      powUpFuel fuel acc' (mulUp a a) (n / 2)

def powUpAux (acc a n : ℕ) : ℕ := powUpFuel (n + 1) acc a n

def powUp (a n : ℕ) : ℕ := powUpAux fpBase a n

def powDnFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, a, n =>
    if n = 0 then acc
    else
      let acc' := if n % 2 = 1 then mulDn acc a else acc
      powDnFuel fuel acc' (mulDn a a) (n / 2)

def powDnAux (acc a n : ℕ) : ℕ := powDnFuel (n + 1) acc a n

def powDn (a n : ℕ) : ℕ := powDnAux fpBase a n

private lemma powUpFuel_congr : ∀ (n f1 f2 acc a : ℕ), n < f1 → n < f2 →
    powUpFuel f1 acc a n = powUpFuel f2 acc a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f1 f2 acc a h1 h2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        dsimp [powUpFuel]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          exact ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
            f1' f2' _ _ (by omega) (by omega)

private lemma powUpAux_unfold (acc a n : ℕ) :
    powUpAux acc a n =
      if n = 0 then acc
      else powUpAux (if n % 2 = 1 then mulUp acc a else acc) (mulUp a a) (n / 2) := by
  dsimp [powUpAux]
  conv_lhs => unfold powUpFuel
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact powUpFuel_congr (n / 2) n (n / 2 + 1) _ _ (by omega) (by omega)

private lemma powDnFuel_congr : ∀ (n f1 f2 acc a : ℕ), n < f1 → n < f2 →
    powDnFuel f1 acc a n = powDnFuel f2 acc a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f1 f2 acc a h1 h2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        dsimp [powDnFuel]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          exact ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
            f1' f2' _ _ (by omega) (by omega)

private lemma powDnAux_unfold (acc a n : ℕ) :
    powDnAux acc a n =
      if n = 0 then acc
      else powDnAux (if n % 2 = 1 then mulDn acc a else acc) (mulDn a a) (n / 2) := by
  dsimp [powDnAux]
  conv_lhs => unfold powDnFuel
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact powDnFuel_congr (n / 2) n (n / 2 + 1) _ _ (by omega) (by omega)

private lemma nat_le_mul_div_ceil (m d : ℕ) (hd : 0 < d) :
    m ≤ d * ((m + d - 1) / d) := by
  have hdiv := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  omega

private lemma nat_mul_le_rat {a b c d : ℕ} (h : a * b ≤ c * d) :
    (a : ℚ) * (b : ℚ) ≤ (c : ℚ) * (d : ℚ) := by
  exact_mod_cast h

private lemma le_ratUp_aux (q : ℚ) (hq : 0 ≤ q) (B : ℕ) (hB : 0 < B) :
    q ≤ (((q.num.toNat * B + q.den - 1) / q.den : ℕ) : ℚ) / (B : ℚ) := by
  have hnum : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hq_eq : q = (q.num.toNat : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    congr 1
    exact_mod_cast hnum.symm
  have hden : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hfp : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  conv_lhs => rw [hq_eq]
  rw [div_le_div_iff₀ hden hfp]
  have hnat : q.num.toNat * B ≤ q.den * ((q.num.toNat * B + q.den - 1) / q.den) :=
    nat_le_mul_div_ceil (q.num.toNat * B) q.den (Nat.pos_of_ne_zero q.den_nz)
  have hnat' : q.num.toNat * B ≤ ((q.num.toNat * B + q.den - 1) / q.den) * q.den := by
    linarith
  exact nat_mul_le_rat hnat'

lemma le_ratUp {q : ℚ} (hq : 0 ≤ q) : q ≤ (ratUp q : ℚ) / (fpBase : ℚ) :=
  le_ratUp_aux q hq fpBase fpBase_pos

private lemma ratDn_le_aux (q : ℚ) (hq : 0 ≤ q) (B : ℕ) (hB : 0 < B) :
    (((q.num.toNat * B) / q.den : ℕ) : ℚ) / (B : ℚ) ≤ q := by
  have hnum : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hq_eq : q = (q.num.toNat : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    congr 1
    exact_mod_cast hnum.symm
  have hden : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hfp : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  conv_rhs => rw [hq_eq]
  rw [div_le_div_iff₀ hfp hden]
  have hnat : ((q.num.toNat * B) / q.den) * q.den ≤ q.num.toNat * B :=
    Nat.div_mul_le_self (q.num.toNat * B) q.den
  exact nat_mul_le_rat hnat

lemma ratDn_le {q : ℚ} (hq : 0 ≤ q) : (ratDn q : ℚ) / (fpBase : ℚ) ≤ q :=
  ratDn_le_aux q hq fpBase fpBase_pos

lemma mulUp_spec (a b : ℕ) :
    ((a : ℚ) / fpBase) * ((b : ℚ) / fpBase) ≤ (mulUp a b : ℚ) / fpBase := by
  have hfp : (0 : ℚ) < (fpBase : ℚ) := Nat.cast_pos.mpr fpBase_pos
  have hnat : a * b ≤ fpBase * mulUp a b := nat_le_mul_div_ceil (a * b) fpBase fpBase_pos
  have hq : (a : ℚ) * (b : ℚ) ≤ (mulUp a b : ℚ) * (fpBase : ℚ) := by exact_mod_cast (by linarith)
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hfp hfp) hfp]
  nlinarith

lemma mulDn_spec (a b : ℕ) :
    (mulDn a b : ℚ) / fpBase ≤ ((a : ℚ) / fpBase) * ((b : ℚ) / fpBase) := by
  have hfp : (0 : ℚ) < (fpBase : ℚ) := Nat.cast_pos.mpr fpBase_pos
  have hnat : mulDn a b * fpBase ≤ a * b := Nat.div_mul_le_self (a * b) fpBase
  have hq : (mulDn a b : ℚ) * (fpBase : ℚ) ≤ (a : ℚ) * (b : ℚ) := by exact_mod_cast hnat
  rw [div_mul_div_comm, div_le_div_iff₀ hfp (mul_pos hfp hfp)]
  nlinarith

lemma powUpAux_spec : ∀ (n acc a : ℕ) (x y : ℚ),
    0 ≤ x → 0 ≤ y → x ≤ (acc : ℚ) / fpBase → y ≤ (a : ℚ) / fpBase →
    x * y ^ n ≤ (powUpAux acc a n : ℚ) / fpBase := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro acc a x y hx hy hxa hya
    by_cases hn : n = 0
    · subst hn
      rw [powUpAux_unfold]
      simp [hxa]
    · have hhalf_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hsq : y * y ≤ (mulUp a a : ℚ) / fpBase :=
        le_trans (mul_le_mul hya hya hy (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (mulUp_spec a a)
      have hpow_eq : y ^ n = (if n % 2 = 1 then y else 1) * (y * y) ^ (n / 2) := by
        have hdecomp : n = n % 2 + 2 * (n / 2) := by omega
        conv_lhs => rw [hdecomp, pow_add, pow_mul, sq]
        rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
        · simp [hmod]
        · simp [hmod]
      rw [powUpAux_unfold]
      simp only [hn, ↓reduceIte]
      rw [hpow_eq]
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have hmod_false : (n % 2 = 1) = False := by simp [hmod]
        simp only [hmod_false, ↓reduceIte, one_mul]
        exact ih (n / 2) hhalf_lt acc (mulUp a a) x (y * y) hx (mul_nonneg hy hy) hxa hsq
      · simp only [hmod, ↓reduceIte]
        have hxy_le : x * y ≤ (mulUp acc a : ℚ) / fpBase :=
          le_trans (mul_le_mul hxa hya hy (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
            (mulUp_spec acc a)
        rw [← mul_assoc]
        exact ih (n / 2) hhalf_lt (mulUp acc a) (mulUp a a) (x * y) (y * y)
          (mul_nonneg hx hy) (mul_nonneg hy hy) hxy_le hsq

lemma powUp_spec {q : ℚ} (hq : 0 ≤ q) (n : ℕ) :
    q ^ n ≤ (powUp (ratUp q) n : ℚ) / fpBase := by
  have h1 : (1 : ℚ) ≤ (fpBase : ℚ) / fpBase := by
    rw [div_self (Nat.cast_ne_zero.mpr fpBase_pos.ne')]
  have h := powUpAux_spec n fpBase (ratUp q) 1 q zero_le_one hq h1 (le_ratUp hq)
  simpa [powUp] using h

lemma powDnAux_spec : ∀ (n acc a : ℕ) (x y : ℚ),
    0 ≤ x → 0 ≤ y → (acc : ℚ) / fpBase ≤ x → (a : ℚ) / fpBase ≤ y →
    (powDnAux acc a n : ℚ) / fpBase ≤ x * y ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro acc a x y hx hy hxa hya
    by_cases hn : n = 0
    · subst hn
      rw [powDnAux_unfold]
      simp [hxa]
    · have hhalf_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hsq : (mulDn a a : ℚ) / fpBase ≤ y * y := by
        refine le_trans (mulDn_spec a a) ?_
        exact mul_le_mul hya hya (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hy
      have hpow_eq : y ^ n = (if n % 2 = 1 then y else 1) * (y * y) ^ (n / 2) := by
        have hdecomp : n = n % 2 + 2 * (n / 2) := by omega
        conv_lhs => rw [hdecomp, pow_add, pow_mul, sq]
        rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
        · simp [hmod]
        · simp [hmod]
      rw [powDnAux_unfold]
      simp only [hn, ↓reduceIte]
      rw [hpow_eq]
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have hmod_false : (n % 2 = 1) = False := by simp [hmod]
        simp only [hmod_false, ↓reduceIte, one_mul]
        exact ih (n / 2) hhalf_lt acc (mulDn a a) x (y * y) hx (mul_nonneg hy hy) hxa hsq
      · simp only [hmod, ↓reduceIte]
        have hxy_le : (mulDn acc a : ℚ) / fpBase ≤ x * y := by
          refine le_trans (mulDn_spec acc a) ?_
          exact mul_le_mul hxa hya (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hx
        rw [← mul_assoc]
        exact ih (n / 2) hhalf_lt (mulDn acc a) (mulDn a a) (x * y) (y * y)
          (mul_nonneg hx hy) (mul_nonneg hy hy) hxy_le hsq

lemma powDn_spec {q : ℚ} (hq : 0 ≤ q) (n : ℕ) :
    (powDn (ratDn q) n : ℚ) / fpBase ≤ q ^ n := by
  have h1 : (fpBase : ℚ) / fpBase ≤ 1 := by
    rw [div_self (Nat.cast_ne_zero.mpr fpBase_pos.ne')]
  have h := powDnAux_spec n fpBase (ratDn q) 1 q zero_le_one hq h1 (ratDn_le hq)
  simpa [powDn] using h

lemma le_natDivUp {a b : ℕ} (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (natDivUp a b : ℚ) / (fpBase : ℚ) := by
  have hbd : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hfp : (0 : ℚ) < (fpBase : ℚ) := Nat.cast_pos.mpr fpBase_pos
  rw [div_le_div_iff₀ hbd hfp]
  have hnat : a * fpBase ≤ b * natDivUp a b := nat_le_mul_div_ceil (a * fpBase) b hb
  exact nat_mul_le_rat (by linarith)

lemma natDivDn_le {a b : ℕ} (hb : 0 < b) :
    (natDivDn a b : ℚ) / (fpBase : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  have hbd : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hfp : (0 : ℚ) < (fpBase : ℚ) := Nat.cast_pos.mpr fpBase_pos
  rw [div_le_div_iff₀ hfp hbd]
  exact nat_mul_le_rat (Nat.div_mul_le_self (a * fpBase) b)

lemma powUp_nat_spec {a b : ℕ} (hb : 0 < b) (n : ℕ) :
    ((a : ℚ) / (b : ℚ)) ^ n ≤ (powUp (natDivUp a b) n : ℚ) / fpBase := by
  have h1 : (1 : ℚ) ≤ (fpBase : ℚ) / fpBase := by
    rw [div_self (Nat.cast_ne_zero.mpr fpBase_pos.ne')]
  have h := powUpAux_spec n fpBase (natDivUp a b) 1 ((a : ℚ) / b)
    zero_le_one (by positivity) h1 (le_natDivUp hb)
  simpa [powUp] using h

lemma powDn_nat_spec {a b : ℕ} (hb : 0 < b) (n : ℕ) :
    (powDn (natDivDn a b) n : ℚ) / fpBase ≤ ((a : ℚ) / (b : ℚ)) ^ n := by
  have h1 : (fpBase : ℚ) / fpBase ≤ 1 := by
    rw [div_self (Nat.cast_ne_zero.mpr fpBase_pos.ne')]
  have h := powDnAux_spec n fpBase (natDivDn a b) 1 ((a : ℚ) / b)
    zero_le_one (by positivity) h1 (natDivDn_le hb)
  simpa [powDn] using h

/-- Exact truncated polynomial arithmetic on `List ℕ` (`O(cap^2)` structural list recursion). -/
def polyAdd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyMulTrunc (cap : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: ps, q =>
    if cap = 0 then []
    else
      let headTerm := (q.take cap).map (a * ·)
      let tailTerm := 0 :: polyMulTrunc (cap - 1) ps q
      (polyAdd headTerm tailTerm).take cap

def polyPowTruncFuel (cap : ℕ) : ℕ → List ℕ → List ℕ → ℕ → List ℕ
  | 0, acc, _, _ => acc.take cap
  | fuel + 1, acc, p, n =>
    if n = 0 then acc.take cap
    else
      let acc' := if n % 2 = 1 then polyMulTrunc cap acc p else acc
      polyPowTruncFuel cap fuel acc' (polyMulTrunc cap p p) (n / 2)

def polyPowTruncAux (cap : ℕ) (acc p : List ℕ) (n : ℕ) : List ℕ :=
  polyPowTruncFuel cap (n + 1) acc p n

def polyPowTrunc (cap : ℕ) (p : List ℕ) (n : ℕ) : List ℕ :=
  polyPowTruncAux cap [1] p n

private lemma polyPowTruncFuel_congr (cap : ℕ) :
    ∀ (n f1 f2 : ℕ) (acc p : List ℕ), n < f1 → n < f2 →
      polyPowTruncFuel cap f1 acc p n = polyPowTruncFuel cap f2 acc p n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f1 f2 acc p h1 h2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        dsimp [polyPowTruncFuel]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          exact ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
            f1' f2' _ _ (by omega) (by omega)

private lemma polyPowTruncAux_unfold (cap : ℕ) (acc p : List ℕ) (n : ℕ) :
    polyPowTruncAux cap acc p n =
      if n = 0 then acc.take cap
      else polyPowTruncAux cap (if n % 2 = 1 then polyMulTrunc cap acc p else acc)
        (polyMulTrunc cap p p) (n / 2) := by
  dsimp [polyPowTruncAux]
  conv_lhs => unfold polyPowTruncFuel
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    exact polyPowTruncFuel_congr cap (n / 2) n (n / 2 + 1) _ _ (by omega) (by omega)

lemma coeff_getD_take (p : List ℕ) (cap d : ℕ) :
    (p.take cap).getD d 0 = if d < cap then p.getD d 0 else 0 := by
  induction p generalizing cap d with
  | nil => simp
  | cons a ps ih =>
    cases cap with
    | zero => simp
    | succ c =>
      cases d with
      | zero => simp
      | succ d' =>
        simpa [List.take_succ_cons, List.getD_cons_succ] using ih c d'

lemma coeff_polyAdd (p q : List ℕ) (d : ℕ) :
    (polyAdd p q).getD d 0 = p.getD d 0 + q.getD d 0 := by
  induction p generalizing q d with
  | nil => simp [polyAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b qs =>
      cases d with
      | zero => simp [polyAdd]
      | succ d' =>
        simpa [polyAdd, List.getD_cons_succ] using ih qs d'

lemma coeff_polyMulTrunc (cap : ℕ) (p q : List ℕ) (d : ℕ) :
    (polyMulTrunc cap p q).getD d 0 =
      if d < cap then ∑ i ∈ Finset.range (d + 1), p.getD i 0 * q.getD (d - i) 0 else 0 := by
  induction p generalizing cap d with
  | nil =>
    simp [polyMulTrunc]
  | cons a ps ih =>
    cases cap with
    | zero => simp [polyMulTrunc]
    | succ c =>
      dsimp [polyMulTrunc]
      rw [coeff_getD_take, coeff_polyAdd]
      cases d with
      | zero =>
        simp
        cases q <;> simp
      | succ d' =>
        have hhead : ((q.take (c + 1)).map (a * ·)).getD (d' + 1) 0 =
            a * (q.take (c + 1)).getD (d' + 1) 0 := by
          have hlen : ∀ (l : List ℕ) (k : ℕ), (l.map (a * ·)).getD k 0 = a * l.getD k 0 := by
            intro l k
            induction l generalizing k with
            | nil => simp
            | cons x xs ihl =>
              cases k with
              | zero => simp
              | succ k' => simpa using ihl k'
          exact hlen (q.take (c + 1)) (d' + 1)
        have hlt_iff : d' + 1 < c + 1 ↔ d' < c := Nat.succ_lt_succ_iff
        by_cases hlt : d' + 1 < c + 1
        · have hlt' : d' < c := hlt_iff.mp hlt
          simp only [hlt, ↓reduceIte]
          rw [hhead, coeff_getD_take]
          simp only [hlt, ↓reduceIte, List.getD_cons_succ]
          rw [ih c d']
          simp only [hlt', ↓reduceIte]
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, List.getD_cons_zero,
            List.getD_cons_succ]
          omega
        · simp only [hlt, ↓reduceIte]

lemma coeff_polyMulTrunc_assoc (cap : ℕ) (p q r : List ℕ) (d : ℕ) :
    (polyMulTrunc cap (polyMulTrunc cap p q) r).getD d 0 =
      (polyMulTrunc cap p (polyMulTrunc cap q r)).getD d 0 := by
  by_cases hd : d < cap
  · rw [coeff_polyMulTrunc, coeff_polyMulTrunc]
    simp only [hd, ↓reduceIte]
    have hL :
        ∑ i ∈ Finset.range (d + 1), (polyMulTrunc cap p q).getD i 0 * r.getD (d - i) 0 =
          ∑ i ∈ Finset.range (d + 1),
            (∑ j ∈ Finset.range (i + 1), p.getD j 0 * q.getD (i - j) 0) * r.getD (d - i) 0 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi_lt : i < cap := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hd
      rw [coeff_polyMulTrunc]
      simp only [hi_lt, ↓reduceIte]
    have hR :
        ∑ j ∈ Finset.range (d + 1), p.getD j 0 * (polyMulTrunc cap q r).getD (d - j) 0 =
          ∑ j ∈ Finset.range (d + 1),
            p.getD j 0 * ∑ k ∈ Finset.range (d - j + 1), q.getD k 0 * r.getD (d - j - k) 0 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj_lt : d - j < cap := lt_of_le_of_lt (Nat.sub_le d j) hd
      rw [coeff_polyMulTrunc]
      simp only [hj_lt, ↓reduceIte]
    rw [hL, hR]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨i, j⟩ _ => ⟨j, i - j⟩) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_sigma, Finset.mem_range] at hij ⊢
      omega
    · intro ⟨i1, j1⟩ hij1 ⟨i2, j2⟩ hij2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hij1 hij2
      have hj : j1 = j2 := congrArg Sigma.fst heq
      subst hj
      have hsnd : i1 - j1 = i2 - j1 := eq_of_heq (Sigma.ext_iff.mp heq).2
      have hi : i1 = i2 := by omega
      subst hi
      rfl
    · intro ⟨j, k⟩ hjk
      simp only [Finset.mem_sigma, Finset.mem_range] at hjk
      refine ⟨⟨j + k, j⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · dsimp
        rw [Nat.add_sub_cancel_left]
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_sigma, Finset.mem_range] at hij
      have hsub : d - j - (i - j) = d - i := by omega
      rw [hsub, mul_assoc]
  · rw [coeff_polyMulTrunc, coeff_polyMulTrunc]
    simp only [hd, ↓reduceIte]

/-- Exact combinatorial weight count on `(Fin n → Fin 3)` with digit sum `d`. -/
def ternaryWeightCount (n d : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 3 => ∑ i : Fin n, (w i).1 = d)).card

lemma ternaryWeightCount_zero (d : ℕ) :
    ternaryWeightCount 0 d = if d = 0 then 1 else 0 := by
  unfold ternaryWeightCount
  by_cases hd : d = 0
  · subst hd
    simp
  · have hemp : Finset.univ.filter (fun w : Fin 0 → Fin 3 => ∑ i : Fin 0, (w i).1 = d) = ∅ := by
      ext w
      simp [Ne.symm hd]
    rw [hemp]
    simp [hd]

lemma ternaryWeightCount_succ (n d : ℕ) :
    ternaryWeightCount (n + 1) d =
      ∑ j ∈ Finset.range 3, if j ≤ d then ternaryWeightCount n (d - j) else 0 := by
  unfold ternaryWeightCount
  let split : (Fin (n + 1) → Fin 3) ≃ Fin 3 × (Fin n → Fin 3) :=
    { toFun := fun w => (w (Fin.last n), fun i => w i.castSucc)
      invFun := fun p => Fin.snoc p.2 p.1
      left_inv := fun w => funext (fun i => Fin.lastCases (by simp) (fun _ => by simp) i)
      right_inv := fun p => by ext <;> simp }
  have hsum_split : ∀ w : Fin (n + 1) → Fin 3,
      ∑ i : Fin (n + 1), (w i).1 = (w (Fin.last n)).1 + ∑ i : Fin n, (w i.castSucc).1 := by
    intro w
    rw [Fin.sum_univ_castSucc]
    ac_rfl
  have hcard :
      (Finset.univ.filter (fun w : Fin (n + 1) → Fin 3 => ∑ i : Fin (n + 1), (w i).1 = d)).card =
        (Finset.univ.filter (fun p : Fin 3 × (Fin n → Fin 3) =>
          (p.1).1 + ∑ i : Fin n, (p.2 i).1 = d)).card := by
    rw [← Finset.card_map split.toEmbedding]
    congr 1
    ext p
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      change (w (Fin.last n)).1 + ∑ i : Fin n, (w i.castSucc).1 = d
      rw [← hsum_split w]
      exact hw
    · intro hp
      refine ⟨split.symm p, ?_, split.apply_symm_apply p⟩
      rw [hsum_split]
      dsimp [split]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hp
  rw [hcard]
  have hprod :
      Finset.univ.filter (fun p : Fin 3 × (Fin n → Fin 3) => (p.1).1 + ∑ i : Fin n, (p.2 i).1 = d) =
        Finset.biUnion (Finset.univ : Finset (Fin 3)) (fun j =>
          (Finset.univ.filter (fun w : Fin n → Fin 3 => j.1 + ∑ i : Fin n, (w i).1 = d)).map
            ⟨fun w => (j, w), fun _ _ h => (Prod.ext_iff.mp h).2⟩) := by
    ext ⟨j, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map]
    constructor
    · intro h
      refine ⟨j, w, h, ?_⟩
      rfl
    · rintro ⟨a, w', hw', hweq⟩
      change (a, w') = (j, w) at hweq
      rcases Prod.ext_iff.mp hweq with ⟨rfl, rfl⟩
      exact hw'
  rw [hprod, Finset.card_biUnion]
  · have hsum_fin3 :
        ∑ j : Fin 3, ((Finset.univ.filter (fun w : Fin n → Fin 3 =>
          j.1 + ∑ i : Fin n, (w i).1 = d)).map
          ⟨fun w => (j, w), fun _ _ h => (Prod.ext_iff.mp h).2⟩).card =
          ∑ j ∈ Finset.range 3, if j ≤ d then
            (Finset.univ.filter (fun w : Fin n → Fin 3 =>
              ∑ i : Fin n, (w i).1 = d - j)).card else 0 := by
      rw [Fin.sum_univ_three]
      simp only [Finset.card_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hc : ∀ (a : ℕ),
          (Finset.univ.filter (fun w : Fin n → Fin 3 => a + ∑ i : Fin n, (w i).1 = d)).card =
            if a ≤ d then
              (Finset.univ.filter (fun w : Fin n → Fin 3 => ∑ i : Fin n, (w i).1 = d - a)).card
            else 0 := by
        intro a
        by_cases ha : a ≤ d
        · simp only [ha, ↓reduceIte]
          congr 1
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · simp only [ha, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _
          omega
      simp [hc]
    exact hsum_fin3
  · intro j1 _ j2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨j, w⟩ h1 h2
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, _, h1eq⟩
    rcases h2 with ⟨_, _, h2eq⟩
    have := (Prod.ext_iff.mp (h1eq.trans h2eq.symm)).1
    exact hne this

lemma polyMulTrunc_ternary_step (cap n d : ℕ) (p : List ℕ)
    (hp : ∀ x < cap, p.getD x 0 = ternaryWeightCount n x) (hd : d < cap) :
    (polyMulTrunc cap p [1, 1, 1]).getD d 0 = ternaryWeightCount (n + 1) d := by
  rw [coeff_polyMulTrunc]
  simp only [hd, ↓reduceIte]
  rw [ternaryWeightCount_succ]
  have hswap :
      ∑ i ∈ Finset.range (d + 1), p.getD i 0 * ([1, 1, 1] : List ℕ).getD (d - i) 0 =
        ∑ j ∈ Finset.range (d + 1), ([1, 1, 1] : List ℕ).getD j 0 * p.getD (d - j) 0 := by
    refine Finset.sum_bij (fun i _ => d - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i1 hi1 i2 hi2 h
      simp only [Finset.mem_range] at hi1 hi2
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ hi), mul_comm]
  rw [hswap]
  have hcoeff3 : ∀ j : ℕ, ([1, 1, 1] : List ℕ).getD j 0 = if j < 3 then 1 else 0 := by
    intro j
    rcases j with _ | _ | _ | j <;> simp
  have hsum_eq :
      ∑ j ∈ Finset.range (d + 1), ([1, 1, 1] : List ℕ).getD j 0 * p.getD (d - j) 0 =
        ∑ j ∈ Finset.range 3, if j ≤ d then p.getD (d - j) 0 else 0 := by
    rcases lt_trichotomy d 2 with hd2 | hd2 | hd2
    · interval_cases d <;> simp [Finset.sum_range_succ]
    · subst hd2; simp [Finset.sum_range_succ]
    · have hsub : Finset.range 3 ⊆ Finset.range (d + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj3 : j < 3 := Finset.mem_range.mp hj
        have hjd : j ≤ d := by omega
        rw [hcoeff3 j]
        simp [hj3, hjd]
      · intro j hj hj3
        have hj_ge : ¬ j < 3 := fun h => hj3 (Finset.mem_range.mpr h)
        rw [hcoeff3 j]
        simp [hj_ge]
  rw [hsum_eq]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hjd : j ≤ d
  · simp only [hjd, ↓reduceIte]
    exact hp (d - j) (lt_of_le_of_lt (Nat.sub_le d j) hd)
  · simp [hjd]

/-- Clean `n`-fold linear truncated convolution matches `polyPowTrunc` for any base `b`. -/
def polyPowIter (cap : ℕ) (p : List ℕ) : ℕ → List ℕ
  | 0 => [1].take cap
  | n + 1 => polyMulTrunc cap (polyPowIter cap p n) p

lemma polyPowTruncAux_eq_polyPowIter (cap : ℕ) (base : List ℕ) :
    ∀ (n k m : ℕ) (acc p : List ℕ) (d : ℕ), d < cap →
      (∀ x < cap, acc.getD x 0 = (polyPowIter cap base k).getD x 0) →
      (∀ x < cap, p.getD x 0 = (polyPowIter cap base m).getD x 0) →
      (polyPowTruncAux cap acc p n).getD d 0 = (polyPowIter cap base (k + m * n)).getD d 0 := by
  have hmul_iter : ∀ (a b d : ℕ), d < cap →
      (polyMulTrunc cap (polyPowIter cap base a) (polyPowIter cap base b)).getD d 0 =
        (polyPowIter cap base (a + b)).getD d 0 := by
    intro a b
    induction b generalizing a with
    | zero =>
      intro d hd
      rw [Nat.add_zero, coeff_polyMulTrunc]
      simp only [hd, ↓reduceIte]
      have h0 : ∀ x, ([1].take cap).getD x 0 = if x = 0 ∧ x < cap then 1 else 0 := by
        intro x
        rw [coeff_getD_take]
        cases x with
        | zero => by_cases hc : 0 < cap <;> simp [hc]
        | succ x' => simp
      rw [polyPowIter, Finset.sum_eq_single d]
      · rw [h0]
        simp [Nat.zero_lt_of_lt hd]
      · intro i hi hne
        simp only [Finset.mem_range] at hi
        have hsub0 : d - i ≠ 0 := by omega
        rw [h0]
        simp [hsub0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self d)))
    | succ b ih =>
      intro d hd
      have hcongr_right : ∀ (L1 L2 R : List ℕ) (x : ℕ), x < cap →
          (∀ y < cap, L1.getD y 0 = L2.getD y 0) →
          (polyMulTrunc cap L1 R).getD x 0 = (polyMulTrunc cap L2 R).getD x 0 := by
        intro L1 L2 R x hx hL
        rw [coeff_polyMulTrunc, coeff_polyMulTrunc]
        simp only [hx, ↓reduceIte]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hL i (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hx)]
      rw [polyPowIter, ← coeff_polyMulTrunc_assoc, ← Nat.add_assoc]
      have hL : ∀ y < cap,
          (polyMulTrunc cap (polyPowIter cap base a) (polyPowIter cap base b)).getD y 0 =
            (polyPowIter cap base (a + b)).getD y 0 := fun y hy => ih a y hy
      rw [hcongr_right _ (polyPowIter cap base (a + b)) base d hd hL]
      rfl
  have hmul_congr : ∀ (L1 L2 R1 R2 : List ℕ) (x : ℕ), x < cap →
      (∀ y < cap, L1.getD y 0 = L2.getD y 0) →
      (∀ y < cap, R1.getD y 0 = R2.getD y 0) →
      (polyMulTrunc cap L1 R1).getD x 0 = (polyMulTrunc cap L2 R2).getD x 0 := by
    intro L1 L2 R1 R2 x hx hL hR
    rw [coeff_polyMulTrunc, coeff_polyMulTrunc]
    simp only [hx, ↓reduceIte]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_x : i < cap := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hx
    have hxi : x - i < cap := lt_of_le_of_lt (Nat.sub_le x i) hx
    rw [hL i hi_x, hR (x - i) hxi]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k m acc p d hd hacc hp
    by_cases hn : n = 0
    · subst hn
      rw [polyPowTruncAux_unfold]
      simp only [↓reduceIte, coeff_getD_take, hd]
      rw [hacc d hd, Nat.mul_zero, Nat.add_zero]
    · have hhalf_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rw [polyPowTruncAux_unfold]
      simp only [hn, ↓reduceIte]
      have hp2 : ∀ x < cap,
          (polyMulTrunc cap p p).getD x 0 = (polyPowIter cap base (m + m)).getD x 0 := by
        intro x hx
        rw [hmul_congr p (polyPowIter cap base m) p (polyPowIter cap base m) x hx hp hp]
        exact hmul_iter m m x hx
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have hmod_false : (n % 2 = 1) = False := by simp [hmod]
        simp only [hmod_false, ↓reduceIte]
        have hrec := ih (n / 2) hhalf_lt k (m + m) acc (polyMulTrunc cap p p) d hd hacc hp2
        have hn2 : 2 * (n / 2) = n := by omega
        have hidx : k + (m + m) * (n / 2) = k + m * n := by
          calc k + (m + m) * (n / 2) = k + m * (2 * (n / 2)) := by ring
            _ = k + m * n := by rw [hn2]
        rwa [hidx] at hrec
      · simp only [hmod, ↓reduceIte]
        have hacc' : ∀ x < cap,
            (polyMulTrunc cap acc p).getD x 0 = (polyPowIter cap base (k + m)).getD x 0 := by
          intro x hx
          rw [hmul_congr acc (polyPowIter cap base k) p (polyPowIter cap base m) x hx hacc hp]
          exact hmul_iter k m x hx
        have hrec := ih (n / 2) hhalf_lt (k + m) (m + m) (polyMulTrunc cap acc p)
          (polyMulTrunc cap p p) d hd hacc' hp2
        have hn2 : 2 * (n / 2) + 1 = n := by omega
        have hidx : (k + m) + (m + m) * (n / 2) = k + m * n := by
          calc (k + m) + (m + m) * (n / 2) = k + m * (2 * (n / 2) + 1) := by ring
            _ = k + m * n := by rw [hn2]
        rwa [hidx] at hrec

lemma polyPowTrunc_ternary_eq (n d : ℕ) (hd : d < 81) :
    (polyPowTrunc 81 [1, 1, 1] n).getD d 0 = ternaryWeightCount n d := by
  have h1 : ∀ x < 81, ([1, 1, 1] : List ℕ).getD x 0 = (polyPowIter 81 [1, 1, 1] 1).getD x 0 := by
    intro x hx
    rw [polyPowIter, polyPowIter, coeff_polyMulTrunc]
    simp only [hx, ↓reduceIte]
    have h0 : ∀ i, ([1].take 81).getD i 0 = if i = 0 then 1 else 0 := by
      intro i; cases i <;> simp [List.take]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [h0]
      simp [hi]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ x)))
  have h0 : ∀ x < 81, ([1] : List ℕ).getD x 0 = (polyPowIter 81 [1, 1, 1] 0).getD x 0 := by
    intro x hx
    rw [polyPowIter, coeff_getD_take]
    simp only [hx, ↓reduceIte]
  have heq := polyPowTruncAux_eq_polyPowIter 81 [1, 1, 1] n 0 1 [1] [1, 1, 1] d hd h0 h1
  simp only [zero_add, one_mul] at heq
  rw [polyPowTrunc, heq]
  clear heq h0 h1
  induction n generalizing d with
  | zero =>
    rw [polyPowIter, coeff_getD_take]
    simp only [hd, ↓reduceIte, ternaryWeightCount_zero]
    cases d <;> simp
  | succ n ih =>
    rw [polyPowIter]
    exact polyMulTrunc_ternary_step 81 n d (polyPowIter 81 [1, 1, 1] n) (fun x hx => ih x hx) hd

private lemma ternaryWeightCount_sum81_eq (n : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Fin 3 => ∑ i : Fin n, (w i).1 ≤ 80)).card =
      ∑ d ∈ Finset.range 81, ternaryWeightCount n d := by
  unfold ternaryWeightCount
  have hpart :
      Finset.univ.filter (fun w : Fin n → Fin 3 => ∑ i : Fin n, (w i).1 ≤ 80) =
        Finset.biUnion (Finset.range 81) (fun d =>
          Finset.univ.filter (fun w : Fin n → Fin 3 => ∑ i : Fin n, (w i).1 = d)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hle
      exact ⟨∑ i : Fin n, (w i).1, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨d, hd, hsum⟩
      omega
  rw [hpart, Finset.card_biUnion]
  intro d1 _ d2 _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro w h1 h2
  simp only [Finset.mem_filter] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

lemma polyPowTrunc_ternary_sum (n : ℕ) :
    (polyPowTrunc 81 [1, 1, 1] n).sum =
      (Finset.univ.filter (fun w : Fin n → Fin 3 => ∑ i : Fin n, (w i).1 ≤ 80)).card := by
  have hlen : (polyPowTrunc 81 [1, 1, 1] n).length ≤ 81 := by
    unfold polyPowTrunc
    have hlenAux : ∀ (m : ℕ) (acc p : List ℕ), (polyPowTruncAux 81 acc p m).length ≤ 81 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro acc p
        by_cases hm : m = 0
        · subst hm
          rw [polyPowTruncAux_unfold]
          simp only [↓reduceIte, List.length_take]
          exact Nat.min_le_left 81 acc.length
        · rw [polyPowTruncAux_unfold]
          simp only [hm, ↓reduceIte]
          exact ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)) _ _
    exact hlenAux n [1] [1, 1, 1]
  have hsum_list : ∀ (l : List ℕ), l.length ≤ 81 →
      l.sum = ∑ d ∈ Finset.range 81, l.getD d 0 := by
    intro l hl
    have h1 : l.sum = ∑ d ∈ Finset.range l.length, l.getD d 0 := by
      clear hl
      induction l with
      | nil => simp
      | cons a xs ih =>
        rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
        simp [add_comm]
    rw [h1, Finset.sum_subset (Finset.range_mono hl)]
    intro d hd hnot
    have hge : l.length ≤ d := by
      rw [Finset.mem_range] at hnot
      omega
    have hgetD_ge : ∀ (xs : List ℕ) (k : ℕ), xs.length ≤ k → xs.getD k 0 = 0 := by
      intro xs
      induction xs with
      | nil => intro k _; simp
      | cons a xs ihxs =>
        intro k hk
        cases k with
        | zero => simp at hk
        | succ k' => simpa using ihxs k' (by simp at hk; omega)
    exact hgetD_ge l _ hge
  rw [hsum_list _ hlen]
  have hsum_eq :
      ∑ d ∈ Finset.range 81, (polyPowTrunc 81 [1, 1, 1] n).getD d 0 =
        ∑ d ∈ Finset.range 81, ternaryWeightCount n d :=
    Finset.sum_congr rfl (fun d hd => polyPowTrunc_ternary_eq n d (Finset.mem_range.mp hd))
  rw [hsum_eq]
  exact (ternaryWeightCount_sum81_eq n).symm

private lemma ternaryWeightCount_le_pow (n d : ℕ) : ternaryWeightCount n d ≤ 3 ^ n := by
  unfold ternaryWeightCount
  exact le_trans (Finset.card_filter_le _ _) (by simp [Fintype.card_fin])

private lemma ternary_kron_sum_mod (n B : ℕ) :
    ∑ d ∈ Finset.range 81, ternaryWeightCount n d * B ^ d ≡
      (1 + B + B ^ 2) ^ n [MOD B ^ 81] := by
  induction n with
  | zero =>
    have h0 : ∑ d ∈ Finset.range 81, ternaryWeightCount 0 d * B ^ d = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [ternaryWeightCount_zero]
      · intro d _ hd
        rw [ternaryWeightCount_zero]
        simp [hd]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by decide)))
    rw [h0, pow_zero]
  | succ n ih =>
    let f := ternaryWeightCount n
    let S := ∑ d ∈ Finset.range 81, f d * B ^ d
    have hS_step :
        (∑ d ∈ Finset.range 81, ternaryWeightCount (n + 1) d * B ^ d) +
          (f 80 + f 79 + f 80 * B) * B ^ 81 = S * (1 + B + B ^ 2) := by
      have hsplit : ∑ d ∈ Finset.range 81, ternaryWeightCount (n + 1) d * B ^ d =
          S + (∑ d ∈ Finset.range 81, (if 1 ≤ d then f (d - 1) else 0) * B ^ d) +
            (∑ d ∈ Finset.range 81, (if 2 ≤ d then f (d - 2) else 0) * B ^ d) := by
        have hterm : ∀ d, ternaryWeightCount (n + 1) d * B ^ d =
            f d * B ^ d + (if 1 ≤ d then f (d - 1) else 0) * B ^ d +
              (if 2 ≤ d then f (d - 2) else 0) * B ^ d := by
          intro d
          rw [ternaryWeightCount_succ n d]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_zero, zero_add]
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
          change (f d + (if 1 ≤ d then f (d - 1) else 0) +
            (if 2 ≤ d then f (d - 2) else 0)) * B ^ d = _
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        rfl
      have hT1 : (∑ d ∈ Finset.range 81, (if 1 ≤ d then f (d - 1) else 0) * B ^ d) +
          f 80 * B ^ 81 = B * S := by
        rw [Finset.sum_range_succ']
        have h0_false : ¬ (1 ≤ (0 : ℕ)) := by decide
        have h1_true : ∀ d, 1 ≤ d + 1 := fun d => Nat.succ_le_succ (Nat.zero_le d)
        simp only [h0_false, ↓reduceIte, zero_mul, add_zero, h1_true, Nat.add_sub_cancel]
        have hcongr : (∑ d ∈ Finset.range 80, f d * B ^ (d + 1)) + f 80 * B ^ 81 =
            ∑ d ∈ Finset.range 81, f d * B ^ (d + 1) := by
          conv_rhs => rw [Finset.sum_range_succ]
        rw [hcongr]
        dsimp [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => by ring)
      have hT2 : (∑ d ∈ Finset.range 81, (if 2 ≤ d then f (d - 2) else 0) * B ^ d) +
          (f 79 + f 80 * B) * B ^ 81 = B ^ 2 * S := by
        rw [Finset.sum_range_succ']
        have h0_false : ¬ (2 ≤ (0 : ℕ)) := by decide
        simp only [h0_false, ↓reduceIte, zero_mul, add_zero]
        rw [Finset.sum_range_succ']
        have h1_false : ¬ (2 ≤ (1 : ℕ)) := by decide
        simp only [h1_false, ↓reduceIte, zero_mul, add_zero]
        have h2_true : ∀ x, 2 ≤ x + 1 + 1 := fun x => by omega
        have hsub2 : ∀ x, x + 1 + 1 - 2 = x := fun x => by omega
        simp only [h2_true, ↓reduceIte, hsub2]
        have hcongr : (∑ x ∈ Finset.range 79, f x * B ^ (x + 1 + 1)) +
            (f 79 + f 80 * B) * B ^ 81 = ∑ d ∈ Finset.range 81, f d * (B ^ 2 * B ^ d) := by
          have hs : ∑ x ∈ Finset.range 79, f x * B ^ (x + 1 + 1) =
              ∑ x ∈ Finset.range 79, f x * (B ^ 2 * B ^ x) :=
            Finset.sum_congr rfl (fun x _ => by ring)
          rw [hs]
          conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
          ring
        rw [hcongr]
        dsimp [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => by ring)
      rw [hsplit]
      linarith [hT1, hT2]
    have hmod1 : ∑ d ∈ Finset.range 81, ternaryWeightCount (n + 1) d * B ^ d ≡
        S * (1 + B + B ^ 2) [MOD B ^ 81] := by
      change _ % B ^ 81 = (S * (1 + B + B ^ 2)) % B ^ 81
      rw [← hS_step, Nat.add_mul_mod_self_right]
    exact hmod1.trans ((ih.mul_right (1 + B + B ^ 2)).trans (by rw [← pow_succ]))

private lemma sum_ternary_mod_pred (n B : ℕ) (hB : 1 ≤ B) :
    ∑ d ∈ Finset.range 81, ternaryWeightCount n d * B ^ d ≡
      ∑ d ∈ Finset.range 81, ternaryWeightCount n d [MOD (B - 1)] := by
  have hB1 : B ≡ 1 [MOD (B - 1)] := by
    change B % (B - 1) = 1 % (B - 1)
    have hsub : B = 1 + 1 * (B - 1) := by omega
    conv_lhs => arg 1; rw [hsub]
    rw [Nat.add_mul_mod_self_right]
  suffices hgen : ∀ k : ℕ,
      ∑ d ∈ Finset.range k, ternaryWeightCount n d * B ^ d ≡
        ∑ d ∈ Finset.range k, ternaryWeightCount n d [MOD (B - 1)] from hgen 81
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine ih.add ?_
    have hpow : B ^ k ≡ 1 [MOD (B - 1)] := by simpa using hB1.pow k
    simpa using (Nat.ModEq.refl (ternaryWeightCount n k)).mul hpow

private def kronB : ℕ := 16 ^ 98

private def kronM : ℕ := kronB ^ 81

private def kronPowMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % kronM
  | fuel + 1, acc, a, n =>
    if n = 0 then acc % kronM
    else kronPowMod fuel (if n % 2 = 1 then (acc * a) % kronM else acc % kronM)
      ((a * a) % kronM) (n / 2)

private lemma kronPowMod_spec : ∀ (fuel acc a n : ℕ), n < 2 ^ fuel →
    kronPowMod fuel acc a n = (acc * a ^ n) % kronM
  | 0, acc, a, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [kronPowMod]
  | fuel + 1, acc, a, n, hn => by
    by_cases hn0 : n = 0
    · subst hn0; simp [kronPowMod]
    · have hn_half : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have ih := kronPowMod_spec fuel
        (if n % 2 = 1 then (acc * a) % kronM else acc % kronM) ((a * a) % kronM) (n / 2)
        hn_half
      rw [kronPowMod]
      simp only [hn0, ↓reduceIte]
      rw [ih]
      have hsq : (a * a) % kronM ≡ a ^ 2 [MOD kronM] := by
        change ((a * a) % kronM) % kronM = a ^ 2 % kronM
        rw [Nat.mod_mod, sq]
      have hpow := hsq.pow (n / 2)
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · simp only [hm, zero_ne_one, ↓reduceIte]
        have hn_eq : n = 2 * (n / 2) := by omega
        have hacc : acc % kronM ≡ acc [MOD kronM] := Nat.mod_modEq acc kronM
        have hmul := hacc.mul hpow
        change (acc % kronM * ((a * a) % kronM) ^ (n / 2)) % kronM = (acc * a ^ n) % kronM
        conv_rhs => rw [hn_eq, pow_mul]
        exact hmul
      · simp only [hm, ↓reduceIte]
        have hn_eq : n = 1 + 2 * (n / 2) := by omega
        have hacc : (acc * a) % kronM ≡ acc * a [MOD kronM] := Nat.mod_modEq (acc * a) kronM
        have hmul := hacc.mul hpow
        change ((acc * a) % kronM * ((a * a) % kronM) ^ (n / 2)) % kronM =
          (acc * a ^ n) % kronM
        conv_rhs => rw [hn_eq, pow_add, pow_one, pow_mul, ← mul_assoc]
        exact hmul

private lemma h81_mul_3_240_lt_B : 81 * 3 ^ 240 < kronB := by
  unfold kronB; decide

private lemma h3_240_lt_B_sub_1 : 3 ^ 240 < kronB - 1 := by
  unfold kronB; decide

private lemma kron81_eq_sum_ternary_240 :
    (kronPowMod 9 1 (1 + kronB + kronB ^ 2) 240) % (kronB - 1) =
      (polyPowTrunc 81 [1, 1, 1] 240).sum := by
  have hpow_mod :
      kronPowMod 9 1 (1 + kronB + kronB ^ 2) 240 =
        (1 + kronB + kronB ^ 2) ^ 240 % kronM := by
    rw [kronPowMod_spec 9 1 (1 + kronB + kronB ^ 2) 240 (by decide), one_mul]
  rw [hpow_mod]
  change ((1 + kronB + kronB ^ 2) ^ 240 % kronB ^ 81) % (kronB - 1) = _
  have hB_ge1 : 1 ≤ kronB := by
    unfold kronB
    exact Nat.one_le_pow _ _ (by decide)
  have hsum_lt_pow :
      ∑ d ∈ Finset.range 81, ternaryWeightCount 240 d * kronB ^ d < kronB ^ 81 := by
    have hterm : ∀ d ∈ Finset.range 81,
        ternaryWeightCount 240 d * kronB ^ d ≤ 3 ^ 240 * kronB ^ 80 := fun d hd => by
      have hd80 : d ≤ 80 := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
      exact Nat.mul_le_mul (ternaryWeightCount_le_pow 240 d)
        (Nat.pow_le_pow_right hB_ge1 hd80)
    have hsum_le : ∑ d ∈ Finset.range 81, ternaryWeightCount 240 d * kronB ^ d ≤
        81 * (3 ^ 240 * kronB ^ 80) := by
      simpa [Finset.card_range, smul_eq_mul] using
        Finset.sum_le_card_nsmul (Finset.range 81) _ _ hterm
    have hlt : 81 * (3 ^ 240 * kronB ^ 80) < kronB ^ 81 := by
      calc 81 * (3 ^ 240 * kronB ^ 80) = (81 * 3 ^ 240) * kronB ^ 80 := by ring
        _ < kronB * kronB ^ 80 :=
            Nat.mul_lt_mul_of_pos_right h81_mul_3_240_lt_B (Nat.pow_pos hB_ge1)
        _ = kronB ^ 81 := by rw [← pow_succ']
    exact lt_of_le_of_lt hsum_le hlt
  have hmod81 :
      (1 + kronB + kronB ^ 2) ^ 240 % kronB ^ 81 =
        ∑ d ∈ Finset.range 81, ternaryWeightCount 240 d * kronB ^ d := by
    have hcong := (ternary_kron_sum_mod 240 kronB).symm
    change (1 + kronB + kronB ^ 2) ^ 240 % kronB ^ 81 = _ % kronB ^ 81 at hcong
    rwa [Nat.mod_eq_of_lt hsum_lt_pow] at hcong
  have hsum_lt_B1 : ∑ d ∈ Finset.range 81, ternaryWeightCount 240 d < kronB - 1 := by
    have hle : ∑ d ∈ Finset.range 81, ternaryWeightCount 240 d ≤ 3 ^ 240 := by
      rw [← ternaryWeightCount_sum81_eq 240]
      exact le_trans (Finset.card_filter_le _ _) (by simp [Fintype.card_fin])
    exact lt_of_le_of_lt hle h3_240_lt_B_sub_1
  have hmodB1 := sum_ternary_mod_pred 240 kronB hB_ge1
  change _ % (kronB - 1) = _ % (kronB - 1) at hmodB1
  rw [← hmod81, Nat.mod_eq_of_lt hsum_lt_B1] at hmodB1
  have hsum_poly : (polyPowTrunc 81 [1, 1, 1] 240).sum =
      ∑ d ∈ Finset.range 81, ternaryWeightCount 240 d :=
    (polyPowTrunc_ternary_sum 240).trans (ternaryWeightCount_sum81_eq 240)
  exact hmodB1.trans hsum_poly.symm

end Helpers

/-! ## Section 2: Hypergraph Fractional Cover Minimax Duality & Minimal Forbidden Sets (§8.1) -/

section HypergraphDuality

lemma probDistSet_isCompact {α : Type*} [Fintype α] :
    IsCompact { p : α → ℝ | IsProbDist p } := by
  have hsub : { p : α → ℝ | IsProbDist p } ⊆
      Set.Icc (fun _ : α => (0 : ℝ)) (fun _ : α => (1 : ℝ)) := by
    intro p hp
    exact ⟨hp.1, fun x => isProbDist_le_one hp x⟩
  have hclosed1 : IsClosed { p : α → ℝ | ∀ x : α, 0 ≤ p x } := by
    have : { p : α → ℝ | ∀ x : α, 0 ≤ p x } = ⋂ x : α, { p : α → ℝ | 0 ≤ p x } := by
      ext p; simp
    rw [this]
    exact isClosed_iInter (fun x => isClosed_le continuous_const (continuous_apply x))
  have hclosed2 : IsClosed { p : α → ℝ | ∑ x : α, p x = 1 } :=
    isClosed_eq (continuous_finsetSum Finset.univ (fun x _ => continuous_apply x)) continuous_const
  have hclosed : IsClosed { p : α → ℝ | IsProbDist p } := hclosed1.inter hclosed2
  exact IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub

lemma finset_sup'_continuous {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => s.sup' hs (fun b => f b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert b s hb ih =>
    by_cases hs' : s.Nonempty
    · have hfn : (fun a => (insert b s).sup' hs (fun b' => f b' a)) =
          (fun a => max (f b a) (s.sup' hs' (fun b' => f b' a))) := by
        funext a
        exact Finset.sup'_insert hs' _
      rw [hfn]
      exact (hf b (Finset.mem_insert_self b s)).max
        (ih hs' (fun b' hb' => hf b' (Finset.mem_insert_of_mem hb')))
    · have hs_emp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hs_emp
      simpa using hf b (Finset.mem_insert_self b ∅)

/-- Weak LP duality: any fractional cover and probability distribution satisfy
`1 ≤ (∑ z) * max_F w(F)`. -/
theorem fracCover_weak_duality {X : ℕ} (hX : 0 < X) (H : Hypergraph X)
    (w : Fin X → ℝ) (hw : IsProbDist w) :
    let hne : H.edges.Nonempty := by
      obtain ⟨F0, hF0, _⟩ := H.covers_all ⟨0, hX⟩
      exact ⟨F0, hF0⟩
    let maxW := H.edges.sup' hne (fun F => ∑ x ∈ F, w x)
    0 < maxW ∧ 1 ≤ fracCover H * maxW := by
  intro hne maxW
  have hmaxW_pos : 0 < maxW := by
    have hex : ∃ x : Fin X, 0 < w x := by
      by_contra h
      push Not at h
      have h0 : ∑ x : Fin X, w x ≤ 0 := Finset.sum_nonpos (fun x _ => h x)
      linarith [hw.2]
    obtain ⟨x, hx⟩ := hex
    obtain ⟨F, hF, hxF⟩ := H.covers_all x
    have hwx : w x ≤ ∑ y ∈ F, w y :=
      Finset.single_le_sum (fun y _ => hw.1 y) hxF
    have hle : ∑ y ∈ F, w y ≤ maxW :=
      Finset.le_sup' (fun F' => ∑ y ∈ F', w y) hF
    linarith
  refine ⟨hmaxW_pos, ?_⟩
  rw [← div_le_iff₀ hmaxW_pos]
  refine le_csInf (UMT2.fracCover_set_nonempty H) ?_
  rintro v ⟨z, hz, rfl⟩
  rw [div_le_iff₀ hmaxW_pos]
  calc
    (1 : ℝ) = ∑ x : Fin X, w x := hw.2.symm
    _ ≤ ∑ x : Fin X, w x * (∑ F ∈ H.edges, if x ∈ F then z F else 0) := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      have hx1 : 1 ≤ ∑ F ∈ H.edges, if x ∈ F then z F else 0 := hz.2.2 x
      calc
        w x = w x * 1 := (mul_one _).symm
        _ ≤ w x * (∑ F ∈ H.edges, if x ∈ F then z F else 0) :=
          mul_le_mul_of_nonneg_left hx1 (hw.1 x)
    _ = ∑ x : Fin X, ∑ F ∈ H.edges, (if x ∈ F then w x * z F else 0) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun F _ => by by_cases hxF : x ∈ F <;> simp [hxF])
    _ = ∑ F ∈ H.edges, ∑ x : Fin X, (if x ∈ F then w x * z F else 0) := Finset.sum_comm
    _ = ∑ F ∈ H.edges, z F * (∑ x ∈ F, w x) := by
      refine Finset.sum_congr rfl (fun F _ => ?_)
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun x : Fin X => x ∈ F) = F := by
        ext x; simp
      rw [hf]
      refine Finset.sum_congr rfl (fun x _ => mul_comm (w x) (z F))
    _ ≤ ∑ F ∈ H.edges, z F * maxW := by
      refine Finset.sum_le_sum (fun F hF => ?_)
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun F' => ∑ x ∈ F', w x) hF) (hz.1 F)
    _ = (∑ F ∈ H.edges, z F) * maxW := (Finset.sum_mul _ _ _).symm

/-- Strong LP minimax duality for finite hypergraph fractional cover (§8.1). -/
theorem fractional_cover_minimax_duality {X : ℕ} (hX : 0 < X) (H : Hypergraph X) :
    let hne : H.edges.Nonempty := by
      obtain ⟨F0, hF0, _⟩ := H.covers_all ⟨0, hX⟩
      exact ⟨F0, hF0⟩
    (∃ zStar : Finset (Fin X) → ℝ,
      IsFracCover H zStar ∧ ∑ F ∈ H.edges, zStar F = fracCover H) ∧
    (∃ wStar : Fin X → ℝ, IsProbDist wStar ∧
      (∀ F ∈ H.edges, ∑ x ∈ F, wStar x ≤ 1 / fracCover H) ∧
      H.edges.sup' hne (fun F => ∑ x ∈ F, wStar x) = 1 / fracCover H) := by
  intro hne
  have ht_ge1 : 1 ≤ fracCover H := fracCover_ge_one hX H
  have ht_pos : 0 < fracCover H := lt_of_lt_of_le zero_lt_one ht_ge1
  have hz_opt : ∃ zStar : Finset (Fin X) → ℝ,
      IsFracCover H zStar ∧ ∑ F ∈ H.edges, zStar F = fracCover H := by
    let B : ℝ := (H.edges.card : ℝ)
    let Zset : Set (Finset (Fin X) → ℝ) :=
      { z | IsFracCover H z ∧ ∀ F, z F ≤ B }
    have hZ_sub : Zset ⊆ Set.Icc (fun _ => 0) (fun _ => B) := fun z hz =>
      ⟨hz.1.1, hz.2⟩
    have hZ_closed : IsClosed Zset := by
      have hc1 : IsClosed { z : Finset (Fin X) → ℝ | ∀ F, 0 ≤ z F } := by
        rw [show { z : Finset (Fin X) → ℝ | ∀ F, 0 ≤ z F } = ⋂ F, { z | 0 ≤ z F } by ext; simp]
        exact isClosed_iInter (fun F => isClosed_le continuous_const (continuous_apply F))
      have hc2 : IsClosed { z : Finset (Fin X) → ℝ | ∀ F, F ∉ H.edges → z F = 0 } := by
        rw [show { z : Finset (Fin X) → ℝ | ∀ F, F ∉ H.edges → z F = 0 } =
            ⋂ F, ⋂ (_ : F ∉ H.edges), { z | z F = 0 } by ext; simp]
        exact isClosed_iInter (fun F => isClosed_iInter (fun _ =>
          isClosed_eq (continuous_apply F) continuous_const))
      have hc3 : IsClosed { z : Finset (Fin X) → ℝ |
          ∀ x : Fin X, 1 ≤ ∑ F ∈ H.edges, if x ∈ F then z F else 0 } := by
        rw [show { z : Finset (Fin X) → ℝ | ∀ x : Fin X, 1 ≤ ∑ F ∈ H.edges,
          if x ∈ F then z F else 0 } =
            ⋂ x : Fin X, { z | 1 ≤ ∑ F ∈ H.edges, if x ∈ F then z F else 0 } by ext; simp]
        refine isClosed_iInter (fun x => isClosed_le continuous_const ?_)
        exact continuous_finsetSum H.edges (fun F _ => by
          by_cases hx : x ∈ F
          · simp only [hx, ↓reduceIte]; exact continuous_apply F
          · simp only [hx, ↓reduceIte]; exact continuous_const)
      have hc4 : IsClosed { z : Finset (Fin X) → ℝ | ∀ F, z F ≤ B } := by
        rw [show { z : Finset (Fin X) → ℝ | ∀ F, z F ≤ B } = ⋂ F, { z | z F ≤ B } by ext; simp]
        exact isClosed_iInter (fun F => isClosed_le (continuous_apply F) continuous_const)
      have heq : Zset = ({ z | ∀ F, 0 ≤ z F } ∩ { z | ∀ F, F ∉ H.edges → z F = 0 } ∩
          { z | ∀ x : Fin X, 1 ≤ ∑ F ∈ H.edges, if x ∈ F then z F else 0 }) ∩
          { z | ∀ F, z F ≤ B } := by
        ext z; simp only [Zset, IsFracCover, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [heq]
      exact ((hc1.inter hc2).inter hc3).inter hc4
    have hZ_comp : IsCompact Zset := IsCompact.of_isClosed_subset isCompact_Icc hZ_closed hZ_sub
    have hZ_ne : Zset.Nonempty := by
      let z0 : Finset (Fin X) → ℝ := fun F => if F ∈ H.edges then 1 else 0
      refine ⟨z0, ⟨fun F => by by_cases hF : F ∈ H.edges <;> simp [z0, hF],
        fun F hF => by simp [z0, hF], fun x => ?_⟩, fun F => ?_⟩
      · obtain ⟨F0, hF0, hx0⟩ := H.covers_all x
        have h1 : (1 : ℝ) ≤ if x ∈ F0 then z0 F0 else 0 := by simp [z0, hF0, hx0]
        exact le_trans h1 (Finset.single_le_sum (f := fun F => if x ∈ F then z0 F else 0)
          (fun F hF => by by_cases hx : x ∈ F <;> simp [z0, hF, hx]) hF0)
      · have h1B : (1 : ℝ) ≤ B := by
          have : (1 : ℕ) ≤ H.edges.card := Finset.card_pos.mpr hne
          dsimp [B]
          exact_mod_cast this
        dsimp [z0]
        split_ifs with hF
        · exact h1B
        · positivity
    have hcont : Continuous (fun z : Finset (Fin X) → ℝ => ∑ F ∈ H.edges, z F) :=
      continuous_finsetSum H.edges (fun F _ => continuous_apply F)
    obtain ⟨zStar, hzStar_mem, hzStar_min⟩ := hZ_comp.exists_isMinOn hZ_ne hcont.continuousOn
    refine ⟨zStar, hzStar_mem.1, ?_⟩
    apply le_antisymm
    · refine le_csInf (UMT2.fracCover_set_nonempty H) ?_
      rintro v ⟨z, hz, rfl⟩
      by_cases hleB : ∀ F, z F ≤ B
      · exact hzStar_min ⟨hz, hleB⟩
      · push Not at hleB
        obtain ⟨F0, hF0⟩ := hleB
        have hsum_ge : B ≤ ∑ F ∈ H.edges, z F := by
          by_cases hF0E : F0 ∈ H.edges
          · exact le_trans hF0.le (Finset.single_le_sum (fun F _ => hz.1 F) hF0E)
          · have : z F0 = 0 := hz.2.1 F0 hF0E
            have hB_nn : 0 ≤ B := Nat.cast_nonneg _
            linarith
        have hstar_le : ∑ F ∈ H.edges, zStar F ≤ B := by
          let z1 : Finset (Fin X) → ℝ := fun F => if F ∈ H.edges then 1 else 0
          have hz1 : z1 ∈ Zset := by
            refine ⟨⟨fun F => by by_cases hF : F ∈ H.edges <;> simp [z1, hF],
              fun F hF => by simp [z1, hF], fun x => ?_⟩, fun F => ?_⟩
            · obtain ⟨F', hF', hx'⟩ := H.covers_all x
              exact le_trans (by simp [z1, hF', hx']) (Finset.single_le_sum
                (f := fun F => if x ∈ F then z1 F else 0)
                (fun F hF => by by_cases hx : x ∈ F <;> simp [z1, hF, hx]) hF')
            · have h1B : (1 : ℝ) ≤ B := by
                have : (1 : ℕ) ≤ H.edges.card := Finset.card_pos.mpr hne
                dsimp [B]
                exact_mod_cast this
              dsimp [z1]
              split_ifs with hF
              · exact h1B
              · positivity
          have hz1_sum : ∑ F ∈ H.edges, z1 F = B := by
            calc
              ∑ F ∈ H.edges, z1 F = ∑ _F ∈ H.edges, (1 : ℝ) :=
                Finset.sum_congr rfl (fun F hF => by simp [z1, hF])
              _ = B := by simp [B]
          have hmin : ∑ F ∈ H.edges, zStar F ≤ ∑ F ∈ H.edges, z1 F := hzStar_min hz1
          linarith
        linarith
    · exact csInf_le (UMT2.fracCover_set_bddBelow H) ⟨zStar, hzStar_mem.1, rfl⟩
  have hw_opt : ∃ wStar : Fin X → ℝ, IsProbDist wStar ∧
      (∀ F ∈ H.edges, ∑ x ∈ F, wStar x ≤ 1 / fracCover H) ∧
      H.edges.sup' hne (fun F => ∑ x ∈ F, wStar x) = 1 / fracCover H := by
    let Φ : (Fin X → ℝ) → ℝ := fun w => H.edges.sup' hne (fun F => ∑ x ∈ F, w x)
    have hΦ_cont : Continuous Φ := finset_sup'_continuous H.edges hne _ (fun F _ =>
      continuous_finsetSum F (fun x _ => continuous_apply x))
    have hΔ_ne : { w : Fin X → ℝ | IsProbDist w }.Nonempty :=
      ⟨fun x => if x = (⟨0, hX⟩ : Fin X) then 1 else 0, isProbDist_dirac (⟨0, hX⟩ : Fin X)⟩
    obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
      probDistSet_isCompact.exists_isMinOn hΔ_ne hΦ_cont.continuousOn
    have hweak := fracCover_weak_duality hX H wStar hwStar_mem
    have hge : 1 / fracCover H ≤ Φ wStar := (div_le_iff₀ ht_pos).mpr (by linarith [hweak.2])
    have hle : Φ wStar ≤ 1 / fracCover H := by
      by_contra hgt
      push Not at hgt
      let mStar : ℝ := Φ wStar
      have hmStar_pos : 0 < mStar := hweak.1
      let r : ℝ := 1 / mStar
      have hr_lt : r < fracCover H := by
        dsimp [r]
        rw [div_lt_iff₀ hmStar_pos]
        simpa [mStar, mul_comm] using (div_lt_iff₀ ht_pos).mp hgt
      let eVec : Finset (Fin X) → Fin X → ℝ := fun F x => if x ∈ F then 1 else 0
      let Lmap : (Finset (Fin X) → ℝ) → (Fin X → ℝ) := fun z x =>
        ∑ F ∈ H.edges, if x ∈ F then z F else 0
      let Z1 : Set (Finset (Fin X) → ℝ) :=
        { z | (∀ F, 0 ≤ z F) ∧ (∀ F, F ∉ H.edges → z F = 0) ∧ ∑ F ∈ H.edges, z F ≤ 1 }
      have hZ1_sub : Z1 ⊆ Set.Icc (fun _ => 0) (fun _ => 1) := by
        intro z hz
        refine ⟨hz.1, fun F => ?_⟩
        by_cases hF : F ∈ H.edges
        · exact le_trans (Finset.single_le_sum (fun F' _ => hz.1 F') hF) hz.2.2
        · rw [hz.2.1 F hF]; exact zero_le_one
      have hZ1_closed : IsClosed Z1 := by
        have hc1 : IsClosed { z : Finset (Fin X) → ℝ | ∀ F, 0 ≤ z F } := by
          rw [show { z : Finset (Fin X) → ℝ | ∀ F, 0 ≤ z F } = ⋂ F, { z | 0 ≤ z F } by ext; simp]
          exact isClosed_iInter (fun F => isClosed_le continuous_const (continuous_apply F))
        have hc2 : IsClosed { z : Finset (Fin X) → ℝ | ∀ F, F ∉ H.edges → z F = 0 } := by
          rw [show { z : Finset (Fin X) → ℝ | ∀ F, F ∉ H.edges → z F = 0 } =
              ⋂ F, ⋂ (_ : F ∉ H.edges), { z | z F = 0 } by ext; simp]
          exact isClosed_iInter (fun F => isClosed_iInter (fun _ =>
            isClosed_eq (continuous_apply F) continuous_const))
        have hc3 : IsClosed { z : Finset (Fin X) → ℝ | ∑ F ∈ H.edges, z F ≤ 1 } :=
          isClosed_le (continuous_finsetSum H.edges (fun F _ =>
            continuous_apply F)) continuous_const
        have heq : Z1 = { z | ∀ F, 0 ≤ z F } ∩ { z | ∀ F, F ∉ H.edges → z F = 0 } ∩
            { z | ∑ F ∈ H.edges, z F ≤ 1 } := by
          ext z; simp only [Z1, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
        rw [heq]
        exact (hc1.inter hc2).inter hc3
      have hZ1_comp : IsCompact Z1 := IsCompact.of_isClosed_subset isCompact_Icc hZ1_closed hZ1_sub
      have hZ1_conv : Convex ℝ Z1 := by
        intro z1 hz1 z2 hz2 a b ha hb hab
        refine ⟨fun F => add_nonneg (mul_nonneg ha (hz1.1 F)) (mul_nonneg hb (hz2.1 F)),
          fun F hF => by simp [hz1.2.1 F hF, hz2.2.1 F hF], ?_⟩
        calc
          ∑ F ∈ H.edges, (a * z1 F + b * z2 F)
              = a * ∑ F ∈ H.edges, z1 F + b * ∑ F ∈ H.edges, z2 F := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hz1.2.2 ha)
              (mul_le_mul_of_nonneg_left hz2.2.2 hb)
          _ = 1 := by linarith
      have hL_cont : Continuous Lmap := continuous_pi (fun x =>
        continuous_finsetSum H.edges (fun F _ => by
          by_cases hx : x ∈ F
          · simp only [hx, ↓reduceIte]; exact continuous_apply F
          · simp only [hx, ↓reduceIte]; exact continuous_const))
      let PH : Set (Fin X → ℝ) := Lmap '' Z1
      have hPH_comp : IsCompact PH := hZ1_comp.image hL_cont
      have hPH_conv : Convex ℝ PH := by
        have hL_lin : ∀ a b : ℝ, ∀ z1 z2, Lmap (a • z1 + b • z2) = a • Lmap z1 + b • Lmap z2 := by
          intro a b z1 z2
          ext x
          dsimp [Lmap]
          calc
            ∑ F ∈ H.edges, (if x ∈ F then a * z1 F + b * z2 F else 0)
                = ∑ F ∈ H.edges,
                  ((if x ∈ F then a * z1 F else 0) + (if x ∈ F then b * z2 F else 0)) := by
                  refine Finset.sum_congr rfl (fun F _ => by by_cases hx : x ∈ F <;> simp [hx])
            _ = a * (∑ F ∈ H.edges, if x ∈ F then z1 F else 0) +
                  b * (∑ F ∈ H.edges, if x ∈ F then z2 F else 0) := by
                rw [Finset.sum_add_distrib]
                congr 1 <;> [rw [Finset.mul_sum]; rw [Finset.mul_sum]] <;>
                  refine Finset.sum_congr rfl (fun F _ => by by_cases hx : x ∈ F <;> simp [hx])
        rintro _ ⟨z1, hz1, rfl⟩ _ ⟨z2, hz2, rfl⟩ a b ha hb hab
        exact ⟨a • z1 + b • z2, hZ1_conv hz1 hz2 ha hb hab, hL_lin a b z1 z2⟩
      let Ncone : Set (Fin X → ℝ) := { u : Fin X → ℝ | ∀ x, u x ≤ 0 }
      have hN_closed : IsClosed Ncone := by
        rw [show Ncone = ⋂ x : Fin X, { u : Fin X → ℝ | u x ≤ 0 } by ext; simp [Ncone]]
        exact isClosed_iInter (fun x => isClosed_le (continuous_apply x) continuous_const)
      have hN_conv : Convex ℝ Ncone := fun u1 hu1 u2 hu2 a b ha hb _ x =>
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hu1 x))
          (mul_nonpos_of_nonneg_of_nonpos hb (hu2 x))
      let K1 : Set (Fin X → ℝ) := PH + Ncone
      have hK1_closed : IsClosed K1 := hN_closed.add_left_of_isCompact hPH_comp
      have hK1_conv : Convex ℝ K1 := hPH_conv.add hN_conv
      let y0 : Fin X → ℝ := fun _ => mStar
      have hy0_notin : y0 ∉ K1 := by
        rintro ⟨p, ⟨z, hz, rfl⟩, u, hu, hpu⟩
        have hz_cov : IsFracCover H (fun F => r * z F) := by
          refine ⟨fun F => mul_nonneg (div_nonneg zero_le_one hmStar_pos.le) (hz.1 F),
            fun F hF => by dsimp; rw [hz.2.1 F hF, mul_zero], fun x => ?_⟩
          have hx_le : mStar ≤ ∑ F ∈ H.edges, if x ∈ F then z F else 0 := by
            have heq := congrFun hpu x
            have hux : u x ≤ 0 := hu x
            dsimp [Lmap, y0] at heq
            linarith
          calc
            1 = r * mStar := (one_div_mul_cancel hmStar_pos.ne').symm
            _ ≤ r * ∑ F ∈ H.edges, (if x ∈ F then z F else 0) :=
              mul_le_mul_of_nonneg_left hx_le (div_nonneg zero_le_one hmStar_pos.le)
            _ = ∑ F ∈ H.edges, if x ∈ F then r * z F else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun F _ => by by_cases hx : x ∈ F <;> simp [hx])
        have hsum_le : ∑ F ∈ H.edges, r * z F ≤ r := by
          rw [← Finset.mul_sum]
          calc
            r * ∑ F ∈ H.edges, z F ≤ r * 1 :=
              mul_le_mul_of_nonneg_left hz.2.2 (div_nonneg zero_le_one hmStar_pos.le)
            _ = r := mul_one r
        have hinf := csInf_le (UMT2.fracCover_set_bddBelow H) ⟨fun F => r * z F, hz_cov, rfl⟩
        have hfc : fracCover H ≤ ∑ F ∈ H.edges, r * z F := hinf
        linarith
      obtain ⟨f, sep, hfK1, hfy0⟩ :=
        geometric_hahn_banach_closed_point hK1_conv hK1_closed hy0_notin
      have h0_K1 : (0 : Fin X → ℝ) ∈ K1 := by
        refine ⟨0, ⟨0, ⟨fun _ => le_rfl, fun _ _ => rfl, by simp⟩, by ext; simp [Lmap]⟩,
          0, fun _ => le_rfl, by simp⟩
      have hsep_pos : 0 < sep := by simpa using hfK1 0 h0_K1
      let c : Fin X → ℝ := fun x => f (Pi.single x 1)
      have hc_nonneg : ∀ x : Fin X, 0 ≤ c x := by
        intro x
        by_contra hneg
        push Not at hneg
        let M : ℝ := (|sep| + 1) / (-c x)
        have hM_pos : 0 < M := div_pos (by positivity) (neg_pos.mpr hneg)
        have hu_K1 : (-M) • Pi.single x (1 : ℝ) ∈ K1 := by
          refine ⟨0, ⟨0, ⟨fun _ => le_rfl, fun _ _ => rfl, by simp⟩, by ext; simp [Lmap]⟩,
            (-M) • Pi.single x 1, fun y => ?_, by simp⟩
          by_cases hy : y = x
          · simp [hy, hM_pos.le]
          · simp [hy]
        have hf_lt := hfK1 _ hu_K1
        have hval : f ((-M) • Pi.single x (1 : ℝ)) = (-M) * c x := by
          rw [map_smul, smul_eq_mul]
        have hprod : (-M) * c x = |sep| + 1 := by
          dsimp [M]
          field_simp [hneg.ne]
        linarith [le_abs_self sep]
      have hc_sum_pos : 0 < ∑ x : Fin X, c x := by
        have hfy0_eq : f y0 = mStar * ∑ x : Fin X, c x := by
          rw [linear_functional_apply f y0]
          dsimp [y0, c]
          rw [← Finset.mul_sum]
        have : 0 < mStar * ∑ x : Fin X, c x := by linarith
        exact (pos_iff_pos_of_mul_pos this).mp hmStar_pos
      let wNew : Fin X → ℝ := fun x => c x / ∑ x' : Fin X, c x'
      have hwNew : IsProbDist wNew := by
        refine ⟨fun x => div_nonneg (hc_nonneg x) hc_sum_pos.le, ?_⟩
        dsimp [wNew]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, mul_inv_cancel₀ hc_sum_pos.ne']
      have hwNew_lt : Φ wNew < mStar := by
        obtain ⟨F, hF, hFmax⟩ := Finset.exists_mem_eq_sup' hne (fun F' => ∑ x ∈ F', wNew x)
        rw [show Φ wNew = ∑ x ∈ F, wNew x from by dsimp [Φ]; exact hFmax]
        let zF : Finset (Fin X) → ℝ := fun F' => if F' = F then 1 else 0
        have hzF : zF ∈ Z1 := ⟨fun F' => by by_cases h : F' = F <;> simp [zF, h],
          fun F' hF' => by
            have : F' ≠ F := fun heq => hF' (heq ▸ hF)
            simp [zF, this],
          by simp [zF, hF]⟩
        have heF_K1 : eVec F ∈ K1 := by
          have hLzF : Lmap zF = eVec F := by
            ext x
            dsimp [Lmap, eVec, zF]
            rw [Finset.sum_eq_single F]
            · by_cases hx : x ∈ F <;> simp [hx]
            · intro F' _ hF'; simp [hF']
            · intro hF'; exact absurd hF hF'
          refine ⟨Lmap zF, ⟨zF, hzF, rfl⟩, 0, fun _ => le_rfl, by simp [hLzF]⟩
        have hf_eF := hfK1 (eVec F) heF_K1
        have hfeF_eq : f (eVec F) = ∑ x ∈ F, c x := by
          rw [linear_functional_apply f (eVec F)]
          dsimp [eVec, c]
          have hf1 : Finset.univ.filter (fun x : Fin X => x ∈ F) = F := by ext x; simp
          calc
            ∑ x : Fin X, (if x ∈ F then (1 : ℝ) else 0) * c x
                = ∑ x : Fin X, (if x ∈ F then c x else 0) :=
                  Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ F <;> simp [hx])
            _ = ∑ x ∈ Finset.univ.filter (fun x : Fin X => x ∈ F), c x :=
              (Finset.sum_filter _ _).symm
            _ = ∑ x ∈ F, c x := by rw [hf1]
        have hfy0_eq : f y0 = mStar * ∑ x : Fin X, c x := by
          rw [linear_functional_apply f y0]
          dsimp [y0, c]
          rw [← Finset.mul_sum]
        have hlt_sum : ∑ x ∈ F, c x < mStar * ∑ x' : Fin X, c x' := by linarith
        calc
          ∑ x ∈ F, wNew x = (∑ x ∈ F, c x) / ∑ x' : Fin X, c x' := by
            dsimp [wNew]
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul, ← div_eq_mul_inv]
          _ < mStar := (div_lt_iff₀ hc_sum_pos).mpr hlt_sum
      have hmin_le : mStar ≤ Φ wNew := hwStar_min hwNew
      linarith
    have hΦ_eq : Φ wStar = 1 / fracCover H := le_antisymm hle hge
    exact ⟨wStar, hwStar_mem, fun F hF => hΦ_eq ▸ Finset.le_sup' (fun F' =>
      ∑ x ∈ F', wStar x) hF, hΦ_eq⟩
  exact ⟨hz_opt, hw_opt⟩

/-- Minimal forbidden one-letter set size bound `≤ T.A` via linear dependence
on the simplex (§8.1). -/
theorem minimal_forbidden_set_card_le (T : LossTable) (D : ℚ) (q : Fin T.Q)
    (F : Finset (Fin T.X))
    (h_infeas : ¬ ∃ a : Simplex T.A T.hA, ∀ x ∈ F, ∑ act : Fin T.A,
      a.probs act * (T.c x q act : ℝ) ≤ (D : ℝ))
    (h_minimal : ∀ x ∈ F, ∃ a : Simplex T.A T.hA,
      ∀ y ∈ F.erase x, ∑ act : Fin T.A, a.probs act * (T.c y q act : ℝ) ≤ (D : ℝ)) :
    F.card ≤ T.A := by
  by_contra hgt
  push Not at hgt
  let e : Fin F.card ≃ F := Fintype.equivFinOfCardEq (by simp) |>.symm
  choose a_of ha_of using h_minimal
  let v : Fin F.card → Fin T.A → ℝ := fun i act =>
    (a_of (e i).1 (e i).2).probs act
  obtain ⟨c, ⟨i0, hi0⟩, hc_eq⟩ := exists_nontrivial_linear_dep hgt v
  have hsum_c : ∑ i : Fin F.card, c i = 0 := by
    calc
      ∑ i : Fin F.card, c i = ∑ i : Fin F.card, c i * ∑ act : Fin T.A, v i act := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [(a_of (e i).1 (e i).2).sum_one, mul_one]
      _ = ∑ i : Fin F.card, ∑ act : Fin T.A, c i * v i act :=
        Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
      _ = ∑ act : Fin T.A, ∑ i : Fin F.card, c i * v i act := Finset.sum_comm
      _ = ∑ _act : Fin T.A, (0 : ℝ) := Finset.sum_congr rfl (fun act _ => hc_eq act)
      _ = 0 := by simp
  let cp : Fin F.card → ℝ := fun i => max (c i) 0
  let cm : Fin F.card → ℝ := fun i => max (-c i) 0
  have hcp_nn : ∀ i, 0 ≤ cp i := fun i => le_max_right _ _
  have hcm_nn : ∀ i, 0 ≤ cm i := fun i => le_max_right _ _
  have hdiff : ∀ i, c i = cp i - cm i := by
    intro i
    dsimp [cp, cm]
    rcases le_total 0 (c i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hsum_eq : ∑ i : Fin F.card, cp i = ∑ i : Fin F.card, cm i := by
    have hs : ∑ i : Fin F.card, (cp i - cm i) = 0 := by
      simpa [← hdiff] using hsum_c
    rw [Finset.sum_sub_distrib] at hs
    linarith
  have hS_pos : 0 < ∑ i : Fin F.card, cp i := by
    by_contra hle
    push Not at hle
    have h0 : ∑ i : Fin F.card, cp i = 0 :=
      le_antisymm hle (Finset.sum_nonneg (fun i _ => hcp_nn i))
    have h0m : ∑ i : Fin F.card, cm i = 0 := by linarith
    have hcp0 : cp i0 = 0 :=
      le_antisymm (le_trans (Finset.single_le_sum (fun i _ =>
        hcp_nn i) (Finset.mem_univ i0)) h0.le) (hcp_nn i0)
    have hcm0 : cm i0 = 0 :=
      le_antisymm (le_trans (Finset.single_le_sum (fun i _ =>
        hcm_nn i) (Finset.mem_univ i0)) h0m.le) (hcm_nn i0)
    have : c i0 = 0 := by linarith [hdiff i0]
    exact hi0 this
  let S : ℝ := ∑ i : Fin F.card, cp i
  let pStar : Fin T.A → ℝ := fun act => (∑ i : Fin F.card, cp i * v i act) / S
  have hpStar_m : ∀ act, pStar act = (∑ i : Fin F.card, cm i * v i act) / S := by
    intro act
    dsimp [pStar]
    congr 1
    have hsub : ∑ i : Fin F.card, cp i * v i act - ∑ i : Fin F.card, cm i * v i act = 0 := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ i : Fin F.card, (cp i * v i act - cm i * v i act)
            = ∑ i : Fin F.card, c i * v i act :=
              Finset.sum_congr rfl (fun i _ => by rw [hdiff i]; ring)
        _ = 0 := hc_eq act
    linarith
  let haStar : Simplex T.A T.hA :=
    { probs := pStar
      nonneg := fun act => div_nonneg
        (Finset.sum_nonneg (fun i _ => mul_nonneg (hcp_nn i) ((a_of (e i).1 (e i).2).nonneg act)))
        hS_pos.le
      sum_one := by
        dsimp [pStar]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_comm]
        have hsum_v : ∑ i : Fin F.card, ∑ act : Fin T.A, cp i * v i act = S := by
          calc
            ∑ i : Fin F.card, ∑ act : Fin T.A, cp i * v i act
                = ∑ i : Fin F.card, cp i * ∑ act : Fin T.A, v i act :=
                  Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
            _ = ∑ i : Fin F.card, cp i * 1 :=
                Finset.sum_congr rfl (fun i _ => by rw [(a_of (e i).1 (e i).2).sum_one])
            _ = S := by simp [S]
        rw [hsum_v, mul_inv_cancel₀ hS_pos.ne'] }
  apply h_infeas
  refine ⟨haStar, fun x hx => ?_⟩
  let ix : Fin F.card := e.symm ⟨x, hx⟩
  have hix_eq : (e ix).1 = x := by simp [ix]
  by_cases hcp_zero : cp ix = 0
  · calc
      ∑ act : Fin T.A, haStar.probs act * (T.c x q act : ℝ)
          = (∑ i : Fin F.card, cp i * ∑ act : Fin T.A, v i act * (T.c x q act : ℝ)) / S := by
            dsimp [haStar, pStar]
            have hsw :
                ∑ act : Fin T.A, (∑ i : Fin F.card, cp i * v i act) / S * (T.c x q act : ℝ) =
                  (∑ act : Fin T.A, ∑ i : Fin F.card, cp i * v i act * (T.c x q act : ℝ)) / S := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun act _ => ?_)
              simp_rw [div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i _ => by ring)
            rw [hsw, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun act _ => by ring)
      _ ≤ (∑ i : Fin F.card, cp i * (D : ℝ)) / S := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => ?_)) hS_pos.le
            by_cases hi : i = ix
            · subst hi; simp [hcp_zero]
            · have hne : (e i).1 ≠ x :=
                fun heq => hi (e.injective (Subtype.ext (heq.trans hix_eq.symm)))
              have hmem : x ∈ F.erase (e i).1 := Finset.mem_erase.mpr ⟨hne.symm, hx⟩
              exact mul_le_mul_of_nonneg_left (ha_of (e i).1 (e i).2 x hmem) (hcp_nn i)
      _ = (D : ℝ) := by
            rw [← Finset.sum_mul, mul_div_cancel_left₀ _ hS_pos.ne']
  · have hcm_zero : cm ix = 0 := by
      dsimp [cp, cm] at hcp_zero ⊢
      have hpos : 0 < c ix := by
        by_contra hle
        push Not at hle
        exact hcp_zero (max_eq_right hle)
      exact max_eq_right (neg_nonpos.mpr hpos.le)
    calc
      ∑ act : Fin T.A, haStar.probs act * (T.c x q act : ℝ)
          = (∑ i : Fin F.card, cm i * ∑ act : Fin T.A, v i act * (T.c x q act : ℝ)) / S := by
            dsimp [haStar]
            have hsw :
                ∑ act : Fin T.A, pStar act * (T.c x q act : ℝ) =
                  (∑ act : Fin T.A, ∑ i : Fin F.card, cm i * v i act * (T.c x q act : ℝ)) / S := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun act _ => ?_)
              simp_rw [hpStar_m act, div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun i _ => by ring)
            rw [hsw, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun act _ => by ring)
      _ ≤ (∑ i : Fin F.card, cm i * (D : ℝ)) / S := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => ?_)) hS_pos.le
            by_cases hi : i = ix
            · subst hi; simp [hcm_zero]
            · have hne : (e i).1 ≠ x :=
                fun heq => hi (e.injective (Subtype.ext (heq.trans hix_eq.symm)))
              have hmem : x ∈ F.erase (e i).1 := Finset.mem_erase.mpr ⟨hne.symm, hx⟩
              exact mul_le_mul_of_nonneg_left (ha_of (e i).1 (e i).2 x hmem) (hcm_nn i)
      _ = (D : ℝ) := by
            rw [← Finset.sum_mul, ← hsum_eq, mul_div_cancel_left₀ _ hS_pos.ne']

end HypergraphDuality

/-! ## Section 3: Hahn-Banach Decoder Realization, Causal Converse & Type-Covering Bridge -/

section OperationalBridges

lemma isCompact_sum_fin {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    {n : ℕ} (S : Fin n → Set E) (hS : ∀ i, IsCompact (S i)) :
    IsCompact { v : E | ∃ f : Fin n → E, (∀ i, f i ∈ S i) ∧ v = ∑ i : Fin n, f i } := by
  let F : (Fin n → E) → E := fun f => ∑ i : Fin n, f i
  have hF : Continuous F := continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)
  have hpi : IsCompact (Set.pi Set.univ S) := isCompact_univ_pi hS
  have himg : F '' Set.pi Set.univ S =
      { v : E | ∃ f : Fin n → E, (∀ i, f i ∈ S i) ∧ v = ∑ i : Fin n, f i } := by
    ext v
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, F]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, hveq⟩; exact ⟨f, hf, hveq.symm⟩
  rw [← himg]
  exact hpi.image hF

lemma convex_sum_fin {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {n : ℕ} (S : Fin n → Set E) (hS : ∀ i, Convex ℝ (S i)) :
    Convex ℝ { v : E | ∃ f : Fin n → E, (∀ i, f i ∈ S i) ∧ v = ∑ i : Fin n, f i } := by
  rintro _ ⟨f1, hf1, rfl⟩ _ ⟨f2, hf2, rfl⟩ a b ha hb hab
  refine ⟨fun i => a • f1 i + b • f2 i, fun i => hS i (hf1 i) (hf2 i) ha hb hab, ?_⟩
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum]

/-- Hahn-Banach realization of any upper vector `l ∈ L_b` by a concrete `JDecoder`. -/
theorem jdecoder_exists_of_upperVector (T : LossTable) (b : ℕ+) (l : Word T.X b.1 → ℝ)
    (hl : IsUpperVector T b l) :
    ∃ dec : JDecoder T b.1, ∀ u q,
      (∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ l u := by
  classical
  have hper_q : ∀ q : Fin b.1 → Fin T.Q, ∃ d : Fin b.1 → Simplex T.A T.hA,
      ∀ u : Word T.X b.1,
        (∑ i : Fin b.1, ∑ a : Fin T.A, (d i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ l u := by
    intro q
    let lossVec : Fin b.1 → (Fin T.A → ℝ) → (Word T.X b.1 → ℝ) := fun i p u =>
      ∑ a : Fin T.A, p a * (T.c (u i) (q i) a : ℝ)
    have hloss_cont : ∀ i : Fin b.1, Continuous (lossVec i) := fun i =>
      continuous_pi (fun u => continuous_finsetSum Finset.univ (fun a _ =>
        (continuous_apply a).mul continuous_const))
    have hloss_lin : ∀ (i : Fin b.1) (a b' : ℝ) (p1 p2 : Fin T.A → ℝ),
        lossVec i (a • p1 + b' • p2) = a • lossVec i p1 + b' • lossVec i p2 := by
      intro i a b' p1 p2
      ext u
      dsimp [lossVec]
      calc
        ∑ act : Fin T.A, (a * p1 act + b' * p2 act) * (T.c (u i) (q i) act : ℝ)
            = ∑ act : Fin T.A, (a * (p1 act * (T.c (u i) (q i) act : ℝ)) +
                b' * (p2 act * (T.c (u i) (q i) act : ℝ))) :=
              Finset.sum_congr rfl (fun _ _ => by ring)
        _ = a * (∑ act : Fin T.A, p1 act * (T.c (u i) (q i) act : ℝ)) +
              b' * (∑ act : Fin T.A, p2 act * (T.c (u i) (q i) act : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    let ΔA : Set (Fin T.A → ℝ) := { p | IsProbDist p }
    have hΔA_comp : IsCompact ΔA := probDistSet_isCompact
    have hΔA_conv : Convex ℝ ΔA := by
      intro p1 hp1 p2 hp2 a b' ha hb' hab'
      refine ⟨fun act => add_nonneg (mul_nonneg ha (hp1.1 act)) (mul_nonneg hb' (hp2.1 act)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1.2, hp2.2]
      linarith
    let Ki : Fin b.1 → Set (Word T.X b.1 → ℝ) := fun i => (lossVec i) '' ΔA
    have hKi_comp : ∀ i, IsCompact (Ki i) := fun i => hΔA_comp.image (hloss_cont i)
    have hKi_conv : ∀ i, Convex ℝ (Ki i) := by
      rintro i _ ⟨p1, hp1, rfl⟩ _ ⟨p2, hp2, rfl⟩ a b' ha hb' hab'
      exact ⟨a • p1 + b' • p2, hΔA_conv hp1 hp2 ha hb' hab', hloss_lin i a b' p1 p2⟩
    let Kq : Set (Word T.X b.1 → ℝ) :=
      { v | ∃ f : Fin b.1 → (Word T.X b.1 → ℝ), (∀ i, f i ∈ Ki i) ∧ v = ∑ i : Fin b.1, f i }
    have hKq_comp : IsCompact Kq := isCompact_sum_fin Ki hKi_comp
    have hKq_conv : Convex ℝ Kq := convex_sum_fin Ki hKi_conv
    let Pcone : Set (Word T.X b.1 → ℝ) := { z | ∀ u, 0 ≤ z u }
    have hP_closed : IsClosed Pcone := by
      rw [show Pcone = ⋂ u : Word T.X b.1, { z : Word T.X b.1 → ℝ | 0 ≤ z u } by ext; simp [Pcone]]
      exact isClosed_iInter (fun u => isClosed_le continuous_const (continuous_apply u))
    have hP_conv : Convex ℝ Pcone := fun z1 hz1 z2 hz2 a b' ha hb' _ u =>
      add_nonneg (mul_nonneg ha (hz1 u)) (mul_nonneg hb' (hz2 u))
    let Cq : Set (Word T.X b.1 → ℝ) := Kq + Pcone
    have hCq_closed : IsClosed Cq := hP_closed.add_left_of_isCompact hKq_comp
    have hCq_conv : Convex ℝ Cq := hKq_conv.add hP_conv
    by_cases hl_mem : l ∈ Cq
    · rcases hl_mem with ⟨v, ⟨f, hf, rfl⟩, z, hz, hvz⟩
      choose ps hps using hf
      let d : Fin b.1 → Simplex T.A T.hA := fun i =>
        { probs := ps i
          nonneg := (hps i).1.1
          sum_one := (hps i).1.2 }
      refine ⟨d, fun u => ?_⟩
      have heq_u : (∑ i : Fin b.1, ∑ a : Fin T.A, (d i).probs a * (T.c (u i) (q i) a : ℝ)) =
          (∑ i : Fin b.1, f i) u := by
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have := congrFun (hps i).2 u
        exact this
      have hzu : 0 ≤ z u := hz u
      have hlu : (∑ i : Fin b.1, f i) u + z u = l u := congrFun hvz u
      linarith
    · obtain ⟨sepFn, sep, hfl, hfCq⟩ :=
        geometric_hahn_banach_point_closed hCq_conv hCq_closed hl_mem
      let μ0 : Word T.X b.1 → ℝ := fun u => sepFn (Pi.single u 1)
      have hy0_Kq : ∃ y0 : Word T.X b.1 → ℝ, y0 ∈ Kq := by
        let p0 : Fin T.A → ℝ := (diracSimplex T.hA ⟨0, T.hA⟩).probs
        have hp0 : p0 ∈ ΔA := isProbDist_of_simplex _
        exact ⟨∑ i : Fin b.1, lossVec i p0, fun i => lossVec i p0, fun i => ⟨p0, hp0, rfl⟩, rfl⟩
      obtain ⟨y0, hy0_Kq⟩ := hy0_Kq
      have hμ0_nonneg : ∀ u : Word T.X b.1, 0 ≤ μ0 u := by
        intro u
        by_contra hneg
        push Not at hneg
        let M : ℝ := (|sep - sepFn y0| + 1) / (-μ0 u)
        have hM_pos : 0 < M := div_pos (by positivity) (neg_pos.mpr hneg)
        have hyM_Cq : y0 + M • Pi.single u (1 : ℝ) ∈ Cq := by
          refine ⟨y0, hy0_Kq, M • Pi.single u 1, fun u' => ?_, rfl⟩
          by_cases hu' : u' = u
          · simp [hu', hM_pos.le]
          · simp [hu']
        have hlt := hfCq _ hyM_Cq
        rw [map_add, map_smul, smul_eq_mul] at hlt
        have hprod : M * μ0 u = -(|sep - sepFn y0| + 1) := by
          dsimp [M]
          field_simp [hneg.ne]
        linarith [neg_abs_le (sep - sepFn y0)]
      have hS_pos : 0 < ∑ u : Word T.X b.1, μ0 u := by
        by_contra hle
        push Not at hle
        have h0 : ∑ u : Word T.X b.1, μ0 u = 0 :=
          le_antisymm hle (Finset.sum_nonneg (fun u _ => hμ0_nonneg u))
        have hμ_zero : ∀ u, μ0 u = 0 := fun u =>
          le_antisymm (le_trans (Finset.single_le_sum (fun u' _ =>
            hμ0_nonneg u') (Finset.mem_univ u)) h0.le)
            (hμ0_nonneg u)
        have hf0 : ∀ v : Word T.X b.1 → ℝ, sepFn v = 0 := fun v => by
          rw [linear_functional_apply sepFn v]
          exact Finset.sum_eq_zero (fun u _ => by simp [μ0, hμ_zero u])
        have hy0_Cq : y0 ∈ Cq := ⟨y0, hy0_Kq, 0, fun _ => le_rfl, by simp⟩
        have h1 : sepFn l < sep := hfl
        have h2 : sep < sepFn y0 := hfCq y0 hy0_Cq
        rw [hf0 l] at h1
        rw [hf0 y0] at h2
        linarith
      let S : ℝ := ∑ u : Word T.X b.1, μ0 u
      have hS_ne : S ≠ 0 := hS_pos.ne'
      let μ : Word T.X b.1 → ℝ := fun u => μ0 u / S
      have hμ : IsProbDist μ := by
        refine ⟨fun u => div_nonneg (hμ0_nonneg u) hS_pos.le, ?_⟩
        dsimp [μ]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, mul_inv_cancel₀ hS_ne]
      let marg : Fin b.1 → Fin T.X → ℝ := fun i x =>
        ∑ u : Word T.X b.1, if u i = x then μ u else 0
      have hmin_pick : ∀ i : Fin b.1, ∃ a_i : Fin T.A,
          (∑ x : Fin T.X, marg i x * (T.c x (q i) a_i : ℝ)) = h_q T (marg i) (q i) := by
        intro i
        obtain ⟨a_i, _, ha_i⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty T.hA)
          (fun a : Fin T.A => ∑ x : Fin T.X, marg i x * (T.c x (q i) a : ℝ))
        exact ⟨a_i, ha_i.symm⟩
      choose a_opt ha_opt using hmin_pick
      let yOpt : Word T.X b.1 → ℝ :=
        ∑ i : Fin b.1, lossVec i (diracSimplex T.hA (a_opt i)).probs
      have hyOpt_Cq : yOpt ∈ Cq := by
        refine ⟨yOpt, ⟨fun i => lossVec i (diracSimplex T.hA (a_opt i)).probs,
          fun i => ⟨_, isProbDist_of_simplex _, rfl⟩, rfl⟩, 0, fun _ => le_rfl, by simp⟩
      have hsep_lt := hfCq yOpt hyOpt_Cq
      have hl_dot : sepFn l = S * ∑ u : Word T.X b.1, μ u * l u := by
        rw [linear_functional_apply sepFn l, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        dsimp [μ, μ0]
        field_simp [hS_ne]
      have hy_dot : sepFn yOpt = S * ∑ i : Fin b.1, h_q T (marg i) (q i) := by
        rw [linear_functional_apply sepFn yOpt]
        have hsum_y : ∑ u : Word T.X b.1, yOpt u * μ0 u =
            S * ∑ i : Fin b.1, ∑ x : Fin T.X, marg i x * (T.c x (q i) (a_opt i) : ℝ) := by
          calc
            ∑ u : Word T.X b.1, yOpt u * μ0 u
                = S * ∑ u : Word T.X b.1, μ u * yOpt u := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun u _ => ?_)
                  dsimp [μ]
                  field_simp [hS_ne]
            _ = S * ∑ u : Word T.X b.1, μ u * ∑ i : Fin b.1, (T.c (u i) (q i) (a_opt i) : ℝ) := by
                congr 1
                refine Finset.sum_congr rfl (fun u _ => ?_)
                dsimp [yOpt, lossVec]
                rw [Finset.sum_apply]
                congr 1
                refine Finset.sum_congr rfl (fun i _ => ?_)
                simp [diracSimplex]
            _ = S * ∑ i : Fin b.1, ∑ u : Word T.X b.1, μ u * (T.c (u i) (q i) (a_opt i) : ℝ) := by
                congr 1
                simp_rw [Finset.mul_sum]
                exact Finset.sum_comm
            _ = S * ∑ i : Fin b.1, ∑ x : Fin T.X, marg i x * (T.c x (q i) (a_opt i) : ℝ) := by
                congr 1
                refine Finset.sum_congr rfl (fun i _ => ?_)
                dsimp [marg]
                calc
                  ∑ u : Word T.X b.1, μ u * (T.c (u i) (q i) (a_opt i) : ℝ)
                      = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                          if u i = x then μ u * (T.c x (q i) (a_opt i) : ℝ) else 0 := by
                        refine Finset.sum_congr rfl (fun u _ => by simp)
                  _ = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
                        if u i = x then μ u * (T.c x (q i) (a_opt i) : ℝ) else 0 := Finset.sum_comm
                  _ = ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                        (T.c x (q i) (a_opt i) : ℝ) := by
                      refine Finset.sum_congr rfl (fun x _ => ?_)
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl (fun u _ => by by_cases h : u i = x <;> simp [h])
        rw [hsum_y]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => ha_opt i)
      have hupper := hl.2.2 μ hμ
      have hle_g : ∑ i : Fin b.1, h_q T (marg i) (q i) ≤ ∑ i : Fin b.1, g T (marg i) :=
        Finset.sum_le_sum (fun i _ => Finset.le_sup' (fun q' : Fin T.Q =>
          h_q T (marg i) q') (Finset.mem_univ (q i)))
      have hlt_S : S * ∑ u : Word T.X b.1, μ u * l u < S * ∑ i : Fin b.1, h_q T (marg i) (q i) := by
        linarith
      have hlt' : ∑ u : Word T.X b.1, μ u * l u < ∑ i : Fin b.1, h_q T (marg i) (q i) :=
        lt_of_mul_lt_mul_left hlt_S hS_pos.le
      linarith
  choose dec hdec using hper_q
  exact ⟨dec, fun u q => hdec q u⟩

theorem ldecoder_exists_of_one_upperVector (T : LossTable) (l : Fin T.X → ℝ)
    (hl : IsUpperVector T 1 (fun u : Word T.X 1 => l (u 0))) :
    ∃ dec : Fin T.Q → Simplex T.A T.hA, ∀ x q,
      (∑ a : Fin T.A, (dec q).probs a * (T.c x q a : ℝ)) ≤ l x := by
  obtain ⟨decJ, hdecJ⟩ := jdecoder_exists_of_upperVector T 1 (fun u => l (u 0)) hl
  refine ⟨fun q => decJ (fun _ => q) ⟨0, PNat.pos 1⟩, fun x q => ?_⟩
  have h := hdecJ (fun _ => x) (fun _ => q)
  have h1 : (∑ i : Fin (1 : ℕ+).1, ∑ a : Fin T.A,
      (decJ (fun _ => q) i).probs a * (T.c x q a : ℝ)) =
      ∑ a : Fin T.A, (decJ (fun _ => q) ⟨0, PNat.pos 1⟩).probs a * (T.c x q a : ℝ) :=
    Finset.sum_eq_single ⟨0, PNat.pos 1⟩
      (fun i _ hi =>
        absurd (Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 pnat_one_val))) hi)
      (fun hm => absurd (Finset.mem_univ _) hm)
  linarith

lemma V_b_anti (T : LossTable) (b : ℕ+) {s1 s2 : ℝ} (hs1 : 0 ≤ s1) (hle : s1 ≤ s2) :
    V_b T b s2 ≤ V_b T b s1 := by
  have hbdd : BddBelow { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
      v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s2 * l u) } } :=
    ⟨0, by
      rintro v ⟨P, hP, rfl⟩
      exact le_trans (Finset.sum_nonneg (fun u _ =>
        mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)))
        (le_csSup (by
          refine ⟨1, ?_⟩
          rintro w ⟨l, hl, rfl⟩
          calc
            ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s2 * l u)
                ≤ ∑ u : Word T.X b.1, P u * 1 := Finset.sum_le_sum (fun u _ =>
                  mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_trans hs1 hle))
                      (hl.1 u))) (hP.1 u))
            _ = 1 := by simpa using hP.2) ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩)⟩
  refine le_csInf (by
    classical
    let u0 : Word T.X b.1 := (word_nonempty T b).some
    exact ⟨_, fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩) ?_
  rintro v1 ⟨P, hP, rfl⟩
  refine le_trans (csInf_le hbdd ⟨P, hP, rfl⟩) ?_
  refine csSup_le ⟨∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s2 * (b.1 : ℝ)), fun _ => (b.1 : ℝ),
    const_upperVector T b, rfl⟩ ?_
  rintro w ⟨l, hl, rfl⟩
  have h1 : ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s2 * l u) ≤
      ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s1 * l u) := by
    refine Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_ (hP.1 u))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_right (neg_le_neg hle) (hl.1 u))
  have hbdd1 : BddAbove { w : ℝ | ∃ l' : Word T.X b.1 → ℝ, IsUpperVector T b l' ∧
      w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s1 * l' u) } := by
    refine ⟨1, ?_⟩
    rintro w' ⟨l', hl', rfl⟩
    calc
      ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s1 * l' u)
          ≤ ∑ u : Word T.X b.1, P u * 1 := Finset.sum_le_sum (fun u _ =>
            mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs1) (hl'.1 u))) (hP.1 u))
      _ = 1 := by simpa using hP.2
  exact le_trans h1 (le_csSup hbdd1 ⟨l, hl, rfl⟩)

lemma V_b_scale_lower (T : LossTable) (b : ℕ+) {s1 s2 : ℝ} (hs1 : 0 ≤ s1) (hle : s1 ≤ s2) :
    (2 : ℝ) ^ (-(s2 - s1) * (b.1 : ℝ)) * V_b T b s1 ≤ V_b T b s2 := by
  have hs2 : 0 ≤ s2 := le_trans hs1 hle
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(s2 - s1) * (b.1 : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  refine le_csInf (by
    classical
    let u0 : Word T.X b.1 := (word_nonempty T b).some
    exact ⟨_, fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩) ?_
  rintro v2 ⟨P, hP, rfl⟩
  have hbdd1 : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s1 * l u) } := by
    refine ⟨1, ?_⟩
    rintro w ⟨l, hl, rfl⟩
    calc
      ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s1 * l u)
          ≤ ∑ u : Word T.X b.1, P u * 1 := Finset.sum_le_sum (fun u _ =>
            mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs1) (hl.1 u))) (hP.1 u))
      _ = 1 := by simpa using hP.2
  have hbdd2 : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s2 * l u) } := by
    refine ⟨1, ?_⟩
    rintro w ⟨l, hl, rfl⟩
    calc
      ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s2 * l u)
          ≤ ∑ u : Word T.X b.1, P u * 1 := Finset.sum_le_sum (fun u _ =>
            mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs2) (hl.1 u))) (hP.1 u))
      _ = 1 := by simpa using hP.2
  have hV1_le : V_b T b s1 ≤ sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s1 * l u) } := by
    refine csInf_le ⟨0, by
      rintro v ⟨P', hP', rfl⟩
      exact le_trans (Finset.sum_nonneg (fun u _ =>
        mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))
        (le_csSup (by
          refine ⟨1, ?_⟩
          rintro w' ⟨l', hl', rfl⟩
          calc
            ∑ u : Word T.X b.1, P' u * (2 : ℝ) ^ (-s1 * l' u)
                ≤ ∑ u : Word T.X b.1, P' u * 1 := Finset.sum_le_sum (fun u _ =>
                  mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs1) (hl'.1 u))) (hP'.1 u))
            _ = 1 := by
              simpa using hP'.2) ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩)⟩ ⟨P, hP, rfl⟩
  have hsup_le : (2 : ℝ) ^ (-(s2 - s1) * (b.1 : ℝ)) *
      sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s1 * l u) } ≤
      sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s2 * l u) } := by
    rw [← le_div_iff₀' hpow_pos]
    refine csSup_le ⟨∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s1 * (b.1 : ℝ)),
      fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩ ?_
    rintro w ⟨l, hl, rfl⟩
    rw [le_div_iff₀' hpow_pos]
    have hterm :
        (2 : ℝ) ^ (-(s2 - s1) * (b.1 : ℝ)) * ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s1 * l u) ≤
          ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s2 * l u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u _ => ?_)
      have hmul : (2 : ℝ) ^ (-(s2 - s1) * (b.1 : ℝ)) * (P u * (2 : ℝ) ^ (-s1 * l u)) =
          P u * ((2 : ℝ) ^ (-(s2 - s1) * (b.1 : ℝ)) * (2 : ℝ) ^ (-s1 * l u)) := by ring
      rw [hmul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ?_ (hP.1 u)
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      have hdiff : -(s2 - s1) ≤ 0 := neg_nonpos.mpr (sub_nonneg.mpr hle)
      have hlu : -(s2 - s1) * (b.1 : ℝ) ≤ -(s2 - s1) * l u :=
        mul_le_mul_of_nonpos_left (hl.2.1 u) hdiff
      linarith
    exact le_trans hterm (le_csSup hbdd2 ⟨l, hl, rfl⟩)
  exact le_trans (mul_le_mul_of_nonneg_left hV1_le hpow_pos.le) hsup_le

theorem C_b_mono_and_lipschitz (T : LossTable) (b : ℕ+) {s1 s2 : ℝ} (hs1 : 0 ≤ s1) (hle : s1 ≤ s2) :
    0 ≤ C_b T b s2 - C_b T b s1 ∧ C_b T b s2 - C_b T b s1 ≤ (b.1 : ℝ) * (s2 - s1) := by
  have hs2 : 0 ≤ s2 := le_trans hs1 hle
  have hpos1 : 0 < V_b T b s1 := V_b_pos T b hs1
  have hpos2 : 0 < V_b T b s2 := V_b_pos T b hs2
  have hanti : V_b T b s2 ≤ V_b T b s1 := V_b_anti T b hs1 hle
  have hscale : (2 : ℝ) ^ (-(s2 - s1) * (b.1 : ℝ)) * V_b T b s1 ≤ V_b T b s2 :=
    V_b_scale_lower T b hs1 hle
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  constructor
  · unfold C_b log2
    have hlog_le : Real.log (V_b T b s2) ≤ Real.log (V_b T b s1) := Real.log_le_log hpos2 hanti
    have hdiv_le : Real.log (V_b T b s2) / Real.log 2 ≤ Real.log (V_b T b s1) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_le hlog2_pos.le
    linarith
  · have hlog_scale :
        Real.log ((2 : ℝ) ^ (-(s2 - s1) * (b.1 : ℝ)) * V_b T b s1) ≤ Real.log (V_b T b s2) :=
      Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hpos1) hscale
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' hpos1.ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_scale
    unfold C_b log2
    have hdiv_scale :
        (-(s2 - s1) * (b.1 : ℝ) * Real.log 2 + Real.log (V_b T b s1)) / Real.log 2 ≤
          Real.log (V_b T b s2) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_scale hlog2_pos.le
    have heq : (-(s2 - s1) * (b.1 : ℝ) * Real.log 2 + Real.log (V_b T b s1)) / Real.log 2 =
        -(b.1 : ℝ) * (s2 - s1) + Real.log (V_b T b s1) / Real.log 2 := by
      field_simp [hlog2_pos.ne']
    rw [heq] at hdiv_scale
    linarith

lemma R_b_cutoff_le (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 < D) :
    R_b T b D = sSup { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ (b.1 : ℝ) * log2 (T.X : ℝ) / (D : ℝ) ∧
      v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) } := by
  let S_cut : ℝ := (b.1 : ℝ) * log2 (T.X : ℝ) / (D : ℝ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hX1 : (1 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast T.hX
  have hS_nn : 0 ≤ S_cut := div_nonneg (mul_nonneg hb_pos.le (log2_nonneg hX1)) hD_pos.le
  apply le_antisymm
  · refine csSup_le (R_b_set_nonempty T b D) ?_
    rintro v ⟨s, hs, rfl⟩
    by_cases hcut : s ≤ S_cut
    · refine le_csSup ?_ ⟨s, hs, hcut, rfl⟩
      refine ⟨(b.1 : ℝ) * log2 (T.X : ℝ), ?_⟩
      rintro w ⟨s', hs', _, rfl⟩
      have hC := C_b_le T b hs'
      have hsub : 0 ≤ s' * (b.1 : ℝ) * (D : ℝ) := by positivity
      linarith
    · push Not at hcut
      have hprod : (b.1 : ℝ) * log2 (T.X : ℝ) < s * (b.1 : ℝ) * (D : ℝ) := by
        have hs' : (b.1 : ℝ) * log2 (T.X : ℝ) / ((b.1 : ℝ) * (D : ℝ)) < s := by
          have hb1 : (1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast b.2
          have hlog_nn : 0 ≤ log2 (T.X : ℝ) := log2_nonneg hX1
          have hdiv1 : (b.1 : ℝ) * log2 (T.X : ℝ) / ((b.1 : ℝ) * (D : ℝ)) =
            log2 (T.X : ℝ) / (D : ℝ) := by
            field_simp [hb_pos.ne', hD_pos.ne']
          rw [hdiv1]
          have hle_S : log2 (T.X : ℝ) / (D : ℝ) ≤ S_cut := by
            dsimp [S_cut]
            refine div_le_div_of_nonneg_right ?_ hD_pos.le
            exact le_mul_of_one_le_left hlog_nn hb1
          exact lt_of_le_of_lt hle_S hcut
        rw [div_lt_iff₀ (mul_pos hb_pos hD_pos)] at hs'
        linarith
      have hC := C_b_le T b hs
      have hneg : C_b T b s - s * (b.1 : ℝ) * (D : ℝ) ≤ 0 := by linarith
      refine le_trans hneg (le_csSup ?_ ⟨0, le_rfl, hS_nn, by simp⟩)
      refine ⟨(b.1 : ℝ) * log2 (T.X : ℝ), ?_⟩
      rintro w ⟨s', hs', _, rfl⟩
      have hC' := C_b_le T b hs'
      have hsub : 0 ≤ s' * (b.1 : ℝ) * (D : ℝ) := by positivity
      linarith
  · refine csSup_le ⟨0, 0, le_rfl, hS_nn, by simp⟩ ?_
    rintro v ⟨s, hs, _, rfl⟩
    exact le_csSup (R_b_set_bddAbove T b hD.le) ⟨s, hs, rfl⟩

section CausalConverseAndGreedy

/-- Product probability distribution `P^{\otimes m}` on `Word X m`. -/
def prodProb {X : ℕ} (P : Fin X → ℝ) (m : ℕ) (w : Word X m) : ℝ :=
  ∏ i : Fin m, P (w i)

lemma prodProb_sum_one {X : ℕ} {P : Fin X → ℝ} (hP : IsProbDist P) (m : ℕ) :
    ∑ w : Word X m, prodProb P m w = 1 := by
  induction m with
  | zero =>
    have huniq : ∀ w : Word X 0, w = Fin.elim0 := fun w => by ext i; exact Fin.elim0 i
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [prodProb]
    · intro w _ hw; exact False.elim (hw (huniq w))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  | succ m ih =>
    let split : Word X (m + 1) ≃ Fin X × Word X m :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => funext (fun i => Fin.cases rfl (fun _ => rfl) i)
        right_inv := fun p => by ext <;> simp }
    rw [← Equiv.sum_comp split.symm]
    calc
      ∑ p : Fin X × Word X m, prodProb P (m + 1) (split.symm p)
          = ∑ p : Fin X × Word X m, P p.1 * prodProb P m p.2 := by
            refine Finset.sum_congr rfl (fun ⟨x0, rest⟩ _ => ?_)
            have hsymm : split.symm (x0, rest) = Fin.cons x0 rest := rfl
            dsimp [prodProb]
            rw [hsymm, Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
      _ = (∑ x0 : Fin X, P x0) * (∑ rest : Word X m, prodProb P m rest) := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = 1 := by rw [hP.2, ih, mul_one]

/-- Backward-induction causal exponential converse (no entropy chain rule required). -/
theorem causal_exponential_inductive (T : LossTable) (P : Fin T.X → ℝ) (hP : IsProbDist P)
    (s : ℝ) (_hs : 0 ≤ s) (M1 : ℝ) (hM1_nn : 0 ≤ M1)
    (hM1 : ∀ l : Fin T.X → ℝ, IsUpperVector T 1 (fun u : Word T.X 1 => l (u 0)) →
      ∑ x : Fin T.X, P x * (2 : ℝ) ^ (-s * l x) ≤ M1) :
    ∀ (m : ℕ) (dec : CDecoder T m) (R : Word T.X m → ℝ),
      (∀ w, 0 ≤ R w) →
      (∀ (w : Word T.X m) (q : Fin m → Fin T.Q),
        R w ≤ (2 : ℝ) ^ (-s * ∑ i : Fin m, ∑ a : Fin T.A,
          (dec i (fun j : Fin (i.1 + 1) => q ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
            (T.c (w i) (q i) a : ℝ))) →
      ∑ w : Word T.X m, prodProb P m w * R w ≤ M1 ^ m := by
  intro m
  induction m with
  | zero =>
    intro dec R _ hR_ub
    have huniq : ∀ w : Word T.X 0, w = Fin.elim0 := fun w => by ext i; exact Fin.elim0 i
    rw [Finset.sum_eq_single Fin.elim0]
    · have h0 := hR_ub Fin.elim0 Fin.elim0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.rpow_zero] at h0
      simp only [prodProb, Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_zero]
      exact h0
    · intro w _ hw; exact False.elim (hw (huniq w))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  | succ m ih =>
    intro dec R hR_nn hR_ub
    let split : Word T.X (m + 1) ≃ Fin T.X × Word T.X m :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => funext (fun i => Fin.cases rfl (fun _ => rfl) i)
        right_inv := fun p => by ext <;> simp }
    have hdec_step : ∀ (x0 : Fin T.X) (q0 : Fin T.Q),
        ∑ rest : Word T.X m, prodProb P m rest * R (Fin.cons x0 rest) ≤
          M1 ^ m * (2 : ℝ) ^ (-s * ∑ a : Fin T.A,
            (dec 0 (fun _ => q0)).probs a * (T.c x0 q0 a : ℝ)) := by
      intro x0 q0
      let loss0 : ℝ := ∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a * (T.c x0 q0 a : ℝ)
      let dec' : CDecoder T m := fun i hist =>
        dec i.succ (fun j => if hj : j.1 = 0 then q0 else hist ⟨j.1 - 1, by
          have hjs := j.2; have hsucc := Fin.val_succ i; omega⟩)
      let R' : Word T.X m → ℝ := fun rest => R (Fin.cons x0 rest) * (2 : ℝ) ^ (s * loss0)
      have hR'_nn : ∀ rest, 0 ≤ R' rest := fun rest =>
        mul_nonneg (hR_nn _) (Real.rpow_nonneg (by norm_num) _)
      have hR'_ub : ∀ (rest : Word T.X m) (q_rest : Fin m → Fin T.Q),
          R' rest ≤ (2 : ℝ) ^ (-s * ∑ i : Fin m, ∑ a : Fin T.A,
            (dec' i (fun j : Fin (i.1 + 1) =>
              q_rest ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
              (T.c (rest i) (q_rest i) a : ℝ)) := by
        intro rest q_rest
        let qFull : Fin (m + 1) → Fin T.Q := Fin.cons q0 q_rest
        have hub := hR_ub (Fin.cons (α := fun _ => Fin T.X) x0 rest) qFull
        have hhist0 :
            (fun j : Fin (0 + 1) =>
              qFull ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ (Nat.zero_le m))⟩) =
            (fun _ => q0) := by
          ext j
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
          subst hj0
          rfl
        have hsum_full :
            ∑ i : Fin (m + 1), ∑ a : Fin T.A,
              (dec i (fun j : Fin (i.1 + 1) => qFull ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
                (T.c (Fin.cons (α := fun _ => Fin T.X) x0 rest i) (qFull i) a : ℝ) =
              loss0 + ∑ i : Fin m, ∑ a : Fin T.A,
                (dec' i (fun j : Fin (i.1 + 1) =>
                  q_rest ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
                  (T.c (rest i) (q_rest i) a : ℝ) := by
          rw [Fin.sum_univ_succ]
          congr 1
          · simp only [Fin.cons_zero]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            refine congrArg (fun fn => (dec 0 fn).probs a * (T.c x0 q0 a : ℝ)) ?_
            ext j
            have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.2)
            subst hj0
            rfl
          · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => ?_))
            simp only [Fin.cons_succ]
            dsimp [dec']
            refine congrArg (fun fn => (dec i.succ fn).probs a *
              (T.c (rest i) (q_rest i) a : ℝ)) ?_
            ext j
            dsimp [qFull]
            split_ifs with hj0
            · have hjz : (⟨j.1, by have := j.2; have := i.2; omega⟩ : Fin (m + 1)) = 0 :=
                Fin.ext hj0
              rw [hjz, Fin.cons_zero]
            · have hjk : (⟨j.1, by have := j.2; have := i.2; omega⟩ : Fin (m + 1)) =
                  (⟨j.1 - 1, by have := j.2; have := i.2; omega⟩ : Fin m).succ :=
                Fin.ext (by simp; omega)
              rw [hjk, Fin.cons_succ]
        rw [hsum_full] at hub
        dsimp [R']
        have hpow_mul : (2 : ℝ) ^ (-s * (loss0 + ∑ i : Fin m, ∑ a : Fin T.A,
            (dec' i (fun j : Fin (i.1 + 1) => q_rest ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
              (T.c (rest i) (q_rest i) a : ℝ))) * (2 : ℝ) ^ (s * loss0) =
            (2 : ℝ) ^ (-s * ∑ i : Fin m, ∑ a : Fin T.A,
              (dec' i (fun j : Fin (i.1 + 1) => q_rest ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
                (T.c (rest i) (q_rest i) a : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
        calc
          R (Fin.cons x0 rest) * (2 : ℝ) ^ (s * loss0)
              ≤ (2 : ℝ) ^ (-s * (loss0 + ∑ i : Fin m, ∑ a : Fin T.A,
                  (dec' i (fun j : Fin (i.1 + 1) =>
                    q_rest ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
                    (T.c (rest i) (q_rest i) a : ℝ))) * (2 : ℝ) ^ (s * loss0) :=
                mul_le_mul_of_nonneg_right hub (Real.rpow_nonneg (by norm_num) _)
          _ = _ := hpow_mul
      have hih := ih dec' R' hR'_nn hR'_ub
      have hR_eq : ∀ rest, R (Fin.cons x0 rest) = R' rest * (2 : ℝ) ^ (-s * loss0) := by
        intro rest
        dsimp [R']
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        simp
      calc
        ∑ rest : Word T.X m, prodProb P m rest * R (Fin.cons x0 rest)
            = (∑ rest : Word T.X m, prodProb P m rest * R' rest) * (2 : ℝ) ^ (-s * loss0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun rest _ => ?_)
              rw [hR_eq rest]; ring
        _ ≤ M1 ^ m * (2 : ℝ) ^ (-s * loss0) :=
            mul_le_mul_of_nonneg_right hih (Real.rpow_nonneg (by norm_num) _)
    let l0 : Fin T.X → ℝ := fun x =>
      Finset.univ.sup' (fin_univ_nonempty T.hQ) (fun q0 : Fin T.Q =>
        ∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a * (T.c x q0 a : ℝ))
    have hl0_upper : IsUpperVector T 1 (fun u : Word T.X 1 => l0 (u 0)) := by
      rw [isUpperVector_one_iff]
      refine ⟨fun x => ⟨?_, ?_⟩, fun p hp => ?_⟩
      · let q0 : Fin T.Q := ⟨0, T.hQ⟩
        have hnn : 0 ≤ ∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a * (T.c x q0 a : ℝ) :=
          Finset.sum_nonneg (fun a _ => mul_nonneg ((dec 0 _).nonneg a)
            (Rat.cast_nonneg.mpr (T.h_bounds x q0 a).1))
        exact le_trans hnn (Finset.le_sup' (fun q0 =>
          ∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a * (T.c x q0 a : ℝ)) (Finset.mem_univ q0))
      · refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q0 _ => ?_)
        calc
          ∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a * (T.c x q0 a : ℝ)
              ≤ ∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a * 1 :=
                Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                  (by exact_mod_cast (T.h_bounds x q0 a).2) ((dec 0 _).nonneg a))
          _ = 1 := by simpa using (dec 0 _).sum_one
      · refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q0 _ => ?_)
        have hle_exp : h_q T p q0 ≤
            ∑ x : Fin T.X, p x * ∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a * (T.c x q0 a : ℝ) :=
              by
          calc
            h_q T p q0 = (∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a) * h_q T p q0 := by
                rw [(dec 0 _).sum_one, one_mul]
            _ = ∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a * h_q T p q0 := Finset.sum_mul _ _ _
            _ ≤ ∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a *
                  ∑ x : Fin T.X, p x * (T.c x q0 a : ℝ) :=
                Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                  (Finset.inf'_le _ (Finset.mem_univ a)) ((dec 0 _).nonneg a))
            _ = ∑ x : Fin T.X, p x * ∑ a : Fin T.A,
                  (dec 0 (fun _ => q0)).probs a * (T.c x q0 a : ℝ) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ => by ring))
        refine le_trans hle_exp (Finset.sum_le_sum (fun x _ =>
          mul_le_mul_of_nonneg_left ?_ (hp.1 x)))
        exact Finset.le_sup' (fun q0' =>
          ∑ a : Fin T.A, (dec 0 (fun _ => q0')).probs a * (T.c x q0' a : ℝ)) (Finset.mem_univ q0)
    have hx_bound : ∀ x0 : Fin T.X,
        ∑ rest : Word T.X m, prodProb P m rest * R (Fin.cons x0 rest) ≤
          M1 ^ m * (2 : ℝ) ^ (-s * l0 x0) := by
      intro x0
      obtain ⟨qStar, _, hqStar⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
        (fun q0 : Fin T.Q => ∑ a : Fin T.A, (dec 0 (fun _ => q0)).probs a * (T.c x0 q0 a : ℝ))
      have h := hdec_step x0 qStar
      rwa [← hqStar] at h
    rw [← Equiv.sum_comp split.symm]
    calc
      ∑ p : Fin T.X × Word T.X m, prodProb P (m + 1) (split.symm p) * R (split.symm p)
          = ∑ x0 : Fin T.X, P x0 * ∑ rest : Word T.X m, prodProb P m rest * R (Fin.cons x0 rest) :=
            by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun x0 _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun rest _ => ?_)
            dsimp [split, prodProb]
            rw [Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            ring
      _ ≤ ∑ x0 : Fin T.X, P x0 * (M1 ^ m * (2 : ℝ) ^ (-s * l0 x0)) :=
          Finset.sum_le_sum (fun x0 _ => mul_le_mul_of_nonneg_left (hx_bound x0) (hP.1 x0))
      _ = M1 ^ m * ∑ x0 : Fin T.X, P x0 * (2 : ℝ) ^ (-s * l0 x0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x0 _ => by ring)
      _ ≤ M1 ^ m * M1 := mul_le_mul_of_nonneg_left (hM1 l0 hl0_upper) (pow_nonneg hM1_nn m)
      _ = M1 ^ (m + 1) := by ring

/-- Direct finite causal cover lower bound `K_C(T, n, D) ≥ (2^{-sD} / M1)^n`. -/
theorem causal_cover_size_lower_of_exp (T : LossTable) (P : Fin T.X → ℝ) (hP : IsProbDist P)
    (s : ℝ) (hs : 0 ≤ s) (M1 : ℝ) (hM1_pos : 0 < M1)
    (hM1 : ∀ l : Fin T.X → ℝ, IsUpperVector T 1 (fun u : Word T.X 1 => l (u 0)) →
      ∑ x : Fin T.X, P x * (2 : ℝ) ^ (-s * l x) ≤ M1)
    (n : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) ≤ (K_C T n D hD : ℝ) * M1 ^ n.1 := by
  classical
  obtain ⟨hK_ge, cover, hcov, hfeas⟩ := (K_C_spec T n D hD).2
  have hbucket : ∀ k : Fin (K_C T n D hD),
      (∑ w ∈ cover k, prodProb P n.1 w) * (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) ≤ M1 ^ n.1 := by
    intro k
    obtain ⟨dec, hdec⟩ := hfeas k
    let R : Word T.X n.1 → ℝ :=
      fun w => if w ∈ cover k then (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) else 0
    have hR_nn : ∀ w, 0 ≤ R w := fun w => by
      by_cases hw : w ∈ cover k <;> simp [R, hw, Real.rpow_nonneg]
    have hR_ub : ∀ (w : Word T.X n.1) (q : Fin n.1 → Fin T.Q),
        R w ≤ (2 : ℝ) ^ (-s * ∑ i : Fin n.1, ∑ a : Fin T.A,
          (dec i (fun j : Fin (i.1 + 1) => q ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
            (T.c (w i) (q i) a : ℝ)) := by
      intro w q
      by_cases hw : w ∈ cover k
      · simp only [R, hw, ↓reduceIte]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        have hcost := hdec w hw q
        have hmul : -s * ((n.1 : ℝ) * (D : ℝ)) ≤
            -s * ∑ i : Fin n.1, ∑ a : Fin T.A,
              (dec i (fun j : Fin (i.1 + 1) => q ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
                (T.c (w i) (q i) a : ℝ) :=
          mul_le_mul_of_nonpos_left hcost (neg_nonpos.mpr hs)
        linarith
      · simp only [R, hw, ↓reduceIte]
        exact Real.rpow_nonneg (by norm_num) _
    have hind := causal_exponential_inductive T P hP s hs M1 hM1_pos.le hM1 n.1 dec R hR_nn hR_ub
    have hsum_eq : ∑ w : Word T.X n.1, prodProb P n.1 w * R w =
        (∑ w ∈ cover k, prodProb P n.1 w) * (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) := by
      rw [Finset.sum_mul]
      calc
        ∑ w : Word T.X n.1, prodProb P n.1 w * R w
            = ∑ w : Word T.X n.1,
                (if w ∈ cover k then prodProb P n.1 w *
                  (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) else 0) := by
              refine Finset.sum_congr rfl (fun w _ => ?_)
              by_cases hw : w ∈ cover k <;> simp [R, hw]
        _ = ∑ w ∈ Finset.univ.filter (fun w => w ∈ cover k),
              prodProb P n.1 w * (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) :=
            (Finset.sum_filter _ _).symm
        _ = ∑ w ∈ cover k, prodProb P n.1 w * (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) := by
            congr 1; ext w; simp
    linarith
  have hcov_sum : 1 ≤ ∑ k : Fin (K_C T n D hD), ∑ w ∈ cover k, prodProb P n.1 w := by
    calc
      (1 : ℝ) = ∑ w : Word T.X n.1, prodProb P n.1 w := (prodProb_sum_one hP n.1).symm
      _ ≤ ∑ w : Word T.X n.1, ∑ k : Fin (K_C T n D hD),
            if w ∈ cover k then prodProb P n.1 w else 0 := by
          refine Finset.sum_le_sum (fun w _ => ?_)
          obtain ⟨k0, hk0⟩ := hcov w
          have hnn : 0 ≤ prodProb P n.1 w := Finset.prod_nonneg (fun i _ => hP.1 (w i))
          exact le_trans (by simp [hk0]) (Finset.single_le_sum
            (fun k _ => by by_cases hk : w ∈ cover k <;> simp [hk, hnn]) (Finset.mem_univ k0))
      _ = ∑ k : Fin (K_C T n D hD), ∑ w : Word T.X n.1,
            if w ∈ cover k then prodProb P n.1 w else 0 := Finset.sum_comm
      _ = ∑ k : Fin (K_C T n D hD), ∑ w ∈ cover k, prodProb P n.1 w := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← Finset.sum_filter]
          congr 1; ext w; simp
  calc
    (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ))
        = 1 * (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) := (one_mul _).symm
    _ ≤ (∑ k : Fin (K_C T n D hD), ∑ w ∈ cover k, prodProb P n.1 w) *
          (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) :=
        mul_le_mul_of_nonneg_right hcov_sum (Real.rpow_nonneg (by norm_num) _)
    _ = ∑ k : Fin (K_C T n D hD),
          (∑ w ∈ cover k, prodProb P n.1 w) * (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) := by
        rw [Finset.sum_mul]
    _ ≤ ∑ _k : Fin (K_C T n D hD), M1 ^ n.1 := Finset.sum_le_sum (fun k _ => hbucket k)
    _ = (K_C T n D hD : ℝ) * M1 ^ n.1 := by simp

theorem causal_exponential_converse (T : LossTable) (D : ℚ) (hD : 0 ≤ D) :
    R_b T 1 D ≤ R_C T D hD := by
  refine csSup_le (R_b_set_nonempty T 1 D) ?_
  rintro v ⟨s, hs, rfl⟩
  refine le_ciInf (fun n => ?_)
  -- For any `P`, the supremum over `l ∈ L_1` bounds `M1`
  have h_for_P : ∀ P : Fin T.X → ℝ, IsProbDist P →
      let M1 := sSup { w : ℝ | ∃ l : Word T.X 1 → ℝ, IsUpperVector T 1 l ∧
        w = ∑ u : Word T.X 1, P (u 0) * (2 : ℝ) ^ (-s * l u) };
      -(log2 M1) - s * (D : ℝ) ≤ log2 (K_C T n D hD : ℝ) / (n.1 : ℝ) := by
    -- Wait, let's check the exact `sSup` in `V_b T 1 s`!
    intro P hP
    let e1 : Word T.X 1 ≃ Fin T.X :=
      { toFun := fun u => u 0
        invFun := fun x _ => x
        left_inv := fun u => by ext i; rw [Subsingleton.elim i 0]
        right_inv := fun _ => rfl }
    let P1 : Word T.X 1 → ℝ := fun u => P (u 0)
    have hP1 : IsProbDist P1 := by
      refine ⟨fun u => hP.1 (u 0), ?_⟩
      rw [← Equiv.sum_comp e1.symm]
      simpa [P1, e1] using hP.2
    let M1 : ℝ := sSup { w : ℝ | ∃ l : Word T.X 1 → ℝ, IsUpperVector T 1 l ∧
      w = ∑ u : Word T.X 1, P1 u * (2 : ℝ) ^ (-s * l u) }
    have hbdd_M1 : BddAbove { w : ℝ | ∃ l : Word T.X 1 → ℝ, IsUpperVector T 1 l ∧
        w = ∑ u : Word T.X 1, P1 u * (2 : ℝ) ^ (-s * l u) } := by
      refine ⟨1, ?_⟩
      rintro w ⟨l, hl, rfl⟩
      calc
        ∑ u : Word T.X 1, P1 u * (2 : ℝ) ^ (-s * l u)
            ≤ ∑ u : Word T.X 1, P1 u * 1 := Finset.sum_le_sum (fun u _ =>
              mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP1.1 u))
        _ = 1 := by simpa using hP1.2
    have hM1_pos : 0 < M1 := by
      have hconst : (2 : ℝ) ^ (-s * (1 : ℝ)) = ∑ u : Word T.X 1, P1 u * (2 : ℝ) ^ (-s * (1 : ℝ)) :=
        by
        rw [← Finset.sum_mul, hP1.2, one_mul]
      have hle : (2 : ℝ) ^ (-s * (1 : ℝ)) ≤ M1 := by
        rw [hconst]
        exact le_csSup hbdd_M1 ⟨fun _ => 1,
          by simpa only [pnat_one_val, Nat.cast_one] using const_upperVector T 1, rfl⟩
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hle
    have hM1_spec : ∀ l : Fin T.X → ℝ, IsUpperVector T 1 (fun u : Word T.X 1 => l (u 0)) →
        ∑ x : Fin T.X, P x * (2 : ℝ) ^ (-s * l x) ≤ M1 := by
      intro l hl
      have heq : ∑ x : Fin T.X, P x * (2 : ℝ) ^ (-s * l x) =
          ∑ u : Word T.X 1, P1 u * (2 : ℝ) ^ (-s * l (u 0)) := by
        rw [← Equiv.sum_comp e1.symm]
        refine Finset.sum_congr rfl (fun x _ => by simp [P1, e1])
      rw [heq]
      exact le_csSup hbdd_M1 ⟨fun u => l (u 0), hl, rfl⟩
    have hkc := causal_cover_size_lower_of_exp T P hP s hs M1 hM1_pos hM1_spec n D hD
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hkc
    have hk_pos : (0 : ℝ) < (K_C T n D hD : ℝ) := by exact_mod_cast K_C_ge_one T n D hD
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_mul hk_pos.ne' (pow_pos hM1_pos n.1).ne', Real.log_pow] at hlog
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.mpr n.2
    have hdiv : (-s * (n.1 : ℝ) * (D : ℝ) * Real.log 2) / Real.log 2 ≤
        (Real.log (K_C T n D hD : ℝ) + (n.1 : ℝ) * Real.log M1) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog log_two_pos.le
    have h_l : (-s * (n.1 : ℝ) * (D : ℝ) * Real.log 2) / Real.log 2 =
        -s * (n.1 : ℝ) * (D : ℝ) := by field_simp [log_two_pos.ne']
    have h_r : (Real.log (K_C T n D hD : ℝ) + (n.1 : ℝ) * Real.log M1) / Real.log 2 =
        log2 (K_C T n D hD : ℝ) + (n.1 : ℝ) * log2 M1 := by
      unfold log2; ring
    rw [h_l, h_r] at hdiv
    have hdiv_n : -s * (D : ℝ) - log2 M1 ≤ log2 (K_C T n D hD : ℝ) / (n.1 : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      linarith
    linarith
  -- Now take `csInf` over all `P1 : Word T.X 1 → ℝ` in `V_b T 1 s`
  have hV_le : ∀ ε : ℝ, 0 < ε → C_b T 1 s - s * ((1 : ℕ+) : ℕ) * (D : ℝ) ≤
      log2 (K_C T n D hD : ℝ) / (n.1 : ℝ) + ε := by
    intro ε hε
    have hVb_pos : 0 < V_b T 1 s := V_b_pos T 1 hs
    -- Exists P1 with M1 < V_b T 1 s * 2^ε
    let target : ℝ := V_b T 1 s * (2 : ℝ) ^ ε
    have hlt : V_b T 1 s < target := by
      have h1lt : (1 : ℝ) < (2 : ℝ) ^ ε :=
        Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε
      calc
        V_b T 1 s = V_b T 1 s * 1 := (mul_one _).symm
        _ < V_b T 1 s * (2 : ℝ) ^ ε := mul_lt_mul_of_pos_left h1lt hVb_pos
    have hex : ∃ P1 : Word T.X 1 → ℝ, IsProbDist P1 ∧
        sSup { w : ℝ | ∃ l : Word T.X 1 → ℝ, IsUpperVector T 1 l ∧
          w = ∑ u : Word T.X 1, P1 u * (2 : ℝ) ^ (-s * l u) } < target := by
      by_contra hnone
      push Not at hnone
      have hle : target ≤ V_b T 1 s := by
        refine le_csInf ?_ ?_
        · classical
          let u0 : Word T.X 1 := (word_nonempty T 1).some
          exact ⟨_, fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩
        · rintro v ⟨P1, hP1, rfl⟩
          exact hnone P1 hP1
      linarith
    obtain ⟨P1, hP1, hM1_lt⟩ := hex
    let P : Fin T.X → ℝ := fun x => P1 (fun _ => x)
    have hP : IsProbDist P := by
      let e1 : Word T.X 1 ≃ Fin T.X :=
        { toFun := fun u => u 0
          invFun := fun x _ => x
          left_inv := fun u => by ext i; rw [Subsingleton.elim i 0]
          right_inv := fun _ => rfl }
      refine ⟨fun x => hP1.1 _, ?_⟩
      calc ∑ x : Fin T.X, P x = ∑ u : Word T.X 1, P (u 0) := (Equiv.sum_comp e1 P).symm
        _ = ∑ u : Word T.X 1, P1 u := Finset.sum_congr rfl (fun u _ => by
          dsimp [P]; congr 1; ext i; rw [Subsingleton.elim i 0])
        _ = 1 := hP1.2
    have hP_eq : ∀ u : Word T.X 1, P (u 0) = P1 u := fun u => by
      dsimp [P]
      congr 1
      ext i
      rw [Subsingleton.elim i 0]
    have hbound := h_for_P P hP
    let M1 := sSup { w : ℝ | ∃ l : Word T.X 1 → ℝ, IsUpperVector T 1 l ∧
      w = ∑ u : Word T.X 1, P (u 0) * (2 : ℝ) ^ (-s * l u) }
    have hM1_eq : M1 = sSup { w : ℝ | ∃ l : Word T.X 1 → ℝ, IsUpperVector T 1 l ∧
        w = ∑ u : Word T.X 1, P1 u * (2 : ℝ) ^ (-s * l u) } := by
      refine congrArg sSup (Set.ext fun w => ?_)
      simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨l, hl, rfl⟩ <;> refine ⟨l, hl, Finset.sum_congr rfl (fun u _ => ?_)⟩
      · rw [hP_eq u]
      · rw [← hP_eq u]
    have hM1_pos : 0 < M1 := by
      have hconst : (2 : ℝ) ^ (-s * (1 : ℝ)) =
        ∑ u : Word T.X 1, P (u 0) * (2 : ℝ) ^ (-s * (1 : ℝ)) := by
        rw [← Finset.sum_mul]
        have hP1sum : ∑ u : Word T.X 1, P (u 0) = 1 := by
          calc
            ∑ u : Word T.X 1, P (u 0) = ∑ u : Word T.X 1, P1 u :=
              Finset.sum_congr rfl (fun u _ => hP_eq u)
            _ = 1 := hP1.2
        rw [hP1sum, one_mul]
      have hbdd : BddAbove { w : ℝ | ∃ l : Word T.X 1 → ℝ, IsUpperVector T 1 l ∧
          w = ∑ u : Word T.X 1, P (u 0) * (2 : ℝ) ^ (-s * l u) } := by
        refine ⟨1, ?_⟩
        rintro w ⟨l, hl, rfl⟩
        calc
          ∑ u : Word T.X 1, P (u 0) * (2 : ℝ) ^ (-s * l u)
              ≤ ∑ u : Word T.X 1, P (u 0) * 1 := Finset.sum_le_sum (fun u _ =>
                mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP.1 _))
          _ = ∑ u : Word T.X 1, P1 u := Finset.sum_congr rfl (fun u _ => by rw [mul_one, hP_eq u])
          _ = 1 := hP1.2
      dsimp [M1]
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-s * 1))
        (by
          rw [hconst]
          exact le_csSup hbdd ⟨fun _ => 1,
            by simpa only [pnat_one_val, Nat.cast_one] using const_upperVector T 1,
            rfl⟩)
    rw [← hM1_eq] at hM1_lt
    have hlog_M1 : log2 M1 ≤ log2 target := log2_le_log2 hM1_pos hM1_lt.le
    have hlog_t : log2 target = log2 (V_b T 1 s) + ε := by
      unfold target log2
      rw [Real.log_mul hVb_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      field_simp [log_two_pos.ne']
    unfold C_b
    simp only [PNat.one_coe, Nat.cast_one, mul_one]
    linarith [hbound, hlog_M1, hlog_t]
  by_contra hlt
  push Not at hlt
  simp only [pnat_one_val, Nat.cast_one, mul_one] at hlt
  simp only [PNat.one_coe, Nat.cast_one, mul_one] at hV_le
  have hε := hV_le ((C_b T 1 s - s * (D : ℝ) - log2 (K_C T n D hD : ℝ) / (n.1 : ℝ)) / 2)
    (by linarith)
  linarith

/-- Greedy covering lemma: if weighted sets `B : ι → Finset α` with `∑ π = 1` cover every
element of `U` with weight `≥ P > 0`, and `|U| * (1 - P)^K < 1`, then `K` sets suffice
to cover `U`. -/
theorem greedy_cover_of_weighted_sets {α ι : Type*} [Fintype ι] [DecidableEq α]
    (U : Finset α) (B : ι → Finset α) (π : ι → ℝ)
    (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i : ι, π i = 1)
    (P : ℝ) (_hP_pos : 0 < P) (hP_le : P ≤ 1)
    (hcov : ∀ u ∈ U, P ≤ ∑ i : ι, if u ∈ B i then π i else 0)
    (K : ℕ) (hK : (U.card : ℝ) * (1 - P) ^ K < 1) :
    ∃ f : Fin K → ι, ∀ u ∈ U, ∃ k : Fin K, u ∈ B (f k) := by
  have hstep : ∀ (R : Finset α), R ⊆ U → R.Nonempty →
      ∃ i : ι, ((R \ B i).card : ℝ) ≤ (1 - P) * (R.card : ℝ) := by
    intro R hRU hRne
    have havg : P * (R.card : ℝ) ≤ ∑ i : ι, π i * ((R ∩ B i).card : ℝ) := by
      calc
        P * (R.card : ℝ) = ∑ _u ∈ R, P := by simp [mul_comm]
        _ ≤ ∑ u ∈ R, ∑ i : ι, (if u ∈ B i then π i else 0) :=
          Finset.sum_le_sum (fun u hu => hcov u (hRU hu))
        _ = ∑ i : ι, ∑ u ∈ R, (if u ∈ B i then π i else 0) := Finset.sum_comm
        _ = ∑ i : ι, π i * ((R ∩ B i).card : ℝ) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_filter]
          have hf : R.filter (fun u => u ∈ B i) = R ∩ B i := by ext u; simp
          rw [hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hex : ∃ i : ι, P * (R.card : ℝ) ≤ ((R ∩ B i).card : ℝ) := by
      by_contra hnone
      push Not at hnone
      -- At least one `i0` has `π i0 > 0` since `∑ π = 1`, yielding a strict inequality.
      have hex_pos : ∃ i0 : ι, 0 < π i0 := by
        by_contra h0
        push Not at h0
        have : ∑ i : ι, π i ≤ 0 := Finset.sum_nonpos (fun i _ => h0 i)
        linarith
      obtain ⟨i0, hi0⟩ := hex_pos
      have hlt_strict : ∑ i : ι, π i * ((R ∩ B i).card : ℝ) < ∑ i : ι, π i * (P * (R.card : ℝ)) :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hnone i).le (hπ_nn i))
          ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hnone i0) hi0⟩
      rw [← Finset.sum_mul, hπ_sum, one_mul] at hlt_strict
      linarith
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hpart : (R \ B i).card + (R ∩ B i).card = R.card :=
      Finset.card_sdiff_add_card_inter R (B i)
    have hpartR : ((R \ B i).card : ℝ) + ((R ∩ B i).card : ℝ) = (R.card : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hbuild : ∀ (t : ℕ) (R : Finset α), R ⊆ U →
      ∃ g : Fin t → ι, ((R \ Finset.biUnion Finset.univ (fun k => B (g k))).card : ℝ) ≤
        (1 - P) ^ t * (R.card : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro R _
      refine ⟨Fin.elim0, ?_⟩
      simp
    | succ t ih =>
      intro R hRU
      by_cases hR : R.Nonempty
      · obtain ⟨i0, hi0⟩ := hstep R hRU hR
        let R' := R \ B i0
        have hR'U : R' ⊆ U := Finset.Subset.trans Finset.sdiff_subset hRU
        obtain ⟨g', hg'⟩ := ih R' hR'U
        let g : Fin (t + 1) → ι := Fin.cons i0 g'
        refine ⟨g, ?_⟩
        have hsdiff :
            R \ Finset.biUnion Finset.univ (fun k => B (g k)) =
              R' \ Finset.biUnion Finset.univ (fun k => B (g' k)) := by
          ext u
          simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, R']
          constructor
          · rintro ⟨huR, hnot⟩
            refine ⟨⟨huR, fun h0 => hnot ⟨0, by simpa [g] using h0⟩⟩, fun ⟨k, hk⟩ =>
              hnot ⟨k.succ, by simpa [g] using hk⟩⟩
          · rintro ⟨⟨huR, hnot0⟩, hnot⟩
            refine ⟨huR, fun ⟨k, hk⟩ => ?_⟩
            cases k using Fin.cases with
            | zero => exact hnot0 (by simpa [g] using hk)
            | succ k' => exact hnot ⟨k', by simpa [g] using hk⟩
        rw [hsdiff]
        have h1P : 0 ≤ 1 - P := sub_nonneg.mpr hP_le
        calc
          ((R' \ Finset.biUnion Finset.univ (fun k => B (g' k))).card : ℝ)
              ≤ (1 - P) ^ t * (R'.card : ℝ) := hg'
          _ ≤ (1 - P) ^ t * ((1 - P) * (R.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hi0 (pow_nonneg h1P t)
          _ = (1 - P) ^ (t + 1) * (R.card : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hR]
        by_cases hι : Nonempty ι
        · obtain ⟨i0⟩ := hι
          refine ⟨fun _ => i0, ?_⟩
          simp
        · exfalso
          have hemp : ∑ i : ι, π i = 0 := Finset.sum_eq_zero (fun i _ => False.elim (hι ⟨i⟩))
          linarith
  obtain ⟨f, hf⟩ := hbuild K U (Finset.Subset.rfl)
  refine ⟨f, fun u hu => ?_⟩
  by_contra hnot
  have hmem : u ∈ U \ Finset.biUnion Finset.univ (fun k => B (f k)) :=
    Finset.mem_sdiff.mpr ⟨hu, fun h => hnot (by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h
      exact h)⟩
  have hcard1 : (1 : ℝ) ≤ ((U \ Finset.biUnion Finset.univ (fun k => B (f k))).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨u, hmem⟩
  linarith

lemma log2_mul_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx.ne' hy.ne']
  ring

lemma log2_div_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div hx.ne' hy.ne']
  ring

lemma log2_pow_eq {x : ℝ} (_hx : 0 < x) (n : ℕ) :
    log2 (x ^ n) = (n : ℝ) * log2 x := by
  unfold log2
  rw [Real.log_pow]
  ring

lemma log2_rpow_eq {x : ℝ} (hx : 0 < x) (y : ℝ) :
    log2 (x ^ y) = y * log2 x := by
  unfold log2
  rw [Real.log_rpow hx]
  ring

lemma log2_two_rpow (y : ℝ) : log2 ((2 : ℝ) ^ y) = y := by
  rw [log2_rpow_eq (by norm_num), log2_two, mul_one]

/-- Type class cardinality `#{w : Fin n → α | count w = c}` and its Shannon-entropy bounds. -/
noncomputable def typeCount {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (c : α → ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → α => ∀ a, (Finset.univ.filter (fun i =>
    w i = a)).card = c a)).card

lemma typeCount_sum_eq {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (c : α → ℕ)
    (hne : 0 < typeCount n c) : ∑ a : α, c a = n := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  calc
    ∑ a : α, c a = ∑ a : α, (Finset.univ.filter (fun i : Fin n => w i = a)).card :=
        Finset.sum_congr rfl (fun a _ => (hw a).symm)
    _ = (Finset.biUnion Finset.univ (fun a : α => Finset.univ.filter (fun i : Fin n =>
        w i = a))).card := by
        rw [Finset.card_biUnion]
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro i ha hb
        simp only [Finset.mem_filter] at ha hb
        exact hab (ha.2.symm.trans hb.2)
    _ = (Finset.univ : Finset (Fin n)).card := by
        congr 1; ext i; simp
    _ = n := Finset.card_fin n

lemma sum_typeCount_mul_pow {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (q : α → ℝ) :
    (∑ c : α → Fin (n + 1),
      (typeCount n (fun a => (c a).1) : ℝ) * ∏ a : α, q a ^ (c a).1) = (∑ a : α, q a) ^ n := by
  have hpow : (∑ a : α, q a) ^ n = ∑ w : Fin n → α, ∏ i : Fin n, q (w i) :=
    Fintype.sum_pow q n
  rw [hpow]
  let cnt : (Fin n → α) → (α → Fin (n + 1)) := fun w a =>
    ⟨(Finset.univ.filter (fun i : Fin n => w i = a)).card,
      Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
  have hfiber := Finset.sum_fiberwise (Finset.univ : Finset (Fin n → α)) cnt (fun w =>
    ∏ i : Fin n, q (w i))
  rw [← hfiber]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hcard_eq : (Finset.univ.filter (fun w : Fin n → α => cnt w = c)).card =
      typeCount n (fun a => (c a).1) := by
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.ext_iff, cnt]
  have hprod_eq : ∀ w ∈ Finset.univ.filter (fun w : Fin n → α => cnt w = c),
      ∏ i : Fin n, q (w i) = ∏ a : α, q a ^ (c a).1 := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.ext_iff, cnt] at hw
    have hpart : (Finset.univ : Finset (Fin n)) =
        Finset.biUnion Finset.univ (fun a : α => Finset.univ.filter (fun i : Fin n => w i = a)) :=
          by
      ext i; simp
    conv_lhs => rw [hpart]
    rw [Finset.prod_biUnion]
    · refine Finset.prod_congr rfl (fun a _ => ?_)
      have hterm : ∏ i ∈ Finset.univ.filter (fun i : Fin n => w i = a), q (w i) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin n => w i = a), q a :=
        Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
      rw [hterm, Finset.prod_const, hw a]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro i ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul, hcard_eq]

lemma typeCount_swap_identity {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (c : α → ℕ) (a b : α) (hab : a ≠ b) :
    let c' : α → ℕ := fun x => if x = a then c a - 1 else if x = b then c b + 1 else c x
    0 < c a → c a * typeCount n c = (c b + 1) * typeCount n c' := by
  intro c' hca_pos
  -- Double count pairs `(w, i)` where `count w = c` and `w i = a`, mapped bijectively to
  -- `(w', i)` where `count w' = c'` and `w' i = b`.
  let S1 := Finset.univ.filter (fun p : (Fin n → α) × Fin n =>
    (∀ x, (Finset.univ.filter (fun j => p.1 j = x)).card = c x) ∧ p.1 p.2 = a)
  let S2 := Finset.univ.filter (fun p : (Fin n → α) × Fin n =>
    (∀ x, (Finset.univ.filter (fun j => p.1 j = x)).card = c' x) ∧ p.1 p.2 = b)
  let emb : (Σ _ : Fin n → α, Fin n) ↪ (Fin n → α) × Fin n :=
    ⟨fun ⟨w, i⟩ => (w, i), fun ⟨w1, i1⟩ ⟨w2, i2⟩ h => by cases h; rfl⟩
  have hS1_card : S1.card = c a * typeCount n c := by
    have hbi : S1 = ((Finset.univ.filter (fun w : Fin n → α =>
        ∀ x, (Finset.univ.filter (fun j => w j = x)).card = c x)).sigma
        (fun w => Finset.univ.filter (fun i : Fin n => w i = a))).map emb := by
      ext ⟨w, i⟩
      simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
        true_and, S1]
      constructor
      · rintro ⟨hw, hi⟩
        exact ⟨⟨w, i⟩, ⟨hw, hi⟩, rfl⟩
      · rintro ⟨⟨w', i'⟩, ⟨hw', hi'⟩, heq⟩
        change (w', i') = (w, i) at heq
        cases heq
        exact ⟨hw', hi'⟩
    rw [hbi, Finset.card_map, Finset.card_sigma]
    have hconst : ∀ w ∈ Finset.univ.filter (fun w : Fin n → α =>
        ∀ x, (Finset.univ.filter (fun j => w j = x)).card = c x),
        (Finset.univ.filter (fun i : Fin n => w i = a)).card = c a := fun w hw =>
      (Finset.mem_filter.mp hw).2 a
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hS2_card : S2.card = (c b + 1) * typeCount n c' := by
    have hbi : S2 = ((Finset.univ.filter (fun w : Fin n → α =>
        ∀ x, (Finset.univ.filter (fun j => w j = x)).card = c' x)).sigma
        (fun w => Finset.univ.filter (fun i : Fin n => w i = b))).map emb := by
      ext ⟨w, i⟩
      simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
        true_and, S2]
      constructor
      · rintro ⟨hw, hi⟩
        exact ⟨⟨w, i⟩, ⟨hw, hi⟩, rfl⟩
      · rintro ⟨⟨w', i'⟩, ⟨hw', hi'⟩, heq⟩
        change (w', i') = (w, i) at heq
        cases heq
        exact ⟨hw', hi'⟩
    rw [hbi, Finset.card_map, Finset.card_sigma]
    have hconst : ∀ w ∈ Finset.univ.filter (fun w : Fin n → α =>
        ∀ x, (Finset.univ.filter (fun j => w j = x)).card = c' x),
        (Finset.univ.filter (fun i : Fin n => w i = b)).card = c b + 1 := fun w hw => by
      have h := (Finset.mem_filter.mp hw).2 b
      dsimp [c'] at h
      simp only [hab.symm, ↓reduceIte] at h
      exact h
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hbij : S1.card = S2.card := by
    refine Finset.card_bij (fun p _ => (Function.update p.1 p.2 b, p.2)) ?_ ?_ ?_
    · intro ⟨w, i⟩ hp
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hcw, hwia⟩
      refine ⟨fun x => ?_, Function.update_self i b w⟩
      by_cases hxa : x = a
      · rw [hxa]
        have hflt : Finset.univ.filter (fun j => Function.update w i b j = a) =
            (Finset.univ.filter (fun j => w j = a)).erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
          by_cases hji : j = i
          · rw [hji]; simp [Function.update_self, hab.symm]
          · simp [hji]
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwia⟩), hcw a]
        dsimp [c']
        simp
      · by_cases hxb : x = b
        · rw [hxb]
          have hflt : Finset.univ.filter (fun j => Function.update w i b j = b) =
              insert i (Finset.univ.filter (fun j => w j = b)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hji : j = i
            · rw [hji]; simp [Function.update_self]
            · simp [hji]
          have hnot : i ∉ Finset.univ.filter (fun j => w j = b) := by
            simp [hwia, hab]
          rw [hflt, Finset.card_insert_of_notMem hnot, hcw b]
          dsimp [c']
          simp only [hab.symm, ↓reduceIte]
        · have hflt : Finset.univ.filter (fun j => Function.update w i b j = x) =
              Finset.univ.filter (fun j => w j = x) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hji : j = i
            · rw [hji]; simp [Function.update_self, hwia, Ne.symm hxa, Ne.symm hxb]
            · simp [Function.update_of_ne hji]
          rw [hflt, hcw x]
          dsimp [c']
          simp [hxa, hxb]
    · intro ⟨w1, i1⟩ hp1 ⟨w2, i2⟩ hp2 heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hw_eq, rfl⟩
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      ext x
      · dsimp only
        by_cases hxi : x = i1
        · subst hxi; rw [hp1.2, hp2.2]
        · have h1 := congrFun hw_eq x
          rwa [Function.update_of_ne hxi, Function.update_of_ne hxi] at h1
      · rfl
    · intro ⟨w', i⟩ hp'
      simp only [S2, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢
      rcases hp' with ⟨hcw', hw'ib⟩
      refine ⟨(Function.update w' i a, i), ⟨fun x => ?_, Function.update_self i a w'⟩, ?_⟩
      · by_cases hxa : x = a
        · rw [hxa]
          have hflt : Finset.univ.filter (fun j => Function.update w' i a j = a) =
              insert i (Finset.univ.filter (fun j => w' j = a)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hji : j = i
            · rw [hji]; simp [Function.update_self]
            · simp [hji]
          have hnot : i ∉ Finset.univ.filter (fun j => w' j = a) := by
            simp [hw'ib, hab.symm]
          rw [hflt, Finset.card_insert_of_notMem hnot, hcw' a]
          dsimp [c']
          simp only [↓reduceIte]
          omega
        · by_cases hxb : x = b
          · rw [hxb]
            have hflt : Finset.univ.filter (fun j => Function.update w' i a j = b) =
                (Finset.univ.filter (fun j => w' j = b)).erase i := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
              by_cases hji : j = i
              · rw [hji]; simp [Function.update_self, hab]
              · simp [hji]
            rw [hflt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw'ib⟩),
              hcw' b]
            dsimp [c']
            simp only [hab.symm, ↓reduceIte]
            omega
          · have hflt : Finset.univ.filter (fun j => Function.update w' i a j = x) =
                Finset.univ.filter (fun j => w' j = x) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hji : j = i
              · rw [hji]; simp [Function.update_self, hw'ib, Ne.symm hxa, Ne.symm hxb]
              · simp [Function.update_of_ne hji]
            rw [hflt, hcw' x]
            dsimp [c']
            simp [hxa, hxb]
      · ext x
        · dsimp only
          by_cases hxi : x = i
          · subst hxi; rw [Function.update_self, hw'ib]
          · rw [Function.update_of_ne hxi, Function.update_of_ne hxi]
        · rfl
  linarith

lemma typeCount_le_exp_entropy {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (hn : 0 < n)
    (c : α → ℕ) (hsum : ∑ a : α, c a = n) :
    let p : α → ℝ := fun a => (c a : ℝ) / (n : ℝ)
    (typeCount n c : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy p) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp : IsProbDist p := by
    refine ⟨fun a => div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
    dsimp [p]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum, mul_inv_cancel₀ hn_pos.ne']
  have h1 : (typeCount n c : ℝ) * (∏ a : α, p a ^ c a) ≤ 1 := by
    let cFin : α → Fin (n + 1) := fun a => ⟨c a, Nat.lt_succ_of_le (by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))⟩
    have hsum_all := sum_typeCount_mul_pow n p
    rw [hp.2, one_pow] at hsum_all
    have hle : (typeCount n (fun a => (cFin a).1) : ℝ) * ∏ a : α, p a ^ (cFin a).1 ≤
        ∑ c' : α → Fin (n + 1), (typeCount n (fun a => (c' a).1) : ℝ) * ∏ a : α, p a ^ (c' a).1 :=
      Finset.single_le_sum
        (f := fun c' : α → Fin (n + 1) =>
          (typeCount n (fun a => (c' a).1) : ℝ) * ∏ a : α, p a ^ (c' a).1)
        (fun c' _ => mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg (fun a _ => pow_nonneg (hp.1 a) _))) (Finset.mem_univ cFin)
    linarith
  have hprod_eq : ∏ a : α, p a ^ c a = (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy p) := by
    have hpos_prod : 0 < ∏ a : α, p a ^ c a := by
      refine Finset.prod_pos (fun a _ => ?_)
      by_cases hca : c a = 0
      · simp [hca]
      · exact pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hca)) hn_pos) _
    have hlog : log2 (∏ a : α, p a ^ c a) = -(n : ℝ) * shannonEntropy p := by
      unfold log2 shannonEntropy
      rw [Real.log_prod (fun a _ => by
        by_cases hca : c a = 0
        · simp [hca]
        · exact (pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hca)) hn_pos) _).ne')]
      have hterm : ∀ a : α, Real.log (p a ^ c a) / Real.log 2 =
          (n : ℝ) * (if p a = 0 then 0 else p a * log2 (p a)) := by
        intro a
        by_cases hca : c a = 0
        · have hpa : p a = 0 := by simp [p, hca]
          simp [hca, hpa]
        · have hpa_pos : 0 < p a := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hca)) hn_pos
          rw [Real.log_pow]
          have hca_eq : (c a : ℝ) = (n : ℝ) * p a := by
            dsimp [p]; field_simp [hn_pos.ne']
          rw [hca_eq]
          simp only [hpa_pos.ne', ↓reduceIte, log2]
          ring
      calc
        (∑ a : α, Real.log (p a ^ c a)) / Real.log 2
            = ∑ a : α, Real.log (p a ^ c a) / Real.log 2 := by
              simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = ∑ a : α, (n : ℝ) * (if p a = 0 then 0 else p a * log2 (p a)) :=
            Finset.sum_congr rfl (fun a _ => hterm a)
        _ = (n : ℝ) * ∑ a : α, (if p a = 0 then 0 else p a * log2 (p a)) :=
            (Finset.mul_sum _ _ _).symm
        _ = -(n : ℝ) * (-∑ a : α, if p a = 0 then 0 else p a * log2 (p a)) := by ring
    calc
      ∏ a : α, p a ^ c a = (2 : ℝ) ^ (log2 (∏ a : α, p a ^ c a)) := by
          unfold log2
          have : Real.log 2 * (Real.log (∏ a : α, p a ^ c a) / Real.log 2) =
              Real.log (∏ a : α, p a ^ c a) := mul_div_cancel₀ _ log_two_pos.ne'
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), this, Real.exp_log hpos_prod]
      _ = (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy p) := by rw [hlog]
  rw [hprod_eq] at h1
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy p) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (typeCount n c : ℝ) ≤ ((2 : ℝ) ^ (-(n : ℝ) * shannonEntropy p))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hpow_pos]
    exact h1
  have h2' : (typeCount n c : ℝ) ≤ (2 : ℝ) ^ (-(-(n : ℝ) * shannonEntropy p)) := by
    rw [Real.rpow_neg (by norm_num)]
    exact h2
  rwa [neg_mul, neg_neg] at h2'

lemma typeCount_ge_poly_exp_entropy {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (hn : 0 < n)
    (c : α → ℕ) (hsum : ∑ a : α, c a = n) :
    let p : α → ℝ := fun a => (c a : ℝ) / (n : ℝ)
    (2 : ℝ) ^ ((n : ℝ) * shannonEntropy p) ≤
      ((n + 1 : ℝ) ^ Fintype.card α) * (typeCount n c : ℝ) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp : IsProbDist p := by
    refine ⟨fun a => div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
    dsimp [p]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum, mul_inv_cancel₀ hn_pos.ne']
  have hmax : ∀ (d : ℕ) (c' : α → ℕ),
      (∑ a : α, (if c' a ≤ c a then c a - c' a else c' a - c a)) = d →
      ∑ a : α, c' a = n →
      (∀ a, c a = 0 → c' a = 0) →
      (typeCount n c' : ℝ) * (∏ a : α, p a ^ c' a) ≤
        (typeCount n c : ℝ) * (∏ a : α, p a ^ c a) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro c' hd hsum' hsupp
      by_cases heq : ∀ a, c' a = c a
      · have heq' : c' = c := funext heq
        subst heq'
        exact le_rfl
      · push Not at heq
        have hex_lt : ∃ b : α, c' b < c b := by
          by_contra hnone
          push Not at hnone
          obtain ⟨a0, ha0⟩ := heq
          have hgt : c a0 < c' a0 := lt_of_le_of_ne (hnone a0) ha0.symm
          have hlt_sum : ∑ a : α, c a < ∑ a : α, c' a :=
            Finset.sum_lt_sum (fun a _ => hnone a) ⟨a0, Finset.mem_univ a0, hgt⟩
          linarith
        have hex_gt : ∃ a : α, c a < c' a := by
          by_contra hnone
          push Not at hnone
          obtain ⟨b0, hb0⟩ := hex_lt
          have hlt_sum : ∑ a : α, c' a < ∑ a : α, c a :=
            Finset.sum_lt_sum (fun a _ => hnone a) ⟨b0, Finset.mem_univ b0, hb0⟩
          linarith
        obtain ⟨a, ha_gt⟩ := hex_gt
        obtain ⟨b, hb_lt⟩ := hex_lt
        have hab : a ≠ b := fun h => by subst h; omega
        let c'' : α → ℕ := fun x => if x = a then c' a - 1 else if x = b then c' b + 1 else c' x
        have hswap := typeCount_swap_identity n c' a b hab (Nat.zero_lt_of_lt ha_gt)
        have hsum'' : ∑ x : α, c'' x = n := by
          have hsplit : ∑ x : α, c'' x + 1 = ∑ x : α, c' x + 1 := by
            have ha_mem : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
            have hb_mem : b ∈ (Finset.univ : Finset α).erase a :=
              Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
            rw [← Finset.add_sum_erase Finset.univ c'' ha_mem,
              ← Finset.add_sum_erase ((Finset.univ : Finset α).erase a) c'' hb_mem,
              ← Finset.add_sum_erase Finset.univ c' ha_mem,
              ← Finset.add_sum_erase ((Finset.univ : Finset α).erase a) c' hb_mem]
            have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, c'' x =
                ∑ x ∈ (Finset.univ.erase a).erase b, c' x := by
              refine Finset.sum_congr rfl (fun x hx => ?_)
              have hne_b : x ≠ b := (Finset.mem_erase.mp hx).1
              have hne_a : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              dsimp [c'']
              simp [hne_a, hne_b]
            dsimp [c'']
            simp only [↓reduceIte, hab.symm]
            rw [hrest]
            omega
          linarith
        have hsupp'' : ∀ x, c x = 0 → c'' x = 0 := by
          intro x hx
          by_cases hxb : x = b
          · rw [hxb] at hx; omega
          · by_cases hxa : x = a
            · dsimp [c'']; simp [hxa, hsupp a (hxa ▸ hx)]
            · simp [c'', hxa, hxb, hsupp x hx]
        let dist : α → ℕ := fun x => if c' x ≤ c x then c x - c' x else c' x - c x
        let dist'' : α → ℕ := fun x => if c'' x ≤ c x then c x - c'' x else c'' x - c x
        have hd_lt : ∑ x : α, dist'' x < d := by
          rw [← hd]
          have hle : ∀ x : α, dist'' x ≤ dist x := by
            intro x
            dsimp [dist'', dist, c'']
            by_cases hxa : x = a
            · simp only [hxa, ↓reduceIte]; split_ifs <;> omega
            · by_cases hxb : x = b
              · simp only [hxb, hab.symm, ↓reduceIte]; split_ifs <;> omega
              · simp only [hxa, hxb, ↓reduceIte]; exact le_rfl
          have hlt_a : dist'' a < dist a := by
            dsimp [dist'', dist, c'']
            simp only [↓reduceIte]
            split_ifs <;> omega
          exact Finset.sum_lt_sum (fun x _ => hle x) ⟨a, Finset.mem_univ a, hlt_a⟩
        have hterm_le : (typeCount n c' : ℝ) * (∏ x : α, p x ^ c' x) ≤
            (typeCount n c'' : ℝ) * (∏ x : α, p x ^ c'' x) := by
          have hca_pos : 0 < c a := by
            by_contra h0
            have hca0 : c a = 0 := Nat.eq_zero_of_not_pos h0
            have := hsupp a hca0
            omega
          have hpa_pos : 0 < p a := div_pos (Nat.cast_pos.mpr hca_pos) hn_pos
          have hpb_pos : 0 < p b := div_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hb_lt)) hn_pos
          have hprod_rel : (∏ x : α, p x ^ c' x) * p b = (∏ x : α, p x ^ c'' x) * p a := by
            have ha_mem : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
            have hb_mem : b ∈ (Finset.univ : Finset α).erase a :=
              Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
            rw [← Finset.mul_prod_erase Finset.univ (fun x => p x ^ c' x) ha_mem,
              ← Finset.mul_prod_erase (Finset.univ.erase a) (fun x => p x ^ c' x) hb_mem,
              ← Finset.mul_prod_erase Finset.univ (fun x => p x ^ c'' x) ha_mem,
              ← Finset.mul_prod_erase (Finset.univ.erase a) (fun x => p x ^ c'' x) hb_mem]
            have hrest : ∏ x ∈ (Finset.univ.erase a).erase b, p x ^ c' x =
                ∏ x ∈ (Finset.univ.erase a).erase b, p x ^ c'' x := by
              refine Finset.prod_congr rfl (fun x hx => ?_)
              have hne_b : x ≠ b := (Finset.mem_erase.mp hx).1
              have hne_a : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              dsimp [c'']
              simp [hne_a, hne_b]
            rw [hrest]
            have hca' : c' a = (c' a - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ c' a)).symm
            have hc''a : c'' a = c' a - 1 := by simp [c'']
            have hc''b : c'' b = c' b + 1 := by simp [c'', hab.symm]
            rw [hc''a, hc''b]
            conv_lhs => rw [hca', pow_succ]
            rw [pow_succ]
            ring
          have hswapR : (c' a : ℝ) * (typeCount n c' : ℝ) =
            ((c' b : ℝ) + 1) * (typeCount n c'' : ℝ) := by
            exact_mod_cast hswap
          have hratio : ((c' b : ℝ) + 1) * p a ≤ (c' a : ℝ) * p b := by
            dsimp [p]
            have h1 : (c' b : ℝ) + 1 ≤ (c b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hb_lt
            have h2 : (c a : ℝ) + 1 ≤ (c' a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha_gt
            rw [mul_div_assoc', mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ hn_pos.le
            nlinarith [Nat.cast_nonneg (α := ℝ) (c a), Nat.cast_nonneg (α := ℝ) (c b)]
          have hmul_ineq :
              ((c' b : ℝ) + 1) * p a * ((typeCount n c' : ℝ) * ∏ x : α, p x ^ c' x) ≤
                ((c' a : ℝ) * p b) * ((typeCount n c' : ℝ) * ∏ x : α, p x ^ c' x) :=
            mul_le_mul_of_nonneg_right hratio (mul_nonneg (Nat.cast_nonneg _)
              (Finset.prod_nonneg (fun x _ => pow_nonneg (hp.1 x) _)))
          have hlhs_eq :
              ((c' a : ℝ) * p b) * ((typeCount n c' : ℝ) * ∏ x : α, p x ^ c' x) =
                ((c' b : ℝ) + 1) * p a * ((typeCount n c'' : ℝ) * ∏ x : α, p x ^ c'' x) := by
            calc
              ((c' a : ℝ) * p b) * ((typeCount n c' : ℝ) * ∏ x : α, p x ^ c' x)
                  = ((c' a : ℝ) * (typeCount n c' : ℝ)) * ((∏ x : α, p x ^ c' x) * p b) := by ring
              _ = (((c' b : ℝ) + 1) * (typeCount n c'' : ℝ)) * ((∏ x : α, p x ^ c'' x) * p a) := by
                  rw [hswapR, hprod_rel]
              _ = ((c' b : ℝ) + 1) * p a * ((typeCount n c'' : ℝ) * ∏ x : α, p x ^ c'' x) := by ring
          rw [hlhs_eq] at hmul_ineq
          have hpos_coeff : 0 < ((c' b : ℝ) + 1) * p a := mul_pos (by positivity) hpa_pos
          exact le_of_mul_le_mul_left hmul_ineq hpos_coeff
        exact le_trans hterm_le (ih _ hd_lt c'' rfl hsum'' hsupp'')
  have hsum_all := sum_typeCount_mul_pow n p
  rw [hp.2, one_pow] at hsum_all
  have hbound_each : ∀ c' : α → Fin (n + 1),
      (typeCount n (fun a => (c' a).1) : ℝ) * (∏ a : α, p a ^ (c' a).1) ≤
        (typeCount n c : ℝ) * (∏ a : α, p a ^ c a) := by
    intro c'
    by_cases hzero : typeCount n (fun a => (c' a).1) = 0
    · rw [hzero, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun a _ => pow_nonneg (hp.1 a) _))
    · have hsum' := typeCount_sum_eq n (fun a => (c' a).1) (Nat.pos_of_ne_zero hzero)
      by_cases hsupp : ∀ a, c a = 0 → (c' a).1 = 0
      · exact hmax _ (fun a => (c' a).1) rfl hsum' hsupp
      · push Not at hsupp
        obtain ⟨a0, ha0, ha0'⟩ := hsupp
        have hpa0 : p a0 = 0 := by simp [p, ha0]
        have hprod0 : ∏ a : α, p a ^ (c' a).1 = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a0) (by rw [hpa0, zero_pow ha0'])
        rw [hprod0, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun a _ => pow_nonneg (hp.1 a) _))
  have hle_sum : (1 : ℝ) ≤ (Fintype.card (α → Fin (n + 1)) : ℝ) *
      ((typeCount n c : ℝ) * (∏ a : α, p a ^ c a)) := by
    calc
      (1 : ℝ) = ∑ c' : α → Fin (n + 1),
          (typeCount n (fun a => (c' a).1) : ℝ) * ∏ a : α, p a ^ (c' a).1 := hsum_all.symm
      _ ≤ ∑ _c' : α → Fin (n + 1), (typeCount n c : ℝ) * (∏ a : α, p a ^ c a) :=
          Finset.sum_le_sum (fun c' _ => hbound_each c')
      _ = (Fintype.card (α → Fin (n + 1)) : ℝ) * ((typeCount n c : ℝ) * (∏ a : α, p a ^ c a)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_eq : (Fintype.card (α → Fin (n + 1)) : ℝ) = (n + 1 : ℝ) ^ Fintype.card α := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [hcard_eq] at hle_sum
  have hprod_eq : ∏ a : α, p a ^ c a = (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy p) := by
    have hpos_prod : 0 < ∏ a : α, p a ^ c a := by
      refine Finset.prod_pos (fun a _ => ?_)
      by_cases hca : c a = 0
      · simp [hca]
      · exact pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hca)) hn_pos) _
    have hlog : log2 (∏ a : α, p a ^ c a) = -(n : ℝ) * shannonEntropy p := by
      unfold log2 shannonEntropy
      rw [Real.log_prod (fun a _ => by
        by_cases hca : c a = 0
        · simp [hca]
        · exact (pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hca)) hn_pos) _).ne')]
      have hterm : ∀ a : α, Real.log (p a ^ c a) / Real.log 2 =
          (n : ℝ) * (if p a = 0 then 0 else p a * log2 (p a)) := by
        intro a
        by_cases hca : c a = 0
        · have hpa : p a = 0 := by simp [p, hca]
          simp [hca, hpa]
        · have hpa_pos : 0 < p a := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hca)) hn_pos
          rw [Real.log_pow]
          have hca_eq : (c a : ℝ) = (n : ℝ) * p a := by dsimp [p]; field_simp [hn_pos.ne']
          rw [hca_eq]
          simp only [hpa_pos.ne', ↓reduceIte, log2]
          ring
      calc
        (∑ a : α, Real.log (p a ^ c a)) / Real.log 2
            = ∑ a : α, Real.log (p a ^ c a) / Real.log 2 := by
              simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = ∑ a : α, (n : ℝ) * (if p a = 0 then 0 else p a * log2 (p a)) :=
            Finset.sum_congr rfl (fun a _ => hterm a)
        _ = (n : ℝ) * ∑ a : α, (if p a = 0 then 0 else p a * log2 (p a)) :=
            (Finset.mul_sum _ _ _).symm
        _ = -(n : ℝ) * (-∑ a : α, if p a = 0 then 0 else p a * log2 (p a)) := by ring
    calc
      ∏ a : α, p a ^ c a = (2 : ℝ) ^ (log2 (∏ a : α, p a ^ c a)) := by
          unfold log2
          have : Real.log 2 * (Real.log (∏ a : α, p a ^ c a) / Real.log 2) =
              Real.log (∏ a : α, p a ^ c a) := mul_div_cancel₀ _ log_two_pos.ne'
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), this, Real.exp_log hpos_prod]
      _ = (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy p) := by rw [hlog]
  rw [hprod_eq] at hle_sum
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) * shannonEntropy p) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hpos_mul : (2 : ℝ) ^ ((n : ℝ) * shannonEntropy p) =
      ((2 : ℝ) ^ (-(n : ℝ) * shannonEntropy p))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num), neg_mul, neg_neg]
  rw [hpos_mul, inv_eq_one_div, div_le_iff₀ hpow_pos]
  linarith

end CausalConverseAndGreedy

section TypeCoveringBridge

lemma upperVectorSet_isCompact (T : LossTable) (b : ℕ+) :
    IsCompact { l : Word T.X b.1 → ℝ | IsUpperVector T b l } := by
  have hsub : { l : Word T.X b.1 → ℝ | IsUpperVector T b l } ⊆
      Set.Icc (fun _ => (0 : ℝ)) (fun _ => (b.1 : ℝ)) := by
    intro l hl
    exact ⟨hl.1, hl.2.1⟩
  have hc1 : IsClosed { l : Word T.X b.1 → ℝ | ∀ u, 0 ≤ l u } := by
    rw [show { l : Word T.X b.1 → ℝ | ∀ u, 0 ≤ l u } = ⋂ u, { l | 0 ≤ l u } by ext; simp]
    exact isClosed_iInter (fun u => isClosed_le continuous_const (continuous_apply u))
  have hc2 : IsClosed { l : Word T.X b.1 → ℝ | ∀ u, l u ≤ (b.1 : ℝ) } := by
    rw [show { l : Word T.X b.1 → ℝ | ∀ u, l u ≤ (b.1 : ℝ) } = ⋂ u,
      { l | l u ≤ (b.1 : ℝ) } by ext; simp]
    exact isClosed_iInter (fun u => isClosed_le (continuous_apply u) continuous_const)
  have hc3 : IsClosed { l : Word T.X b.1 → ℝ | ∀ (μ : Word T.X b.1 → ℝ), IsProbDist μ →
      (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
        ∑ u : Word T.X b.1, μ u * l u } := by
    rw [show { l : Word T.X b.1 → ℝ | ∀ (μ : Word T.X b.1 → ℝ), IsProbDist μ →
        (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
          ∑ u : Word T.X b.1, μ u * l u } =
        ⋂ (μ : Word T.X b.1 → ℝ), ⋂ (_ : IsProbDist μ),
          { l | (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
            ∑ u : Word T.X b.1, μ u * l u } by ext; simp]
    refine isClosed_iInter (fun μ => isClosed_iInter (fun _ => ?_))
    exact isClosed_le continuous_const (continuous_finsetSum Finset.univ (fun u _ =>
      continuous_const.mul (continuous_apply u)))
  have heq : { l : Word T.X b.1 → ℝ | IsUpperVector T b l } =
      ({ l : Word T.X b.1 → ℝ | ∀ u, 0 ≤ l u } ∩
       { l : Word T.X b.1 → ℝ | ∀ u, l u ≤ (b.1 : ℝ) }) ∩
      { l : Word T.X b.1 → ℝ | ∀ (μ : Word T.X b.1 → ℝ), IsProbDist μ →
        (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
          ∑ u : Word T.X b.1, μ u * l u } := by
    ext l; simp only [IsUpperVector, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  rw [heq] at hsub
  exact IsCompact.of_isClosed_subset isCompact_Icc ((hc1.inter hc2).inter hc3) hsub

lemma exists_finite_upperVector_net (T : LossTable) (b : ℕ+) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y0 : Finset (Word T.X b.1 → ℝ), Y0.Nonempty ∧
      (∀ y ∈ Y0, IsUpperVector T b y) ∧
      ∀ l : Word T.X b.1 → ℝ, IsUpperVector T b l → ∃ y ∈ Y0, ∀ u, y u ≤ l u + δ := by
  classical
  let Lset : Set (Word T.X b.1 → ℝ) := { l | IsUpperVector T b l }
  have hcomp : IsCompact Lset := upperVectorSet_isCompact T b
  let U : Lset → Set (Word T.X b.1 → ℝ) := fun l0 =>
    { l | ∀ u : Word T.X b.1, |l u - l0.1 u| < δ }
  have hU_open : ∀ l0 : Lset, IsOpen (U l0) := fun l0 => by
    have heq : U l0 = ⋂ u : Word T.X b.1, { l : Word T.X b.1 → ℝ | |l u - l0.1 u| < δ } := by
      ext l; simp [U]
    rw [heq]
    refine isOpen_iInter_of_finite (fun u => isOpen_lt ?_ continuous_const)
    exact ((continuous_apply u).sub continuous_const).abs
  have hcov : Lset ⊆ ⋃ l0 : Lset, U l0 := fun l hl => by
    refine Set.mem_iUnion.mpr ⟨⟨l, hl⟩, fun u => ?_⟩
    simpa using hδ
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hU_open hcov
  let Y0 : Finset (Word T.X b.1 → ℝ) := t.image Subtype.val
  have hY0_sub : ∀ y ∈ Y0, IsUpperVector T b y := by
    intro y hy
    obtain ⟨l0, _, rfl⟩ := Finset.mem_image.mp hy
    exact l0.2
  have hY0_cov : ∀ l, IsUpperVector T b l → ∃ y ∈ Y0, ∀ u, y u ≤ l u + δ := by
    intro l hl
    have hmem := ht hl
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨l0, hl0t, hlU⟩ := hmem
    refine ⟨l0.1, Finset.mem_image.mpr ⟨l0, hl0t, rfl⟩, fun u => ?_⟩
    have hlt := (abs_sub_lt_iff.mp (hlU u)).2
    linarith
  have hconst_mem : IsUpperVector T b (fun _ => (b.1 : ℝ)) := const_upperVector T b
  obtain ⟨y0, hy0, _⟩ := hY0_cov _ hconst_mem
  exact ⟨Y0, ⟨y0, hy0⟩, hY0_sub, hY0_cov⟩

/-- Finite von Neumann minimax on `Y0`: there exists `π ∈ Δ(Y0)` uniformly achieving
`2^{-sδ} V_b(s)`. -/
lemma exists_uniform_pi_on_Y0 (T : LossTable) (b : ℕ+) {s δ : ℝ} (hs : 0 ≤ s) (_hδ : 0 < δ)
    (Y0 : Finset (Word T.X b.1 → ℝ)) (hY0_ne : Y0.Nonempty)
    (_hY0_sub : ∀ y ∈ Y0, IsUpperVector T b y)
    (hY0_net : ∀ l : Word T.X b.1 → ℝ, IsUpperVector T b l → ∃ y ∈ Y0, ∀ u, y u ≤ l u + δ) :
    ∃ π : Y0 → ℝ, IsProbDist π ∧
      ∀ u : Word T.X b.1, (2 : ℝ) ^ (-s * δ) * V_b T b s ≤ ∑ y : Y0, π y * (2 : ℝ) ^ (-s * y.1 u) :=
        by
  classical
  let target : ℝ := (2 : ℝ) ^ (-s * δ) * V_b T b s
  have hVb_pos : 0 < V_b T b s := V_b_pos T b hs
  have htarget_pos : 0 < target := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hVb_pos
  let col : Y0 → Word T.X b.1 → ℝ := fun y u => (2 : ℝ) ^ (-s * y.1 u)
  let ΔY : Set (Y0 → ℝ) := { π | IsProbDist π }
  have hΔY_comp : IsCompact ΔY := probDistSet_isCompact
  have hΔY_conv : Convex ℝ ΔY := by
    intro p1 hp1 p2 hp2 a b' ha hb' hab'
    refine ⟨fun y => add_nonneg (mul_nonneg ha (hp1.1 y)) (mul_nonneg hb' (hp2.1 y)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1.2, hp2.2]
    linarith
  let Lmap : (Y0 → ℝ) → (Word T.X b.1 → ℝ) := fun π u => ∑ y : Y0, π y * col y u
  have hL_cont : Continuous Lmap := continuous_pi (fun u =>
    continuous_finsetSum Finset.univ (fun y _ => (continuous_apply y).mul continuous_const))
  have hL_lin : ∀ a b' : ℝ, ∀ p1 p2 : Y0 → ℝ, Lmap (a • p1 + b' • p2) =
    a • Lmap p1 + b' • Lmap p2 := by
    intro a b' p1 p2; ext u; dsimp [Lmap]
    calc
      ∑ y : Y0, (a * p1 y + b' * p2 y) * col y u
          = ∑ y : Y0, (a * (p1 y * col y u) + b' * (p2 y * col y u)) :=
            Finset.sum_congr rfl (fun y _ => by ring)
      _ = a * (∑ y : Y0, p1 y * col y u) + b' * (∑ y : Y0, p2 y * col y u) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  let KY : Set (Word T.X b.1 → ℝ) := Lmap '' ΔY
  have hKY_comp : IsCompact KY := hΔY_comp.image hL_cont
  have hKY_conv : Convex ℝ KY := by
    rintro _ ⟨p1, hp1, rfl⟩ _ ⟨p2, hp2, rfl⟩ a b' ha hb' hab'
    exact ⟨a • p1 + b' • p2, hΔY_conv hp1 hp2 ha hb' hab', hL_lin a b' p1 p2⟩
  let Ncone : Set (Word T.X b.1 → ℝ) := { z | ∀ u, z u ≤ 0 }
  have hN_closed : IsClosed Ncone := by
    rw [show Ncone = ⋂ u : Word T.X b.1, { z : Word T.X b.1 → ℝ | z u ≤ 0 } by ext; simp [Ncone]]
    exact isClosed_iInter (fun u => isClosed_le (continuous_apply u) continuous_const)
  have hN_conv : Convex ℝ Ncone := fun z1 hz1 z2 hz2 a b' ha hb' _ u =>
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hz1 u))
      (mul_nonpos_of_nonneg_of_nonpos hb' (hz2 u))
  let C : Set (Word T.X b.1 → ℝ) := KY + Ncone
  have hC_closed : IsClosed C := hN_closed.add_left_of_isCompact hKY_comp
  have hC_conv : Convex ℝ C := hKY_conv.add hN_conv
  have hstep : ∀ ε : ℝ, 0 < ε → (fun _ : Word T.X b.1 => target - ε) ∈ C := by
    intro ε hε
    by_contra hnot
    obtain ⟨f, sep, hfC, hfc⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hnot
    let P0 : Word T.X b.1 → ℝ := fun u => f (Pi.single u 1)
    obtain ⟨y0, hy0⟩ := hY0_ne
    have hL0_KY : Lmap (fun y => if y = ⟨y0, hy0⟩ then 1 else 0) ∈ KY :=
      ⟨fun y => if y = ⟨y0, hy0⟩ then 1 else 0,
        ⟨fun _ => by dsimp only; split_ifs <;> norm_num, by simp⟩, rfl⟩
    have hP0_nn : ∀ u, 0 ≤ P0 u := by
      intro u
      by_contra hneg
      push Not at hneg
      let M : ℝ := (|sep - f (Lmap (fun y => if y = ⟨y0, hy0⟩ then 1 else 0))| + 1) / (-P0 u)
      have hM_pos : 0 < M := div_pos (by positivity) (neg_pos.mpr hneg)
      have hmem : Lmap (fun y => if y = ⟨y0, hy0⟩ then 1 else 0) + (-M) • Pi.single u (1 : ℝ) ∈ C :=
        by
        refine ⟨_, hL0_KY, (-M) • Pi.single u 1, fun u' => ?_, rfl⟩
        by_cases hu' : u' = u <;> simp [hu', hM_pos.le]
      have hlt := hfC _ hmem
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have hprod : (-M) * P0 u = |sep - f (Lmap (fun y => if y = ⟨y0, hy0⟩ then 1 else 0))| + 1 :=
        by
        dsimp [M]; field_simp [hneg.ne]
      linarith [le_abs_self (sep - f (Lmap (fun y => if y = ⟨y0, hy0⟩ then 1 else 0)))]
    have hS_pos : 0 < ∑ u : Word T.X b.1, P0 u := by
      by_contra hle
      push Not at hle
      have h0 : ∑ u : Word T.X b.1, P0 u = 0 :=
        le_antisymm hle (Finset.sum_nonneg (fun u _ => hP0_nn u))
      have hP0z : ∀ u, P0 u = 0 := fun u =>
        le_antisymm (le_trans (Finset.single_le_sum (fun u' _ =>
          hP0_nn u') (Finset.mem_univ u)) h0.le)
          (hP0_nn u)
      have hf0 : ∀ v, f v = 0 := fun v => by
        rw [linear_functional_apply f v]
        exact Finset.sum_eq_zero (fun u _ => by simp [P0, hP0z u])
      have hL0_C : Lmap (fun y => if y = ⟨y0, hy0⟩ then 1 else 0) ∈ C :=
        ⟨_, hL0_KY, 0, fun _ => le_rfl, by simp⟩
      have h1 := hfC _ hL0_C
      have h2 := hfc
      rw [hf0 _] at h1
      rw [hf0 _] at h2
      linarith
    let S : ℝ := ∑ u : Word T.X b.1, P0 u
    have hS_ne : S ≠ 0 := hS_pos.ne'
    let P : Word T.X b.1 → ℝ := fun u => P0 u / S
    have hP : IsProbDist P := ⟨fun u => div_nonneg (hP0_nn u) hS_pos.le, by
      dsimp [P]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_inv_cancel₀ hS_ne]⟩
    -- By `V_b T b s ≤ sSup ...` at `P`, there exists `l ∈ L_b` with
    -- `∑ P u 2^{-s l u} > V_b - ε * 2^{sδ}/2`
    have hVb_le : V_b T b s ≤ sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } := by
      refine csInf_le ⟨0, by
        rintro v ⟨P', hP', rfl⟩
        exact le_trans (Finset.sum_nonneg (fun u _ =>
          mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))
          (le_csSup (by
            refine ⟨1, ?_⟩
            rintro w ⟨l, hl, rfl⟩
            calc
              ∑ u : Word T.X b.1, P' u * (2 : ℝ) ^ (-s * l u)
                  ≤ ∑ u : Word T.X b.1, P' u * 1 := Finset.sum_le_sum (fun u _ =>
                    mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP'.1 u))
              _ = 1 := by
                simpa using hP'.2) ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩)⟩ ⟨P, hP, rfl⟩
    let gap : ℝ := (ε / 2) * (2 : ℝ) ^ (s * δ)
    have hgap_pos : 0 < gap := mul_pos (half_pos hε) (Real.rpow_pos_of_pos (by norm_num) _)
    have hex_l : ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        V_b T b s - gap < ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) := by
      by_contra hnone
      push Not at hnone
      have hsup_le : sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
          w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } ≤ V_b T b s - gap :=
        csSup_le ⟨∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * (b.1 : ℝ)),
          fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩ (by
            rintro w ⟨l, hl, rfl⟩; exact hnone l hl)
      linarith
    obtain ⟨lStar, hlStar, hlStar_gt⟩ := hex_l
    obtain ⟨yStar, hyStar_mem, hyStar_net⟩ := hY0_net lStar hlStar
    have hyStar_C : col ⟨yStar, hyStar_mem⟩ ∈ C := by
      refine ⟨Lmap (fun y => if y = ⟨yStar, hyStar_mem⟩ then 1 else 0),
        ⟨fun y => if y = ⟨yStar, hyStar_mem⟩ then 1 else 0,
          ⟨fun _ => by dsimp only; split_ifs <;> norm_num, by simp⟩, rfl⟩, 0, fun _ => le_rfl, ?_⟩
      ext u; simp [Lmap, col]
    have hsep_y := hfC _ hyStar_C
    have hfy_eq : f (col ⟨yStar, hyStar_mem⟩) =
      S * ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * yStar u) := by
      rw [linear_functional_apply f (col ⟨yStar, hyStar_mem⟩), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      dsimp [col, P, P0]
      field_simp [hS_ne]
    have hfc_eq : f (fun _ => target - ε) = S * (target - ε) := by
      dsimp [S]
      rw [linear_functional_apply f (fun _ => target - ε), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      dsimp [P0]; ring
    have hsum_net : (2 : ℝ) ^ (-s * δ) * ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * lStar u) ≤
        ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * yStar u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u _ => ?_)
      have hmul : (2 : ℝ) ^ (-s * δ) * (P u * (2 : ℝ) ^ (-s * lStar u)) =
          P u * (2 : ℝ) ^ (-s * (lStar u + δ)) := by
        have hadd : (2 : ℝ) ^ (-s * δ) * (2 : ℝ) ^ (-s * lStar u) =
          (2 : ℝ) ^ (-s * (lStar u + δ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        calc (2 : ℝ) ^ (-s * δ) * (P u * (2 : ℝ) ^ (-s * lStar u))
            = P u * ((2 : ℝ) ^ (-s * δ) * (2 : ℝ) ^ (-s * lStar u)) := by ring
          _ = P u * (2 : ℝ) ^ (-s * (lStar u + δ)) := by rw [hadd]
      rw [hmul]
      refine mul_le_mul_of_nonneg_left ?_ (hP.1 u)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (mul_le_mul_of_nonpos_left (hyStar_net u) (neg_nonpos.mpr hs))
    have hpow_cancel : (2 : ℝ) ^ (-s * δ) * gap = ε / 2 := by
      dsimp [gap]
      have h1 : (2 : ℝ) ^ (-s * δ) * (2 : ℝ) ^ (s * δ) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        simp
      calc
        (2 : ℝ) ^ (-s * δ) * (ε / 2 * (2 : ℝ) ^ (s * δ))
            = (ε / 2) * ((2 : ℝ) ^ (-s * δ) * (2 : ℝ) ^ (s * δ)) := by ring
        _ = ε / 2 := by rw [h1, mul_one]
    have hstrict : target - ε / 2 < ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * yStar u) := by
      have hmul_lt := mul_lt_mul_of_pos_left hlStar_gt
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-s * δ))
      rw [mul_sub, hpow_cancel] at hmul_lt
      exact lt_of_lt_of_le hmul_lt hsum_net
    have hlt_S : S * ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * yStar u) < S * (target - ε) := by
      linarith [hsep_y, hfc]
    have hlt' : ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * yStar u) < target - ε :=
      lt_of_mul_lt_mul_left hlt_S hS_pos.le
    linarith
  let Φ' : (Y0 → ℝ) → ℝ := fun π =>
    Finset.univ.inf' (⟨(word_nonempty T b).some, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Word T.X b.1)).Nonempty) (fun u => Lmap π u)
  have hΦ'_cont : Continuous Φ' := by
    have hneg : Continuous (fun π => Finset.univ.sup'
        (⟨(word_nonempty T b).some, Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Word T.X b.1)).Nonempty) (fun u => -Lmap π u)) :=
      finset_sup'_continuous Finset.univ _ _ (fun u _ =>
        (continuous_finsetSum Finset.univ (fun y _ =>
          (continuous_apply y).mul continuous_const)).neg)
    have heq : Φ' = fun π => -(Finset.univ.sup'
        (⟨(word_nonempty T b).some, Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Word T.X b.1)).Nonempty) (fun u => -Lmap π u)) := by
      funext π
      apply le_antisymm
      · rw [le_neg]
        refine Finset.sup'_le _ _ (fun u _ => ?_)
        rw [le_neg, neg_neg]
        dsimp [Φ']
        exact Finset.inf'_le (fun u' => Lmap π u') (Finset.mem_univ u)
      · dsimp [Φ']
        refine Finset.le_inf' _ _ (fun u _ => ?_)
        rw [neg_le]
        exact Finset.le_sup' (fun u' => -Lmap π u') (Finset.mem_univ u)
    rw [heq]
    exact hneg.neg
  obtain ⟨y0', hy0'⟩ := hY0_ne
  have hΔY_ne : ΔY.Nonempty :=
    ⟨fun y => if y = ⟨y0', hy0'⟩ then 1 else 0,
      ⟨fun _ => by dsimp only; split_ifs <;> norm_num, by simp⟩⟩
  obtain ⟨πStar, hπStar_mem, hπStar_max⟩ := hΔY_comp.exists_isMaxOn hΔY_ne hΦ'_cont.continuousOn
  refine ⟨πStar, hπStar_mem, fun u => ?_⟩
  have hle : target ≤ Φ' πStar := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (target - Φ' πStar) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨p, ⟨π, hπ, rfl⟩, z, hz, hpz⟩ := hstep ε hε
    have hΦπ : target - ε ≤ Φ' π := by
      refine Finset.le_inf' _ _ (fun u' _ => ?_)
      have heq := congrFun hpz u'
      change Lmap π u' + z u' = target - ε at heq
      have hzu := hz u'
      linarith
    have hmax := hπStar_max hπ
    change Φ' π ≤ Φ' πStar at hmax
    dsimp [ε] at hΦπ
    linarith
  exact le_trans hle (Finset.inf'_le (fun u' => Lmap πStar u') (Finset.mem_univ u))

lemma log_sum_ineq_two {a1 a2 b1 b2 : ℝ} (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hb1 : 0 < b1) (hb2 : 0 < b2) :
    (if a1 + a2 = 0 then 0 else (a1 + a2) * log2 ((a1 + a2) / (b1 + b2))) ≤
      (if a1 = 0 then 0 else a1 * log2 (a1 / b1)) +
        (if a2 = 0 then 0 else a2 * log2 (a2 / b2)) := by
  by_cases hA : a1 + a2 = 0
  · have ha1z : a1 = 0 := by linarith
    have ha2z : a2 = 0 := by linarith
    simp [ha1z, ha2z]
  · simp only [hA, ↓reduceIte]
    have hA_pos : 0 < a1 + a2 := lt_of_le_of_ne (add_nonneg ha1 ha2) (Ne.symm hA)
    have hB_pos : 0 < b1 + b2 := add_pos hb1 hb2
    let p : Bool → ℝ := fun x => if x then a1 / (a1 + a2) else a2 / (a1 + a2)
    let q : Bool → ℝ := fun x => if x then b1 / (b1 + b2) else b2 / (b1 + b2)
    have hp : IsProbDist p := ⟨fun x => by cases x <;> dsimp [p] <;> positivity, by
      rw [Fintype.sum_bool]; dsimp [p]; field_simp [hA_pos.ne']⟩
    have hq : IsProbDist q := ⟨fun x => by cases x <;> dsimp [q] <;> positivity, by
      rw [Fintype.sum_bool]; dsimp [q]; field_simp [hB_pos.ne']⟩
    have hac : ∀ x, p x ≠ 0 → 0 < q x := fun x _ => by
      cases x <;> dsimp [q] <;> positivity
    have hkl := klDiv_nonneg hp hq hac
    unfold klDiv at hkl
    rw [Fintype.sum_bool] at hkl
    dsimp [p, q] at hkl
    have hdiv1 : (a1 / (a1 + a2)) / (b1 / (b1 + b2)) = (a1 / b1) / ((a1 + a2) / (b1 + b2)) := by
      field_simp [hA_pos.ne', hB_pos.ne', hb1.ne']
    have hdiv2 : (a2 / (a1 + a2)) / (b2 / (b1 + b2)) = (a2 / b2) / ((a1 + a2) / (b1 + b2)) := by
      field_simp [hA_pos.ne', hB_pos.ne', hb2.ne']
    have hmul := mul_nonneg hkl hA_pos.le
    rw [add_mul] at hmul
    have ht1 : (if a1 / (a1 + a2) = 0 then (0 : ℝ) else
        a1 / (a1 + a2) * log2 ((a1 / (a1 + a2)) / (b1 / (b1 + b2)))) * (a1 + a2) =
        (if a1 = 0 then 0 else a1 * log2 (a1 / b1)) -
          a1 * log2 ((a1 + a2) / (b1 + b2)) := by
      by_cases ha1z : a1 = 0
      · simp [ha1z]
      · have hne : a1 / (a1 + a2) ≠ 0 := div_ne_zero ha1z hA_pos.ne'
        have ha1_pos : 0 < a1 := lt_of_le_of_ne ha1 (Ne.symm ha1z)
        simp only [ha1z, hne, ↓reduceIte]
        rw [hdiv1, log2_div_sub (div_pos ha1_pos hb1) (div_pos hA_pos hB_pos)]
        field_simp [hA_pos.ne']
    have ht2 : (if a2 / (a1 + a2) = 0 then (0 : ℝ) else
        a2 / (a1 + a2) * log2 ((a2 / (a1 + a2)) / (b2 / (b1 + b2)))) * (a1 + a2) =
        (if a2 = 0 then 0 else a2 * log2 (a2 / b2)) -
          a2 * log2 ((a1 + a2) / (b1 + b2)) := by
      by_cases ha2z : a2 = 0
      · simp [ha2z]
      · have hne : a2 / (a1 + a2) ≠ 0 := div_ne_zero ha2z hA_pos.ne'
        have ha2_pos : 0 < a2 := lt_of_le_of_ne ha2 (Ne.symm ha2z)
        simp only [ha2z, hne, ↓reduceIte]
        rw [hdiv2, log2_div_sub (div_pos ha2_pos hb2) (div_pos hA_pos hB_pos)]
        field_simp [hA_pos.ne']
    rw [ht1, ht2] at hmul
    linarith

lemma klDiv_convex_joint {α : Type*} [Fintype α]
    {p1 p2 q1 q2 : α → ℝ} (hp1 : ∀ x, 0 ≤ p1 x) (hp2 : ∀ x, 0 ≤ p2 x)
    (hq1 : ∀ x, 0 < q1 x) (hq2 : ∀ x, 0 < q2 x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    klDiv (fun x => t * p1 x + (1 - t) * p2 x) (fun x => t * q1 x + (1 - t) * q2 x) ≤
      t * klDiv p1 q1 + (1 - t) * klDiv p2 q2 := by
  unfold klDiv
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hterm : ∀ x : α,
      (if t * p1 x + (1 - t) * p2 x = 0 then (0 : ℝ) else
        (t * p1 x + (1 - t) * p2 x) *
          log2 ((t * p1 x + (1 - t) * p2 x) / (t * q1 x + (1 - t) * q2 x))) ≤
        t * (if p1 x = 0 then 0 else p1 x * log2 (p1 x / q1 x)) +
          (1 - t) * (if p2 x = 0 then 0 else p2 x * log2 (p2 x / q2 x)) := by
    intro x
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    rcases eq_or_lt_of_le h1t with h1t0 | h1t_pos
    · have ht_eq : t = 1 := by linarith
      subst ht_eq
      simp
    have hls := log_sum_ineq_two (mul_nonneg ht_pos.le (hp1 x)) (mul_nonneg h1t_pos.le (hp2 x))
      (mul_pos ht_pos (hq1 x)) (mul_pos h1t_pos (hq2 x))
    have hl1 : (if t * p1 x = 0 then (0 : ℝ) else t * p1 x * log2 ((t * p1 x) / (t * q1 x))) =
        t * (if p1 x = 0 then 0 else p1 x * log2 (p1 x / q1 x)) := by
      by_cases hpx : p1 x = 0
      · simp [hpx]
      · have hne : t * p1 x ≠ 0 := mul_ne_zero ht_pos.ne' hpx
        simp only [hpx, hne, ↓reduceIte]
        have : (t * p1 x) / (t * q1 x) = p1 x / q1 x := by field_simp [ht_pos.ne']
        rw [this]; ring
    have hl2 : (if (1 - t) * p2 x = 0 then (0 : ℝ) else
        (1 - t) * p2 x * log2 (((1 - t) * p2 x) / ((1 - t) * q2 x))) =
        (1 - t) * (if p2 x = 0 then 0 else p2 x * log2 (p2 x / q2 x)) := by
      by_cases hpx : p2 x = 0
      · simp [hpx]
      · have hne : (1 - t) * p2 x ≠ 0 := mul_ne_zero h1t_pos.ne' hpx
        simp only [hpx, hne, ↓reduceIte]
        have : ((1 - t) * p2 x) / ((1 - t) * q2 x) = p2 x / q2 x := by field_simp [h1t_pos.ne']
        rw [this]; ring
    linarith
  calc
    ∑ x : α, (if t * p1 x + (1 - t) * p2 x = 0 then (0 : ℝ) else
        (t * p1 x + (1 - t) * p2 x) *
          log2 ((t * p1 x + (1 - t) * p2 x) / (t * q1 x + (1 - t) * q2 x)))
        ≤ ∑ x : α, (t * (if p1 x = 0 then 0 else p1 x * log2 (p1 x / q1 x)) +
            (1 - t) * (if p2 x = 0 then 0 else p2 x * log2 (p2 x / q2 x))) :=
          Finset.sum_le_sum (fun x _ => hterm x)
    _ = t * klDiv p1 q1 + (1 - t) * klDiv p2 q2 := by
        unfold klDiv
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma gibbs_channel_identity {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (P : α → ℝ) (y : α → β → ℝ) (π : β → ℝ) (hπ_pos : ∀ j, 0 < π j) (s : ℝ) :
    let Z : α → ℝ := fun u => ∑ j : β, π j * (2 : ℝ) ^ (-s * y u j)
    let W : α → β → ℝ := fun u j => (π j * (2 : ℝ) ^ (-s * y u j)) / Z u
    (∀ u, IsProbDist (W u)) ∧
    ∑ u : α, P u * klDiv (W u) π + s * ∑ u : α, P u * ∑ j : β, W u j * y u j =
      -∑ u : α, P u * log2 (Z u) := by
  intro Z W
  have hZ_pos : ∀ u, 0 < Z u := fun u =>
    Finset.sum_pos (fun j _ => mul_pos (hπ_pos j) (Real.rpow_pos_of_pos (by norm_num) _))
      Finset.univ_nonempty
  have hW_dist : ∀ u, IsProbDist (W u) := fun u => by
    refine ⟨fun j => div_nonneg (mul_nonneg (hπ_pos j).le (Real.rpow_nonneg (by norm_num) _))
      (hZ_pos u).le, ?_⟩
    dsimp [W]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ (hZ_pos u).ne']
  refine ⟨hW_dist, ?_⟩
  have hrow : ∀ u, klDiv (W u) π + s * ∑ j : β, W u j * y u j = -log2 (Z u) := by
    intro u
    unfold klDiv
    have hterm : ∀ j : β,
        (if W u j = 0 then (0 : ℝ) else W u j * log2 (W u j / π j)) =
          W u j * (-s * y u j - log2 (Z u)) := by
      intro j
      have hWj_pos : 0 < W u j :=
        div_pos (mul_pos (hπ_pos j) (Real.rpow_pos_of_pos (by norm_num) _)) (hZ_pos u)
      simp only [hWj_pos.ne', ↓reduceIte]
      have hratio : W u j / π j = (2 : ℝ) ^ (-s * y u j) / Z u := by
        dsimp [W]
        field_simp [(hπ_pos j).ne', (hZ_pos u).ne']
      rw [hratio, log2_div_sub (Real.rpow_pos_of_pos (by norm_num) _) (hZ_pos u), log2_two_rpow]
    calc
      ∑ j : β, (if W u j = 0 then (0 : ℝ) else W u j * log2 (W u j / π j)) +
          s * ∑ j : β, W u j * y u j
          = ∑ j : β, W u j * (-s * y u j - log2 (Z u)) + s * ∑ j : β, W u j * y u j := by
            rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      _ = -s * ∑ j : β, W u j * y u j - (∑ j : β, W u j) * log2 (Z u) +
            s * ∑ j : β, W u j * y u j := by
            have hs1 : ∑ j : β, W u j * (-s * y u j - log2 (Z u)) =
                -s * ∑ j : β, W u j * y u j - (∑ j : β, W u j) * log2 (Z u) := by
              calc
                ∑ j : β, W u j * (-s * y u j - log2 (Z u))
                    = ∑ j : β, ((-s) * (W u j * y u j) - W u j * log2 (Z u)) :=
                      Finset.sum_congr rfl (fun j _ => by ring)
                _ = (∑ j : β, (-s) * (W u j * y u j)) - ∑ j : β, W u j * log2 (Z u) := by
                      rw [Finset.sum_sub_distrib]
                _ = -s * ∑ j : β, W u j * y u j - (∑ j : β, W u j) * log2 (Z u) := by
                      rw [← Finset.mul_sum, ← Finset.sum_mul]
            rw [hs1]
      _ = -log2 (Z u) := by rw [(hW_dist u).2, one_mul]; ring
  calc
    ∑ u : α, P u * klDiv (W u) π + s * ∑ u : α, P u * ∑ j : β, W u j * y u j
        = ∑ u : α, P u * (klDiv (W u) π + s * ∑ j : β, W u j * y u j) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun u _ => by ring)
    _ = ∑ u : α, P u * (-log2 (Z u)) := Finset.sum_congr rfl (fun u _ => by rw [hrow u])
    _ = -∑ u : α, P u * log2 (Z u) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun u _ => by ring)

lemma klDiv_eq_mul_log_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (hq_pos : ∀ x, 0 < q x) :
    klDiv p q = ∑ x : α, (p x * Real.log (p x) - p x * Real.log (q x)) / Real.log 2 := by
  unfold klDiv log2
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hpx : p x = 0
  · simp [hpx]
  · simp only [hpx, ↓reduceIte]
    rw [Real.log_div hpx (hq_pos x).ne']
    ring

lemma exists_channel_R_b (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 < D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y0 : Finset (Word T.X b.1 → ℝ)) (_hY0_ne : Y0.Nonempty) (η_min : ℝ),
      0 < η_min ∧
      (∀ y ∈ Y0, IsUpperVector T b y) ∧
      ∀ (P : Word T.X b.1 → ℝ), IsProbDist P →
        ∃ (W : Word T.X b.1 → Y0 → ℝ) (π : Y0 → ℝ),
          (∀ u, IsProbDist (W u)) ∧ (∀ y, η_min ≤ π y) ∧ ∑ y : Y0, π y = 1 ∧
          (∑ u : Word T.X b.1, P u * klDiv (W u) π ≤ R_b T b D + ε) ∧
          (∑ u : Word T.X b.1, P u * ∑ y : Y0, W u y * y.1 u ≤ (b.1 : ℝ) * (D : ℝ)) := by
  classical
  have hD_pos : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hX1 : (1 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast T.hX
  have hlogX_nn : 0 ≤ log2 (T.X : ℝ) := log2_nonneg hX1
  -- Choose `δ` small enough so that `D' := D - δ / b > 0` and `(b * log2 X / D') * δ ≤ ε / 4`,
  -- and `δ < b * D / 2` (so `spike_upperVector` net points strictly satisfy `< b * D`).
  let D_half : ℝ := (D : ℝ) / 2
  let S_max : ℝ := (b.1 : ℝ) * log2 (T.X : ℝ) / D_half
  let δ : ℝ := min ((b.1 : ℝ) * D_half / 2) ((ε / 4) / (S_max + 1))
  have hD_half_pos : 0 < D_half := half_pos hD_pos
  have hS_max_nn : 0 ≤ S_max := div_nonneg (mul_nonneg hb_pos.le hlogX_nn) hD_half_pos.le
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (by positivity) (by positivity))
  have hδ_le_D : δ ≤ (b.1 : ℝ) * D_half / 2 := min_le_left _ _
  have hδ_le_eps : δ * (S_max + 1) ≤ ε / 4 := by
    have h1 := min_le_right ((b.1 : ℝ) * D_half / 2) ((ε / 4) / (S_max + 1))
    have hpos : 0 < S_max + 1 := by positivity
    exact (le_div_iff₀ hpos).mp h1
  obtain ⟨Y0, hY0_ne, hY0_sub, hY0_net⟩ := exists_finite_upperVector_net T b hδ_pos
  have : Nonempty Y0 := ⟨⟨hY0_ne.choose, hY0_ne.choose_spec⟩⟩
  let η0 : ℝ := min (1 / 4) (1 - (2 : ℝ) ^ (-(ε / 4)))
  have hη0_pos : 0 < η0 := by
    refine lt_min (by norm_num) ?_
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hη0_le_half : η0 ≤ 1 / 2 := le_trans (min_le_left _ _) (by norm_num)
  have h1η0_pos : 0 < 1 - η0 := by linarith
  have hneg_log_η0 : -log2 (1 - η0) ≤ ε / 4 := by
    have hpow_le : (2 : ℝ) ^ (-(ε / 4)) ≤ 1 - η0 := by
      have hmin : η0 ≤ 1 - (2 : ℝ) ^ (-(ε / 4)) := min_le_right _ _
      linarith
    have hlog := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
    rw [log2_two_rpow] at hlog
    linarith
  let η_min : ℝ := η0 / (Fintype.card Y0 : ℝ)
  have hcardY_pos : (0 : ℝ) < (Fintype.card Y0 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hη_min_pos : 0 < η_min := div_pos hη0_pos hcardY_pos
  refine ⟨Y0, hY0_ne, η_min, hη_min_pos, hY0_sub, fun P hP => ?_⟩
  let Chan : Set (Word T.X b.1 → Y0 → ℝ) := { W | ∀ u, IsProbDist (W u) }
  let Δ_pos : Set (Y0 → ℝ) := { π | (∀ y, η_min ≤ π y) ∧ ∑ y : Y0, π y = 1 }
  have hChan_comp : IsCompact Chan := by
    have heq : Chan = Set.pi Set.univ (fun _ : Word T.X b.1 => { p : Y0 → ℝ | IsProbDist p }) := by
      ext W; simp [Chan]
    rw [heq]
    exact isCompact_univ_pi (fun _ => probDistSet_isCompact)
  have hChan_conv : Convex ℝ Chan := by
    intro W1 hW1 W2 hW2 a b' ha hb' hab' u
    refine ⟨fun y => add_nonneg (mul_nonneg ha ((hW1 u).1 y)) (mul_nonneg hb' ((hW2 u).1 y)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hW1 u).2, (hW2 u).2]
    linarith
  have hΔ_comp : IsCompact Δ_pos := by
    have hsub : Δ_pos ⊆ { π : Y0 → ℝ | IsProbDist π } := fun π hπ =>
      ⟨fun y => le_trans hη_min_pos.le (hπ.1 y), hπ.2⟩
    have hc1 : IsClosed { π : Y0 → ℝ | ∀ y : Y0, η_min ≤ π y } := by
      rw [show { π : Y0 → ℝ | ∀ y : Y0, η_min ≤ π y } = ⋂ y, { π | η_min ≤ π y } by ext; simp]
      exact isClosed_iInter (fun y => isClosed_le continuous_const (continuous_apply y))
    have hc2 : IsClosed { π : Y0 → ℝ | ∑ y : Y0, π y = 1 } :=
      isClosed_eq (continuous_finsetSum Finset.univ (fun y _ =>
        continuous_apply y)) continuous_const
    have heq : Δ_pos = { π : Y0 → ℝ | ∀ y : Y0, η_min ≤ π y } ∩
        { π : Y0 → ℝ | ∑ y : Y0, π y = 1 } := by ext π; simp [Δ_pos]
    rw [heq]
    exact IsCompact.of_isClosed_subset probDistSet_isCompact (hc1.inter hc2) hsub
  have hΔ_conv : Convex ℝ Δ_pos := by
    intro p1 hp1 p2 hp2 a b' ha hb' hab'
    refine ⟨fun y => ?_, ?_⟩
    · have hle : a * η_min + b' * η_min ≤ a * p1 y + b' * p2 y :=
        add_le_add (mul_le_mul_of_nonneg_left (hp1.1 y) ha) (mul_le_mul_of_nonneg_left (hp2.1 y)
          hb')
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc η_min = (a + b') * η_min := by rw [hab', one_mul]
        _ = a * η_min + b' * η_min := by ring
        _ ≤ a * p1 y + b' * p2 y := hle
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1.2, hp2.2]
      linarith
  let klSafe : (Y0 → ℝ) → (Y0 → ℝ) → ℝ := fun p q =>
    ∑ y : Y0, (p y * Real.log (p y) - p y * Real.log (max (q y) η_min)) / Real.log 2
  have hklSafe_cont : Continuous (fun z : (Word T.X b.1 → Y0 → ℝ) × (Y0 → ℝ) =>
      ∑ u : Word T.X b.1, P u * klSafe (z.1 u) z.2) := by
    refine continuous_finsetSum Finset.univ (fun u _ => continuous_const.mul ?_)
    refine continuous_finsetSum Finset.univ (fun y _ => Continuous.div_const ?_ _)
    have hp_cont : Continuous (fun z : (Word T.X b.1 → Y0 → ℝ) × (Y0 → ℝ) => z.1 u y) :=
      (continuous_apply y).comp ((continuous_apply u).comp continuous_fst)
    have hq_cont : Continuous (fun z : (Word T.X b.1 → Y0 → ℝ) × (Y0 → ℝ) => max (z.2 y) η_min) :=
      ((continuous_apply y).comp continuous_snd).max continuous_const
    have hq_ne : ∀ z : (Word T.X b.1 → Y0 → ℝ) × (Y0 → ℝ), max (z.2 y) η_min ≠ 0 :=
      fun z => (lt_of_lt_of_le hη_min_pos (le_max_right _ _)).ne'
    exact (Real.continuous_mul_log.comp hp_cont).sub (hp_cont.mul (hq_cont.log hq_ne))
  let Ψ : (Word T.X b.1 → Y0 → ℝ) × (Y0 → ℝ) → (Fin 2 → ℝ) := fun z i =>
    if i = 0 then ∑ u : Word T.X b.1, P u * klSafe (z.1 u) z.2
    else ∑ u : Word T.X b.1, P u * ∑ y : Y0, z.1 u y * y.1 u
  have hΨ_cont : Continuous Ψ := by
    refine continuous_pi (fun i => ?_)
    by_cases hi : i = 0
    · simp only [Ψ, hi, ↓reduceIte]; exact hklSafe_cont
    · simp only [Ψ, hi, ↓reduceIte]
      refine continuous_finsetSum Finset.univ (fun u _ => continuous_const.mul ?_)
      refine continuous_finsetSum Finset.univ (fun y _ => ?_)
      have hp_cont : Continuous (fun z : (Word T.X b.1 → Y0 → ℝ) × (Y0 → ℝ) => z.1 u y) :=
        (continuous_apply y).comp ((continuous_apply u).comp continuous_fst)
      exact hp_cont.mul continuous_const
  have hΨ_eq : ∀ W ∈ Chan, ∀ π ∈ Δ_pos,
      Ψ (W, π) 0 = ∑ u : Word T.X b.1, P u * klDiv (W u) π := by
    intro W _ π hπ
    dsimp [Ψ, klSafe]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    congr 1
    rw [klDiv_eq_mul_log_sub (fun y => lt_of_lt_of_le hη_min_pos (hπ.1 y))]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [max_eq_left (hπ.1 y)]
  have hΨ1_eq : ∀ z, Ψ z 1 = ∑ u : Word T.X b.1, P u * ∑ y : Y0, z.1 u y * y.1 u := fun z => by
    change (if (1 : Fin 2) = 0 then _ else _) = _
    split_ifs with h
    · exact absurd h (by decide)
    · rfl
  let Qcone : Set (Fin 2 → ℝ) := { v | 0 ≤ v 0 ∧ 0 ≤ v 1 }
  have hQ_closed : IsClosed Qcone :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le continuous_const (continuous_apply 1))
  have hQ_conv : Convex ℝ Qcone := fun v1 hv1 v2 hv2 a b' ha hb' _ =>
    ⟨add_nonneg (mul_nonneg ha hv1.1) (mul_nonneg hb' hv2.1),
     add_nonneg (mul_nonneg ha hv1.2) (mul_nonneg hb' hv2.2)⟩
  let Kimg : Set (Fin 2 → ℝ) := Ψ '' (Chan ×ˢ Δ_pos)
  have hKimg_comp : IsCompact Kimg := (hChan_comp.prod hΔ_comp).image hΨ_cont
  let E : Set (Fin 2 → ℝ) := Kimg + Qcone
  have hE_closed : IsClosed E := hQ_closed.add_left_of_isCompact hKimg_comp
  have hE_conv : Convex ℝ E := by
    rintro _ ⟨_, ⟨⟨W1, π1⟩, ⟨hW1, hπ1⟩, rfl⟩, v1, hv1, rfl⟩
        _ ⟨_, ⟨⟨W2, π2⟩, ⟨hW2, hπ2⟩, rfl⟩, v2, hv2, rfl⟩ a b' ha hb' hab'
    let W3 := fun u y => a * W1 u y + b' * W2 u y
    let π3 := fun y => a * π1 y + b' * π2 y
    have hW3 : W3 ∈ Chan := hChan_conv hW1 hW2 ha hb' hab'
    have hπ3 : π3 ∈ Δ_pos := hΔ_conv hπ1 hπ2 ha hb' hab'
    have hb'_eq : b' = 1 - a := by linarith
    have ha1 : a ≤ 1 := by linarith
    have h0_le : Ψ (W3, π3) 0 ≤ a * Ψ (W1, π1) 0 + b' * Ψ (W2, π2) 0 := by
      rw [hΨ_eq W3 hW3 π3 hπ3, hΨ_eq W1 hW1 π1 hπ1, hΨ_eq W2 hW2 π2 hπ2]
      calc
        ∑ u : Word T.X b.1, P u * klDiv (W3 u) π3
            ≤ ∑ u : Word T.X b.1, P u * (a * klDiv (W1 u) π1 + b' * klDiv (W2 u) π2) := by
              refine Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_ (hP.1 u))
              have hcv := klDiv_convex_joint (hW1 u).1 (hW2 u).1
                (fun y => lt_of_lt_of_le hη_min_pos (hπ1.1 y))
                (fun y => lt_of_lt_of_le hη_min_pos (hπ2.1 y)) ha ha1
              have hW3_eq : W3 u = fun y => a * W1 u y + (1 - a) * W2 u y := by
                funext y; simp [W3, hb'_eq]
              have hπ3_eq : π3 = fun y => a * π1 y + (1 - a) * π2 y := by
                funext y; simp [π3, hb'_eq]
              rw [hW3_eq, hπ3_eq, hb'_eq]
              exact hcv
        _ = a * (∑ u : Word T.X b.1, P u * klDiv (W1 u) π1) +
              b' * (∑ u : Word T.X b.1, P u * klDiv (W2 u) π2) := by
            have hl1 : ∀ u, P u * (a * klDiv (W1 u) π1 + b' * klDiv (W2 u) π2) =
                a * (P u * klDiv (W1 u) π1) + b' * (P u * klDiv (W2 u) π2) := fun u => by ring
            rw [Finset.sum_congr rfl (fun u _ => hl1 u), Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
    have h1_eq : Ψ (W3, π3) 1 = a * Ψ (W1, π1) 1 + b' * Ψ (W2, π2) 1 := by
      rw [hΨ1_eq, hΨ1_eq, hΨ1_eq]
      dsimp [W3]
      calc
        ∑ u : Word T.X b.1, P u * ∑ y : Y0, (a * W1 u y + b' * W2 u y) * y.1 u
            = ∑ u : Word T.X b.1, (a * (P u * ∑ y : Y0, W1 u y * y.1 u) +
                b' * (P u * ∑ y : Y0, W2 u y * y.1 u)) := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              have hin : ∑ y : Y0, (a * W1 u y + b' * W2 u y) * y.1 u =
                  a * ∑ y : Y0, W1 u y * y.1 u + b' * ∑ y : Y0, W2 u y * y.1 u := by
                calc
                  ∑ y : Y0, (a * W1 u y + b' * W2 u y) * y.1 u
                      = ∑ y : Y0, (a * (W1 u y * y.1 u) + b' * (W2 u y * y.1 u)) :=
                        Finset.sum_congr rfl (fun y _ => by ring)
                  _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              rw [hin]; ring
        _ = a * ∑ u : Word T.X b.1, P u * ∑ y : Y0, W1 u y * y.1 u +
            b' * ∑ u : Word T.X b.1, P u * ∑ y : Y0, W2 u y * y.1 u := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    let v3 : Fin 2 → ℝ := fun i =>
      if i = 0 then a * Ψ (W1, π1) 0 + b' * Ψ (W2, π2) 0 - Ψ (W3, π3) 0 + (a * v1 0 + b' * v2 0)
      else a * v1 1 + b' * v2 1
    refine ⟨Ψ (W3, π3), ⟨(W3, π3), ⟨hW3, hπ3⟩, rfl⟩, v3, ⟨?_, ?_⟩, ?_⟩
    · dsimp [v3]
      have : 0 ≤ a * v1 0 + b' * v2 0 := add_nonneg (mul_nonneg ha hv1.1) (mul_nonneg hb' hv2.1)
      linarith
    · dsimp [v3]
      exact add_nonneg (mul_nonneg ha hv1.2) (mul_nonneg hb' hv2.2)
    · ext i
      fin_cases i
      · simp [v3]
        ring
      · dsimp [v3]
        rw [h1_eq]
        ring
  let pt : Fin 2 → ℝ := fun i => if i = 0 then R_b T b D + ε else (b.1 : ℝ) * (D : ℝ)
  have hpt1_eq : pt 1 = (b.1 : ℝ) * (D : ℝ) := by
    change (if (1 : Fin 2) = 0 then _ else _) = _
    split_ifs with h
    · exact absurd h (by decide)
    · rfl
  have hpt_mem : pt ∈ E := by
    by_contra hnot
    obtain ⟨f, sep, hpt_lt, hfE⟩ := geometric_hahn_banach_point_closed hE_conv hE_closed hnot
    let c0 : ℝ := f (Pi.single 0 1)
    let c1 : ℝ := f (Pi.single 1 1)
    have hf_apply : ∀ z : Fin 2 → ℝ, f z = c0 * z 0 + c1 * z 1 := fun z => by
      rw [linear_functional_apply f z, Fin.sum_univ_two]
      dsimp [c0, c1]; ring
    let W_unif : Word T.X b.1 → Y0 → ℝ := fun _ _ => 1 / (Fintype.card Y0 : ℝ)
    let π_unif : Y0 → ℝ := fun _ => 1 / (Fintype.card Y0 : ℝ)
    have hW_unif : W_unif ∈ Chan := fun _ => ⟨fun _ => by positivity, by
      dsimp [W_unif]
      rw [Finset.sum_const, Finset.card_attach, ← Fintype.card_coe, nsmul_eq_mul,
        mul_one_div, div_self hcardY_pos.ne']⟩
    have hπ_unif : π_unif ∈ Δ_pos := ⟨fun _ => by
      dsimp [π_unif, η_min]
      exact div_le_div_of_nonneg_right (le_trans hη0_le_half (by norm_num)) hcardY_pos.le, by
      dsimp [π_unif]
      rw [Finset.sum_const, Finset.card_attach, ← Fintype.card_coe, nsmul_eq_mul,
        mul_one_div, div_self hcardY_pos.ne']⟩
    have hc0_nn : 0 ≤ c0 := by
      by_contra hneg
      push Not at hneg
      let M : ℝ := (|sep - f (Ψ (W_unif, π_unif))| + 1) / (-c0)
      have hM_pos : 0 < M := div_pos (by positivity) (neg_pos.mpr hneg)
      have hmem : Ψ (W_unif, π_unif) + (fun i => if i = 0 then M else 0) ∈ E :=
        ⟨_, ⟨(W_unif, π_unif), ⟨hW_unif, hπ_unif⟩, rfl⟩, fun i => if i = 0 then M else 0,
          ⟨hM_pos.le, le_rfl⟩, rfl⟩
      have hlt := hfE _ hmem
      rw [map_add, hf_apply (fun i => if i = 0 then M else 0)] at hlt
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10, mul_zero, add_zero] at hlt
      have hprod : c0 * M = -(|sep - f (Ψ (W_unif, π_unif))| + 1) := by
        dsimp [M]; field_simp [hneg.ne]
      linarith [neg_abs_le (sep - f (Ψ (W_unif, π_unif)))]
    have hc1_nn : 0 ≤ c1 := by
      by_contra hneg
      push Not at hneg
      let M : ℝ := (|sep - f (Ψ (W_unif, π_unif))| + 1) / (-c1)
      have hM_pos : 0 < M := div_pos (by positivity) (neg_pos.mpr hneg)
      have hmem : Ψ (W_unif, π_unif) + (fun i => if i = 1 then M else 0) ∈ E :=
        ⟨_, ⟨(W_unif, π_unif), ⟨hW_unif, hπ_unif⟩, rfl⟩, fun i => if i = 1 then M else 0,
          ⟨le_rfl, hM_pos.le⟩, rfl⟩
      have hlt := hfE _ hmem
      rw [map_add, hf_apply (fun i => if i = 1 then M else 0)] at hlt
      simp only [Fin.isValue, Fin.zero_ne_one, ↓reduceIte, mul_zero, zero_add] at hlt
      have hprod : c1 * M = -(|sep - f (Ψ (W_unif, π_unif))| + 1) := by
        dsimp [M]; field_simp [hneg.ne]
      linarith [neg_abs_le (sep - f (Ψ (W_unif, π_unif)))]
    have hc0_pos : 0 < c0 := by
      rcases eq_or_lt_of_le hc0_nn with hc0z | hc0p
      · exfalso
        have hc1_pos : 0 < c1 := by
          by_contra hc1z
          have hc1_0 : c1 = 0 := le_antisymm (not_lt.mp hc1z) hc1_nn
          have hmem0 : Ψ (W_unif, π_unif) ∈ E := ⟨_, ⟨(W_unif, π_unif), ⟨hW_unif, hπ_unif⟩, rfl⟩,
            0, ⟨le_rfl, le_rfl⟩, by simp⟩
          have h1 := hpt_lt
          have h2 := hfE _ hmem0
          rw [hf_apply] at h1 h2
          rw [← hc0z, hc1_0] at h1 h2
          linarith
        -- Use `spike_upperVector` net points to get a channel `W_spike` with cost `≤ δ < b * D`!
        have hpick : ∀ u : Word T.X b.1, ∃ y : Y0, y.1 u ≤ δ := fun u => by
          obtain ⟨y, hy_mem, hy_net⟩ := hY0_net _ (spike_upperVector T b u)
          refine ⟨⟨y, hy_mem⟩, ?_⟩
          have h0 := hy_net u
          simpa using h0
        choose y_spike hy_spike using hpick
        let W_spike : Word T.X b.1 → Y0 → ℝ := fun u y => if y = y_spike u then 1 else 0
        have hW_spike : W_spike ∈ Chan := fun u =>
          ⟨fun _ => by dsimp [W_spike]; split_ifs <;> norm_num, by
            dsimp [W_spike]
            rw [Finset.sum_eq_single (y_spike u)]
            · simp
            · intro y _ hy
              simp [hy]
            · intro h
              exfalso
              exact h (by simp)⟩
        have hmem_sp : Ψ (W_spike, π_unif) ∈ E :=
          ⟨_, ⟨(W_spike, π_unif), ⟨hW_spike, hπ_unif⟩, rfl⟩, 0, ⟨le_rfl, le_rfl⟩, by simp⟩
        have hsep_sp := hfE _ hmem_sp
        rw [hf_apply] at hpt_lt hsep_sp
        rw [← hc0z, zero_mul, zero_add] at hpt_lt hsep_sp
        have hcost_le : Ψ (W_spike, π_unif) 1 ≤ δ := by
          dsimp [Ψ, W_spike]
          calc
            ∑ u : Word T.X b.1, P u * ∑ y : Y0, (if y = y_spike u then (1 : ℝ) else 0) * y.1 u
                = ∑ u : Word T.X b.1, P u * (y_spike u).1 u := by
                  refine Finset.sum_congr rfl (fun u _ => ?_)
                  simp
            _ ≤ ∑ u : Word T.X b.1, P u * δ :=
                Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hy_spike u) (hP.1 u))
            _ = δ := by rw [← Finset.sum_mul, hP.2, one_mul]
        have hδ_lt_bD : δ < (b.1 : ℝ) * (D : ℝ) := by
          have : D_half < (D : ℝ) := half_lt_self hD_pos
          have : (b.1 : ℝ) * D_half / 2 < (b.1 : ℝ) * (D : ℝ) := by nlinarith
          linarith
        have hlt_pt1 : c1 * Ψ (W_spike, π_unif) 1 < c1 * pt 1 := by
          dsimp [pt]
          exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hcost_le hδ_lt_bD) hc1_pos
        linarith
      · exact hc0p
    -- Let `s := c1 / c0 ≥ 0`.
    let s : ℝ := c1 / c0
    have hs_nn : 0 ≤ s := div_nonneg hc1_nn hc0_pos.le
    obtain ⟨πStar, hπStar, hπStar_bound⟩ :=
      exists_uniform_pi_on_Y0 T b hs_nn hδ_pos Y0 hY0_ne hY0_sub hY0_net
    let πMix : Y0 → ℝ := fun y => (1 - η0) * πStar y + η0 * π_unif y
    have hπMix : πMix ∈ Δ_pos := by
      refine ⟨fun y => ?_, ?_⟩
      · have h1 : 0 ≤ (1 - η0) * πStar y := mul_nonneg h1η0_pos.le (hπStar.1 y)
        have h2 : η_min ≤ η0 * π_unif y := by
          dsimp [η_min, π_unif]
          rw [mul_one_div]
        linarith
      · dsimp [πMix]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        change (1 - η0) * (∑ y : Y0, πStar y) + η0 * (∑ y : Y0, π_unif y) = 1
        rw [hπStar.2, hπ_unif.2]
        ring
    let Z : Word T.X b.1 → ℝ := fun u => ∑ y : Y0, πMix y * (2 : ℝ) ^ (-s * y.1 u)
    let W_gibbs : Word T.X b.1 → Y0 → ℝ := fun u y => (πMix y * (2 : ℝ) ^ (-s * y.1 u)) / Z u
    have hgibbs := gibbs_channel_identity P (fun u (y : Y0) => y.1 u) πMix
      (fun y => lt_of_lt_of_le hη_min_pos (hπMix.1 y)) s
    have hW_gibbs : W_gibbs ∈ Chan := hgibbs.1
    have hZ_lb : ∀ u, (1 - η0) * (2 : ℝ) ^ (-s * δ) * V_b T b s ≤ Z u := fun u => by
      have hterm : ∀ y : Y0, (1 - η0) * (πStar y * (2 : ℝ) ^ (-s * y.1 u)) ≤
          πMix y * (2 : ℝ) ^ (-s * y.1 u) := fun y => by
        dsimp [πMix]
        have h0' : 0 ≤ η0 * π_unif y * (2 : ℝ) ^ (-s * y.1 u) := by
          have : 0 ≤ π_unif y := by dsimp [π_unif]; positivity
          exact mul_nonneg (mul_nonneg hη0_pos.le this) (Real.rpow_nonneg (by norm_num) _)
        linarith [show πMix y * (2 : ℝ) ^ (-s * y.1 u) =
          (1 - η0) * (πStar y * (2 : ℝ) ^ (-s * y.1 u)) +
            η0 * π_unif y * (2 : ℝ) ^ (-s * y.1 u) by dsimp [πMix]; ring]
      calc
        (1 - η0) * (2 : ℝ) ^ (-s * δ) * V_b T b s
            ≤ (1 - η0) * ∑ y : Y0, πStar y * (2 : ℝ) ^ (-s * y.1 u) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (hπStar_bound u) h1η0_pos.le
        _ = ∑ y : Y0, (1 - η0) * (πStar y * (2 : ℝ) ^ (-s * y.1 u)) := Finset.mul_sum _ _ _
        _ ≤ ∑ y : Y0, πMix y * (2 : ℝ) ^ (-s * y.1 u) := Finset.sum_le_sum (fun y _ => hterm y)
    have hlog_Z : ∀ u, -log2 (Z u) ≤ C_b T b s + s * δ + (-log2 (1 - η0)) := fun u => by
      have hpos_lb : 0 < (1 - η0) * (2 : ℝ) ^ (-s * δ) * V_b T b s :=
        mul_pos (mul_pos h1η0_pos (Real.rpow_pos_of_pos (by norm_num) _)) (V_b_pos T b hs_nn)
      have hlog := log2_le_log2 hpos_lb (hZ_lb u)
      rw [log2_mul_add (mul_pos h1η0_pos (Real.rpow_pos_of_pos (by norm_num) _))
        (V_b_pos T b hs_nn),
        log2_mul_add h1η0_pos (Real.rpow_pos_of_pos (by norm_num) _), log2_two_rpow] at hlog
      unfold C_b
      linarith
    have hsum_gibbs : ∑ u : Word T.X b.1, P u * klDiv (W_gibbs u) πMix +
        s * ∑ u : Word T.X b.1, P u * ∑ y : Y0, W_gibbs u y * y.1 u ≤
        C_b T b s + s * δ + (-log2 (1 - η0)) := by
      rw [hgibbs.2]
      calc
        -∑ u : Word T.X b.1, P u * log2 (Z u)
            = ∑ u : Word T.X b.1, P u * (-log2 (Z u)) := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl (fun u _ => by ring)
        _ ≤ ∑ u : Word T.X b.1, P u * (C_b T b s + s * δ + (-log2 (1 - η0))) :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hlog_Z u) (hP.1 u))
        _ = C_b T b s + s * δ + (-log2 (1 - η0)) := by
            rw [← Finset.sum_mul, hP.2, one_mul]
    have hmem_g : Ψ (W_gibbs, πMix) ∈ E :=
      ⟨_, ⟨(W_gibbs, πMix), ⟨hW_gibbs, hπMix⟩, rfl⟩, 0, ⟨le_rfl, le_rfl⟩, by simp⟩
    have hsep_g := hfE _ hmem_g
    rw [hf_apply] at hpt_lt hsep_g
    have hdiv_c0 : Ψ (W_gibbs, πMix) 0 + s * Ψ (W_gibbs, πMix) 1 >
        pt 0 + s * pt 1 := by
      have h1 : c0 * (pt 0 + s * pt 1) < c0 * (Ψ (W_gibbs, πMix) 0 + s * Ψ (W_gibbs, πMix) 1) := by
        have hl : c0 * (pt 0 + s * pt 1) = c0 * pt 0 + c1 * pt 1 := by
          dsimp [s]; field_simp [hc0_pos.ne']
        have hr : c0 * (Ψ (W_gibbs, πMix) 0 + s * Ψ (W_gibbs, πMix) 1) =
            c0 * Ψ (W_gibbs, πMix) 0 + c1 * Ψ (W_gibbs, πMix) 1 := by
          dsimp [s]; field_simp [hc0_pos.ne']
        linarith
      exact lt_of_mul_lt_mul_left h1 hc0_pos.le
    rw [hΨ_eq W_gibbs hW_gibbs πMix hπMix] at hdiv_c0
    have hpt_val : pt 0 + s * pt 1 = R_b T b D + ε + s * (b.1 : ℝ) * (D : ℝ) := by
      dsimp [pt]
      ring
    -- Split by `s ≤ S_max` or `s > S_max`:
    by_cases hs_cut : s ≤ S_max
    · have hC_le_R : C_b T b s - s * (b.1 : ℝ) * (D : ℝ) ≤ R_b T b D :=
        le_csSup (R_b_set_bddAbove T b hD.le) ⟨s, hs_nn, rfl⟩
      have hsδ : s * δ ≤ ε / 4 := by
        calc
          s * δ ≤ S_max * δ := mul_le_mul_of_nonneg_right hs_cut hδ_pos.le
          _ ≤ (S_max + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
          _ = δ * (S_max + 1) := mul_comm _ _
          _ ≤ ε / 4 := hδ_le_eps
      have hLHS_le : ∑ u : Word T.X b.1, P u * klDiv (W_gibbs u) πMix +
          s * ∑ u : Word T.X b.1, P u * ∑ y : Y0, W_gibbs u y * y.1 u ≤
          R_b T b D + s * (b.1 : ℝ) * (D : ℝ) + ε / 2 := by
        linarith [hsum_gibbs, hC_le_R, hsδ, hneg_log_η0]
      rw [hΨ1_eq] at hdiv_c0
      linarith
    · push Not at hs_cut
      have hC_le_log : C_b T b s ≤ (b.1 : ℝ) * log2 (T.X : ℝ) := C_b_le T b hs_nn
      have hsub_pos : δ ≤ (b.1 : ℝ) * D_half := by linarith
      have hs_diff : (b.1 : ℝ) * log2 (T.X : ℝ) < s * ((b.1 : ℝ) * (D : ℝ) - δ) := by
        have h2D : 2 * ((b.1 : ℝ) * D_half) = (b.1 : ℝ) * (D : ℝ) := by dsimp [D_half]; ring
        have hbd_ge : (b.1 : ℝ) * D_half ≤ (b.1 : ℝ) * (D : ℝ) - δ := by linarith
        have hS_prod : (b.1 : ℝ) * log2 (T.X : ℝ) = S_max * ((b.1 : ℝ) * D_half) / (b.1 : ℝ) := by
          dsimp [S_max]; field_simp [hb_pos.ne', hD_half_pos.ne']
        have h1 : (b.1 : ℝ) * log2 (T.X : ℝ) = S_max * D_half := by
          dsimp [S_max]; field_simp [hD_half_pos.ne']
        have h2 : (b.1 : ℝ) * D_half ≤ (b.1 : ℝ) * (D : ℝ) - δ := hbd_ge
        have hb1 : (1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast b.2
        have h3 : S_max * D_half ≤ S_max * ((b.1 : ℝ) * D_half) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hD_half_pos.le hb1) hS_max_nn
        have h4 : S_max * ((b.1 : ℝ) * D_half) < s * ((b.1 : ℝ) * D_half) :=
          mul_lt_mul_of_pos_right hs_cut (mul_pos hb_pos hD_half_pos)
        have h5 : s * ((b.1 : ℝ) * D_half) ≤ s * ((b.1 : ℝ) * (D : ℝ) - δ) :=
          mul_le_mul_of_nonneg_left h2 hs_nn
        linarith
      have hLHS_le : ∑ u : Word T.X b.1, P u * klDiv (W_gibbs u) πMix +
          s * ∑ u : Word T.X b.1, P u * ∑ y : Y0, W_gibbs u y * y.1 u <
          s * (b.1 : ℝ) * (D : ℝ) + ε / 4 := by
        linarith [hsum_gibbs, hC_le_log, hs_diff, hneg_log_η0]
      have hR_nn : 0 ≤ R_b T b D := R_b_nonneg T b D hD.le
      rw [hΨ1_eq] at hdiv_c0
      linarith
  rcases hpt_mem with ⟨_, ⟨⟨W, π⟩, ⟨hW, hπ⟩, rfl⟩, v, hv, hvpt⟩
  refine ⟨W, π, hW, hπ.1, hπ.2, ?_, ?_⟩
  · have heq : Ψ (W, π) 0 + v 0 = pt 0 := congrFun hvpt 0
    rw [hΨ_eq W hW π hπ] at heq
    have hpt0 : pt 0 = R_b T b D + ε := by simp [pt]
    have hv0 : 0 ≤ v 0 := hv.1
    linarith
  · have heq : Ψ (W, π) 1 + v 1 = pt 1 := congrFun hvpt 1
    rw [hΨ1_eq, hpt1_eq] at heq
    have hv1 : 0 ≤ v 1 := hv.2
    linarith

lemma greedy_subset_rounding {β : Type*} [Fintype β] :
    ∀ (d : ℕ) (r : β → ℝ) (c : β → ℝ),
      (∀ y, 0 ≤ r y) → (∀ y, r y ≤ 1) → ∑ y : β, r y = (d : ℝ) →
      ∃ S : Finset β, S.card = d ∧ (∀ y ∈ S, 0 < r y) ∧
        ∑ y ∈ S, c y ≤ ∑ y : β, r y * c y := by
  classical
  intro d
  induction d with
  | zero =>
    intro r c hr0 _ hr_sum
    have hr_z : ∀ y, r y = 0 := fun y =>
      le_antisymm (le_trans (Finset.single_le_sum (fun y' _ => hr0 y') (Finset.mem_univ y))
        (by simpa using hr_sum.le)) (hr0 y)
    refine ⟨∅, rfl, fun y hy => False.elim (Finset.notMem_empty y hy), ?_⟩
    simp [hr_z]
  | succ d ih =>
    intro r c hr0 hr1 hr_sum
    let pos : Finset β := Finset.univ.filter (fun y => 0 < r y)
    have hpos_ne : pos.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : ∀ y, r y = 0 := fun y => by
        have hnot : ¬ (0 < r y) := fun h => by
          have : y ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩
          rw [hne] at this
          exact Finset.notMem_empty y this
        linarith [hr0 y]
      have hsum0 : ∑ y : β, r y = 0 := Finset.sum_eq_zero (fun y _ => h0 y)
      have hd1 : (0 : ℝ) < (d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos d)
      linarith
    obtain ⟨yStar, hyStar_mem, hyStar_min⟩ := Finset.exists_min_image pos c hpos_ne
    have hyStar_pos : 0 < r yStar := (Finset.mem_filter.mp hyStar_mem).2
    let δ : ℝ := 1 - r yStar
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr (hr1 yStar)
    let denom : ℝ := ∑ y ∈ Finset.univ.erase yStar, r y
    have hdenom_eq : denom = (d : ℝ) + δ := by
      have hsplit := Finset.add_sum_erase Finset.univ r (Finset.mem_univ yStar)
      dsimp [denom, δ]
      have hc : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
      linarith
    let r' : β → ℝ := fun y =>
      if y = yStar then 0
      else if δ = 0 then r y
      else r y - δ * r y / denom
    have hr'0 : ∀ y, 0 ≤ r' y := by
      intro y
      dsimp [r']
      by_cases hy : y = yStar
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        by_cases hδz : δ = 0
        · simp [hδz, hr0 y]
        · have hδp : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
          have hdenom_pos : 0 < denom := by
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            linarith
          have hδ_le_denom : δ ≤ denom := by
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            linarith
          have hmul_le : δ * r y ≤ denom * r y := mul_le_mul_of_nonneg_right hδ_le_denom (hr0 y)
          have hdiv_le : δ * r y / denom ≤ r y := by
            rw [div_le_iff₀ hdenom_pos]
            linarith
          simp only [hδz, ↓reduceIte]
          linarith
    have hr'1 : ∀ y, r' y ≤ 1 := by
      intro y
      dsimp [r']
      by_cases hy : y = yStar
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        by_cases hδz : δ = 0
        · simp [hδz, hr1 y]
        · have hδp : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
          have hdenom_pos : 0 < denom := by
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            linarith
          have ht_nn : 0 ≤ δ * r y / denom := div_nonneg (mul_nonneg hδp.le (hr0 y)) hdenom_pos.le
          simp only [hδz, ↓reduceIte]
          linarith [hr1 y]
    have hr'_le_r : ∀ y, r' y ≤ r y := by
      intro y
      dsimp [r']
      by_cases hy : y = yStar
      · simp only [hy, ↓reduceIte]; exact hr0 yStar
      · simp only [hy, ↓reduceIte]
        by_cases hδz : δ = 0
        · simp [hδz]
        · have hδp : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
          have hdenom_pos : 0 < denom := by
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
            linarith
          have ht_nn : 0 ≤ δ * r y / denom := div_nonneg (mul_nonneg hδp.le (hr0 y)) hdenom_pos.le
          simp only [hδz, ↓reduceIte]
          linarith
    have hr'_sum : ∑ y : β, r' y = (d : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ r' (Finset.mem_univ yStar)]
      have h0 : r' yStar = 0 := by simp [r']
      rw [h0, zero_add]
      by_cases hδz : δ = 0
      · have hsum_erase : ∑ y ∈ Finset.univ.erase yStar, r' y = denom :=
          Finset.sum_congr rfl (fun y hy => by
            dsimp [r']
            simp [(Finset.mem_erase.mp hy).1, hδz])
        linarith
      · have hδp : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
        have hdenom_pos : 0 < denom := by
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          linarith
        calc
          ∑ y ∈ Finset.univ.erase yStar, r' y
              = ∑ y ∈ Finset.univ.erase yStar, (r y - δ * r y / denom) :=
                Finset.sum_congr rfl (fun y hy => by
                  dsimp [r']; simp [(Finset.mem_erase.mp hy).1, hδz])
          _ = (∑ y ∈ Finset.univ.erase yStar, r y) -
                ∑ y ∈ Finset.univ.erase yStar, δ * r y / denom := by
                  rw [Finset.sum_sub_distrib]
          _ = denom - δ * denom / denom := by
                congr 1
                simp_rw [div_eq_mul_inv]
                rw [← Finset.sum_mul, ← Finset.mul_sum, ← div_eq_mul_inv]
          _ = denom - δ := by
                congr 1
                field_simp [hdenom_pos.ne']
          _ = (d : ℝ) := by linarith
    have hcost_diff : c yStar + ∑ y : β, r' y * c y ≤ ∑ y : β, r y * c y := by
      rw [← Finset.add_sum_erase Finset.univ (fun y => r' y * c y) (Finset.mem_univ yStar),
        ← Finset.add_sum_erase Finset.univ (fun y => r y * c y) (Finset.mem_univ yStar)]
      have h0 : r' yStar * c yStar = 0 := by simp [r']
      rw [h0, zero_add]
      by_cases hδz : δ = 0
      · have hr_yStar : r yStar = 1 := by linarith [show δ = 1 - r yStar from rfl]
        have hsum_eq : ∑ y ∈ Finset.univ.erase yStar, r' y * c y =
            ∑ y ∈ Finset.univ.erase yStar, r y * c y :=
          Finset.sum_congr rfl (fun y hy => by
            dsimp [r']; simp [(Finset.mem_erase.mp hy).1, hδz])
        rw [hsum_eq, hr_yStar, one_mul]
      · have hδp : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
        have hdenom_pos : 0 < denom := by
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          linarith
        have hterm_le : ∑ y ∈ Finset.univ.erase yStar, (δ * r y / denom) * c yStar ≤
            ∑ y ∈ Finset.univ.erase yStar, (δ * r y / denom) * c y := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          by_cases hry : r y = 0
          · simp [hry]
          · have hry_pos : 0 < r y := lt_of_le_of_ne (hr0 y) (Ne.symm hry)
            have hy_pos : y ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hry_pos⟩
            have hc_le : c yStar ≤ c y := hyStar_min y hy_pos
            have hcoeff_nn : 0 ≤ δ * r y / denom :=
              div_nonneg (mul_nonneg hδp.le (hr0 y)) hdenom_pos.le
            exact mul_le_mul_of_nonneg_left hc_le hcoeff_nn
        have hsum_left : ∑ y ∈ Finset.univ.erase yStar, (δ * r y / denom) * c yStar = δ * c yStar :=
          by
          rw [← Finset.sum_mul]
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← div_eq_mul_inv]
          change δ * denom / denom * c yStar = δ * c yStar
          have hdiv : δ * denom / denom = δ := by field_simp [hdenom_pos.ne']
          rw [hdiv]
        have hsum_r' : ∑ y ∈ Finset.univ.erase yStar, r' y * c y =
            ∑ y ∈ Finset.univ.erase yStar, r y * c y -
              ∑ y ∈ Finset.univ.erase yStar, (δ * r y / denom) * c y := by
          calc
            ∑ y ∈ Finset.univ.erase yStar, r' y * c y
                = ∑ y ∈ Finset.univ.erase yStar, (r y * c y - (δ * r y / denom) * c y) :=
                  Finset.sum_congr rfl (fun y hy => by
                    dsimp [r']
                    simp only [(Finset.mem_erase.mp hy).1, ↓reduceIte, hδz]
                    ring)
            _ = _ := by rw [Finset.sum_sub_distrib]
        rw [hsum_r']
        dsimp [δ] at hsum_left
        linarith
    obtain ⟨S', hS'_card, hS'_pos, hS'_cost⟩ := ih r' c hr'0 hr'1 hr'_sum
    have hyStar_not_S' : yStar ∉ S' := fun h => by
      have := hS'_pos yStar h
      simp [r'] at this
    refine ⟨insert yStar S', by rw [Finset.card_insert_of_notMem hyStar_not_S', hS'_card],
      fun y hy => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hyStar_pos
      · exact lt_of_lt_of_le (hS'_pos y hy') (hr'_le_r y)
    · rw [Finset.sum_insert hyStar_not_S']
      linarith

lemma mul_log_abs_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |x * Real.log x - y * Real.log y| ≤ 3 * Real.sqrt |x - y| := by
  have hsingle : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → |z * Real.log z| ≤ 2 * Real.sqrt z := by
    intro z hz0 hz1
    rcases eq_or_lt_of_le hz0 with rfl | hz_pos
    · simp
    · have hlog_neg : z * Real.log z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hz0 (Real.log_nonpos hz0 hz1)
      rw [abs_of_nonpos hlog_neg]
      have hsq_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
      have hinv_pos : 0 < 1 / Real.sqrt z := div_pos zero_lt_one hsq_pos
      have hlog_inv : Real.log (1 / Real.sqrt z) ≤ 1 / Real.sqrt z - 1 :=
        Real.log_le_sub_one_of_pos hinv_pos
      have hlog_z : -Real.log z = 2 * Real.log (1 / Real.sqrt z) := by
        rw [one_div, Real.log_inv]
        have hsq : z = (Real.sqrt z) ^ 2 := (Real.sq_sqrt hz0).symm
        conv_lhs => rw [hsq, Real.log_pow]
        ring
      have hbound : -Real.log z ≤ 2 / Real.sqrt z := by
        have hmul2 : 2 * (1 / Real.sqrt z - 1) = 2 / Real.sqrt z - 2 := by ring
        rw [hlog_z]
        linarith [hlog_inv, hmul2]
      calc
        -(z * Real.log z) = z * (-Real.log z) := by ring
        _ ≤ z * (2 / Real.sqrt z) := mul_le_mul_of_nonneg_left hbound hz0
        _ = 2 * Real.sqrt z := by
            have hsq : z = Real.sqrt z * Real.sqrt z := (Real.mul_self_sqrt hz0).symm
            conv_lhs => lhs; rw [hsq]
            field [hsq_pos.ne']
  have hordered : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      |v * Real.log v - u * Real.log u| ≤ 3 * Real.sqrt (v - u) := by
    intro u v hu0 huv hv1
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · simp only [zero_mul, sub_zero]
      exact le_trans (hsingle v (le_trans hu0 huv) hv1) (by
        have : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
        linarith)
    · have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
      have hdiff_nn : 0 ≤ v - u := sub_nonneg.mpr huv
      have hdiff_le_1 : v - u ≤ 1 := by linarith
      have h1 : |u * (Real.log v - Real.log u)| ≤ Real.sqrt (v - u) := by
        have hlog_ge : 0 ≤ Real.log v - Real.log u := sub_nonneg.mpr (Real.log_le_log hu_pos huv)
        rw [abs_of_nonneg (mul_nonneg hu_pos.le hlog_ge), ← Real.log_div hv_pos.ne' hu_pos.ne']
        have hdiv_le : Real.log (v / u) ≤ v / u - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
        have hmul : u * Real.log (v / u) ≤ v - u := by
          calc
            u * Real.log (v / u) ≤ u * (v / u - 1) := mul_le_mul_of_nonneg_left hdiv_le hu_pos.le
            _ = v - u := by field [hu_pos.ne']
        have hrt : v - u ≤ Real.sqrt (v - u) := by
          have hsq : Real.sqrt (v - u) ≤ 1 := Real.sqrt_le_one.mpr hdiff_le_1
          have heq : v - u = Real.sqrt (v - u) * Real.sqrt (v - u) :=
            (Real.mul_self_sqrt hdiff_nn).symm
          calc
            v - u = Real.sqrt (v - u) * Real.sqrt (v - u) := heq
            _ ≤ Real.sqrt (v - u) * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
            _ = Real.sqrt (v - u) := mul_one _
        exact le_trans hmul hrt
      have h2 : |(v - u) * Real.log v| ≤ 2 * Real.sqrt (v - u) := by
        have hlog_np : Real.log v ≤ 0 := Real.log_nonpos hv_pos.le hv1
        rw [abs_mul, abs_of_nonneg hdiff_nn, abs_of_nonpos hlog_np]
        have hsq_le : Real.sqrt (v - u) ≤ Real.sqrt v := Real.sqrt_le_sqrt (by linarith)
        have hsplit : (v - u) * (-Real.log v) =
            Real.sqrt (v - u) * (Real.sqrt (v - u) * (-Real.log v)) := by
          rw [← mul_assoc, Real.mul_self_sqrt hdiff_nn]
        rw [hsplit, mul_comm (2 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have hrt_log : Real.sqrt (v - u) * (-Real.log v) ≤ Real.sqrt v * (-Real.log v) :=
          mul_le_mul_of_nonneg_right hsq_le (neg_nonneg.mpr hlog_np)
        have hsqv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
        have hlog_v : -Real.log v = 2 * Real.log (1 / Real.sqrt v) := by
          rw [one_div, Real.log_inv]
          have hsq : v = (Real.sqrt v) ^ 2 := (Real.sq_sqrt hv_pos.le).symm
          conv_lhs => rw [hsq, Real.log_pow]
          ring
        have hle2 : Real.sqrt v * (-Real.log v) ≤ 2 := by
          rw [hlog_v]
          have hinv : Real.log (1 / Real.sqrt v) ≤ 1 / Real.sqrt v - 1 :=
            Real.log_le_sub_one_of_pos (div_pos zero_lt_one hsqv_pos)
          have hmul2 : Real.sqrt v * (2 * Real.log (1 / Real.sqrt v)) ≤
              Real.sqrt v * (2 * (1 / Real.sqrt v - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hsqv_pos.le
          have hring : Real.sqrt v * (2 * (1 / Real.sqrt v - 1)) = 2 - 2 * Real.sqrt v := by
            field [hsqv_pos.ne']
          linarith [Real.sqrt_nonneg v]
        exact le_trans hrt_log hle2
      have hdecomp : v * Real.log v - u * Real.log u =
          (v - u) * Real.log v + u * (Real.log v - Real.log u) := by ring
      rw [hdecomp]
      exact le_trans (abs_add_le _ _) (by linarith)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (x * Real.log x), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hordered x y hx0 hxy hy1
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hordered y x hy0 hyx hx1

def blockWordEquiv (X k b : ℕ) (_hb : 0 < b) : (Fin k → Word X b) ≃ Word X (k * b) :=
  (Equiv.curry (Fin k) (Fin b) (Fin X)).symm.trans
    (Equiv.piCongrLeft (fun _ => Fin X) finProdFinEquiv)

lemma blockWordEquiv_apply {X k b : ℕ} (hb : 0 < b) (w : Fin k → Word X b)
    (r : Fin k) (j : Fin b) :
    blockWordEquiv X k b hb w (finProdFinEquiv (r, j)) = w r j := by
  simp [blockWordEquiv]

private lemma block_single_type_cover (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 < D)
    (ε : ℝ) (hε : 0 < ε) (Y0 : Finset (Word T.X b.1 → ℝ)) [Nonempty Y0]
    (η_min : ℝ) (hη_min_pos : 0 < η_min)
    (hY0_sub : ∀ y ∈ Y0, IsUpperVector T b y)
    (hY0_chan : ∀ (P : Word T.X b.1 → ℝ), IsProbDist P →
      ∃ (W : Word T.X b.1 → Y0 → ℝ) (π : Y0 → ℝ),
        (∀ u, IsProbDist (W u)) ∧ (∀ y, η_min ≤ π y) ∧ ∑ y : Y0, π y = 1 ∧
        (∑ u : Word T.X b.1, P u * klDiv (W u) π ≤ R_b T b D + ε * (b.1 : ℝ) / 4) ∧
        (∑ u : Word T.X b.1, P u * ∑ y : Y0, W u y * y.1 u ≤ (b.1 : ℝ) * (D : ℝ)))
    (C_pi : ℝ) (hC_pi : C_pi = -log2 η_min) (hC_pi_nn : 0 ≤ C_pi)
    (decJ_y : Y0 → JDecoder T b.1)
    (hdecJ_y : ∀ (y : Y0) u q,
      (∑ i : Fin b.1, ∑ a : Fin T.A, (decJ_y y q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ y.1 u)
    (hdecL_of_y : b = 1 → ∀ y : Y0, ∃ dec : Fin T.Q → Simplex T.A T.hA, ∀ x q,
      (∑ a : Fin T.A, (dec q).probs a * (T.c x q a : ℝ)) ≤ y.1 (fun _ => x))
    (k : ℕ) (hk : 0 < k) (c : Word T.X b.1 → ℕ)
    (hcsum : ∑ u : Word T.X b.1, c u = k) :
    let mU : ℕ := Fintype.card (Word T.X b.1)
    let mY : ℕ := Fintype.card Y0
    let U_c : Finset (Fin k → Word T.X b.1) :=
      Finset.univ.filter (fun w => ∀ u, (Finset.univ.filter (fun r => w r = u)).card = c u)
    ∃ (K_c : ℕ) (cov : Fin K_c → Finset (Fin k → Word T.X b.1)),
      1 ≤ K_c ∧
      (∀ w ∈ U_c, ∃ j, w ∈ cov j) ∧
      (∀ j, ∃ dec : JDecoder T (k * b.1), IsJFeasible T ⟨k * b.1, mul_pos hk b.2⟩ D
        (Finset.image (blockWordEquiv T.X k b.1 b.2) (cov j)) dec) ∧
      (b = 1 → ∀ j, ∃ dec : LDecoder T (k * b.1), IsLFeasible T ⟨k * b.1, mul_pos hk b.2⟩ D
        (Finset.image (blockWordEquiv T.X k b.1 b.2) (cov j)) dec) ∧
      (K_c : ℝ) ≤ (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) *
        ((k + 1 : ℝ) ^ (mU * mY)) *
        (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 4 +
          ((mU * mY : ℝ) * (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ))))) + 1 := by
    classical
    have hX1 : (1 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast T.hX
    intro mU mY U_c
    let P : Word T.X b.1 → ℝ := fun u => (c u : ℝ) / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hP : IsProbDist P := ⟨fun u => div_nonneg (Nat.cast_nonneg _) hk_pos.le, by
      dsimp [P]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hcsum, mul_inv_cancel₀ hk_pos.ne']⟩
    obtain ⟨W, π, hW, hπ_lb, hπ_sum, hKL_le, hcost_le⟩ := hY0_chan P hP
    have hπ_pos : ∀ y, 0 < π y := fun y => lt_of_lt_of_le hη_min_pos (hπ_lb y)
    have hrow_round : ∀ u : Word T.X b.1, ∃ nRow : Y0 → ℕ,
        ∑ y : Y0, nRow y = c u ∧
        (∀ y, |(nRow y : ℝ) - (c u : ℝ) * W u y| ≤ 1) ∧
        ∑ y : Y0, (nRow y : ℝ) * y.1 u ≤ (c u : ℝ) * ∑ y : Y0, W u y * y.1 u := by
      intro u
      let f : Y0 → ℕ := fun y => Nat.floor ((c u : ℝ) * W u y)
      have hf_le : ∀ y, (f y : ℝ) ≤ (c u : ℝ) * W u y := fun y =>
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ((hW u).1 y))
      have hf_lt : ∀ y, (c u : ℝ) * W u y < (f y : ℝ) + 1 := fun y => Nat.lt_floor_add_one _
      let rem : Y0 → ℝ := fun y => (c u : ℝ) * W u y - (f y : ℝ)
      have hrem0 : ∀ y, 0 ≤ rem y := fun y => sub_nonneg.mpr (hf_le y)
      have hrem1 : ∀ y, rem y ≤ 1 := fun y => by dsimp [rem]; linarith [hf_lt y]
      have hsum_f_le : ∑ y : Y0, f y ≤ c u := by
        have hleR : ∑ y : Y0, (f y : ℝ) ≤ (c u : ℝ) := by
          calc
            ∑ y : Y0, (f y : ℝ) ≤ ∑ y : Y0, (c u : ℝ) * W u y :=
                Finset.sum_le_sum (fun y _ => hf_le y)
            _ = (c u : ℝ) := by rw [← Finset.mul_sum, (hW u).2, mul_one]
        exact_mod_cast hleR
      let defU : ℕ := c u - ∑ y : Y0, f y
      have hrem_sum : ∑ y : Y0, rem y = (defU : ℝ) := by
        have hWsum : ∑ y : Y0, W u y = 1 := (hW u).2
        calc ∑ y : Y0, rem y
            = (∑ y : Y0, (c u : ℝ) * W u y) - ∑ y : Y0, (f y : ℝ) := by
              dsimp [rem]
              exact Finset.sum_sub_distrib (f := fun y => (c u : ℝ) * W u y)
                (g := fun y => (f y : ℝ))
          _ = (c u : ℝ) * (∑ y : Y0, W u y) - ((∑ y : Y0, f y : ℕ) : ℝ) := by
              rw [← Finset.mul_sum, Nat.cast_sum]
          _ = (c u : ℝ) - ((∑ y : Y0, f y : ℕ) : ℝ) := by rw [hWsum, mul_one]
          _ = (defU : ℝ) := (Nat.cast_sub hsum_f_le).symm
      obtain ⟨S, hS_card, hS_pos, hS_cost⟩ :=
        greedy_subset_rounding defU rem (fun y => y.1 u) hrem0 hrem1 hrem_sum
      let nRow : Y0 → ℕ := fun y => f y + if y ∈ S then 1 else 0
      refine ⟨nRow, ?_, fun y => ?_, ?_⟩
      · calc
          ∑ y : Y0, nRow y = ∑ y : Y0, f y + ∑ y : Y0, (if y ∈ S then 1 else 0) :=
              Finset.sum_add_distrib
          _ = ∑ y : Y0, f y + S.card := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ y : Y0, f y + defU := by rw [hS_card]
          _ = c u := Nat.add_sub_cancel' hsum_f_le
      · rw [abs_le]
        by_cases hy : y ∈ S
        · have hry : 0 < rem y := hS_pos y hy
          dsimp [nRow, rem] at hry ⊢
          simp only [hy, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          constructor <;> linarith [hf_le y, hf_lt y]
        · dsimp [nRow]
          simp only [hy, ↓reduceIte, add_zero]
          constructor <;> linarith [hf_le y, hf_lt y]
      · calc
          ∑ y : Y0, (nRow y : ℝ) * y.1 u
              = ∑ y : Y0, (f y : ℝ) * y.1 u + ∑ y ∈ S, y.1 u := by
                have h1 : ∑ y : Y0, (nRow y : ℝ) * y.1 u =
                    ∑ y : Y0, ((f y : ℝ) * y.1 u + (if y ∈ S then y.1 u else 0)) := by
                  refine Finset.sum_congr rfl (fun y _ => ?_)
                  dsimp [nRow]
                  (by_cases hy : y ∈ S <;> simp [hy]); ring
                rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter]
                congr 1; congr 1; ext y; simp
          _ ≤ ∑ y : Y0, (f y : ℝ) * y.1 u + ∑ y : Y0, rem y * y.1 u := by linarith
          _ = ∑ y : Y0, ((f y : ℝ) + rem y) * y.1 u := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun y _ => by ring)
          _ = (c u : ℝ) * ∑ y : Y0, W u y * y.1 u := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              dsimp [rem]; ring
    choose N hN_sum hN_diff hN_cost using hrow_round
    let M : Y0 → ℕ := fun y => ∑ u : Word T.X b.1, N u y
    have hM_sum : ∑ y : Y0, M y = k := by
      calc
        ∑ y : Y0, M y = ∑ y : Y0, ∑ u : Word T.X b.1, N u y := rfl
        _ = ∑ u : Word T.X b.1, ∑ y : Y0, N u y := Finset.sum_comm
        _ = ∑ u : Word T.X b.1, c u := Finset.sum_congr rfl (fun u _ => hN_sum u)
        _ = k := hcsum
    let Z_M : Finset (Fin k → Y0) :=
      Finset.univ.filter (fun z => ∀ y : Y0, (Finset.univ.filter (fun r => z r = y)).card = M y)
    have hZ_M_card : (Z_M.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * shannonEntropy (fun y =>
      (M y : ℝ) / (k : ℝ))) :=
      typeCount_le_exp_entropy k hk M hM_sum
    have hZ_M_ne : Z_M.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (typeCount k M : ℝ) = 0 := by
        change (Z_M.card : ℝ) = 0
        rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hge := typeCount_ge_poly_exp_entropy k hk M hM_sum
      rw [h0, mul_zero] at hge
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) * shannonEntropy (fun y => (M y : ℝ) / (k : ℝ))) :=
        Real.rpow_pos_of_pos (by norm_num) _
      linarith
    -- Bucket `B z` of `w ∈ U_c` whose joint count with `z` equals `N`.
    let B : Z_M → Finset (Fin k → Word T.X b.1) := fun z =>
      U_c.filter (fun w => ∀ u y, (Finset.univ.filter (fun r => w r = u ∧ z.1 r = y)).card = N u y)
    -- Weight of `Z_M` covering any `w ∈ U_c`:
    have hcov_card : ∀ w ∈ U_c,
        ((k + 1 : ℝ) ^ (mU * mY))⁻¹ *
          (2 : ℝ) ^ ((k : ℝ) * ∑ u : Word T.X b.1, P u *
            shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) ≤
          ((Z_M.attach.filter (fun z => w ∈ B z)).card : ℝ) := by
      intro w hwU
      let hits := Z_M.attach.filter (fun z => w ∈ B z)
      have hhits_eq : hits.card = ∏ u : Word T.X b.1, typeCount (c u) (N u) := by
        have hw_c : ∀ u, (Finset.univ.filter (fun r => w r = u)).card = c u :=
          (Finset.mem_filter.mp hwU).2
        -- Construct bijection between `hits` and
        -- `Π u, { f : {r // w r = u} → Y0 | count f = N u }`:
        let I_u (u : Word T.X b.1) := Finset.univ.filter (fun r : Fin k => w r = u)
        have hI_card : ∀ u, (I_u u).card = c u := hw_c
        let eI (u : Word T.X b.1) : { r : Fin k // w r = u } ≃ Fin (c u) :=
          Fintype.equivFinOfCardEq (by
            have : Fintype.card { r : Fin k // w r = u } = (I_u u).card := by
              rw [Fintype.card_subtype]
            rw [this, hI_card u])
        let Good (u : Word T.X b.1) : Finset (Fin (c u) → Y0) :=
          Finset.univ.filter (fun f => ∀ y, (Finset.univ.filter (fun i => f i = y)).card = N u y)
        have hGood_card : ∀ u, (Good u).card = typeCount (c u) (N u) := fun u => rfl
        have hprod_card : (Fintype.piFinset Good).card =
          ∏ u : Word T.X b.1, typeCount (c u) (N u) := by
          rw [Fintype.card_piFinset]
          exact Finset.prod_congr rfl (fun u _ => hGood_card u)
        rw [← hprod_card]
        refine Finset.card_bij (fun z _ u => fun i => z.1 ((eI u).symm i).1) ?_ ?_ ?_
        · intro z hz
          simp only [hits, Finset.mem_filter, Finset.mem_attach, true_and, B,
            Finset.mem_filter, hwU, true_and] at hz
          rw [Fintype.mem_piFinset]
          intro u
          simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
          intro y
          have hcard_bij :
              (Finset.univ.filter (fun i : Fin (c u) => z.1 ((eI u).symm i).1 = y)).card =
                (Finset.univ.filter (fun r : Fin k => w r = u ∧ z.1 r = y)).card := by
            refine Finset.card_bij (fun i _ => ((eI u).symm i).1) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨((eI u).symm i).2, hi⟩
            · intro i1 _ i2 _ heq
              exact (eI u).symm.injective (Subtype.ext heq)
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              refine ⟨eI u ⟨r, hr.1⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
                exact hr.2
              · simp
          rw [hcard_bij, hz u y]
        · intro z1 _ z2 _ heq
          refine Subtype.ext (funext fun r => ?_)
          have h := congrFun (congrFun heq (w r)) (eI (w r) ⟨r, rfl⟩)
          rw [Equiv.symm_apply_apply] at h
          exact h
        · intro f hf
          rw [Fintype.mem_piFinset] at hf
          let zFun : Fin k → Y0 := fun r => f (w r) (eI (w r) ⟨r, rfl⟩)
          have hz_joint : ∀ u y, (Finset.univ.filter (fun r : Fin k =>
            w r = u ∧ zFun r = y)).card = N u y := by
            intro u y
            have hbi :
                (Finset.univ.filter (fun r : Fin k => w r = u ∧ zFun r = y)).card =
                  (Finset.univ.filter (fun i : Fin (c u) => f u i = y)).card := by
              refine Finset.card_bij (fun r hr => eI u ⟨r, (Finset.mem_filter.mp hr).2.1⟩) ?_ ?_ ?_
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                rcases hr with ⟨hwru, hzr⟩
                subst hwru
                simpa [zFun] using hzr
              · intro r1 hr1 r2 hr2 heq
                have hsub := (eI u).injective heq
                exact congrArg Subtype.val hsub
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                let r := ((eI u).symm i).1
                have hwru : w r = u := ((eI u).symm i).2
                refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwru, ?_⟩, ?_⟩
                · dsimp [zFun]
                  have he : eI u ⟨r, hwru⟩ = i := by simp [r]
                  have hsub : ∀ (r' : Fin k) (hr' : w r' = u), eI u ⟨r', hr'⟩ = i →
                      f (w r') (eI (w r') ⟨r', rfl⟩) = f u i :=
                    fun r' hr' h => by subst hr'; exact congrArg (f (w r')) h
                  rw [hsub r hwru he, hi]
                · simp [r]
            rw [hbi]
            have hfu := Finset.mem_filter.mp (hf u)
            exact hfu.2 y
          have hz_ZM : zFun ∈ Z_M := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun y => ?_⟩
            have hpart : Finset.univ.filter (fun r : Fin k => zFun r = y) =
                Finset.biUnion Finset.univ (fun u : Word T.X b.1 =>
                  Finset.univ.filter (fun r : Fin k => w r = u ∧ zFun r = y)) := by
              ext r; simp
            rw [hpart, Finset.card_biUnion]
            · exact Finset.sum_congr rfl (fun u _ => hz_joint u y)
            · intro u1 _ u2 _ hne
              rw [Function.onFun, Finset.disjoint_left]
              intro r h1 h2
              simp only [Finset.mem_filter] at h1 h2
              exact hne (h1.2.1.symm.trans h2.2.1)
          refine ⟨⟨zFun, hz_ZM⟩, ?_, ?_⟩
          · simp only [hits, Finset.mem_filter, Finset.mem_attach, true_and, B,
              Finset.mem_filter, hwU, true_and]
            exact hz_joint
          · ext u i
            dsimp [zFun]
            have hw_eq : w ((eI u).symm i).1 = u := ((eI u).symm i).2
            have he_eq : ∀ (r : Fin k) (hr : w r = u),
                f (w r) (eI (w r) ⟨r, rfl⟩) = f u (eI u ⟨r, hr⟩) := by
              intro r hr; subst hr; rfl
            rw [he_eq ((eI u).symm i).1 hw_eq]
            simp
      -- Wait: `hits` has cardinality ≤ `(Z_M.filter ...)`
      -- (wait: `hits` IS `Z_M.attach.filter (fun z => w ∈ B z)`!)
      -- Actually let's simplify `hits` without needing `hcov_card` to use `assumption`:
      -- Let's just prove the lower bound directly on `hits.card`!
      have hprod_lb :
          (2 : ℝ) ^ ((k : ℝ) * ∑ u : Word T.X b.1, P u *
            shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) ≤
          ((k + 1 : ℝ) ^ (mU * mY)) * (hits.card : ℝ) := by
        rw [hhits_eq, Nat.cast_prod]
        have hper_u : ∀ u : Word T.X b.1,
            (2 : ℝ) ^ ((c u : ℝ) * shannonEntropy (fun y =>
              if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) ≤
              ((k + 1 : ℝ) ^ mY) * (typeCount (c u) (N u) : ℝ) := by
          intro u
          by_cases hcu : c u = 0
          · have hN0 : ∀ y, N u y = 0 := fun y => by
              have hle : N u y ≤ ∑ y' : Y0, N u y' :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
              linarith [hN_sum u]
            have hcnt1 : typeCount 0 (N u) = 1 := by
              unfold typeCount
              rw [Finset.card_eq_one]
              refine ⟨Fin.elim0, ?_⟩
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro _; ext i; exact Fin.elim0 i
              · intro hw y; rw [hw, hN0 y]; simp
            rw [hcu, hcnt1]
            simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, Nat.cast_one, mul_one]
            have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith
            exact one_le_pow₀ hk1
          · have hcu_pos : 0 < c u := Nat.pos_of_ne_zero hcu
            have hge := typeCount_ge_poly_exp_entropy (c u) hcu_pos (N u) (hN_sum u)
            have heq_ent : (fun y : Y0 => (N u y : ℝ) / (c u : ℝ)) =
                (fun y : Y0 => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ)) := by
              funext y; simp [hcu]
            rw [heq_ent] at hge
            have hpoly_le : ((c u + 1 : ℝ) ^ mY) ≤ ((k + 1 : ℝ) ^ mY) := by
              refine pow_le_pow_left₀ (by positivity) ?_ mY
              have hcu_le_k : c u ≤ k := by
                rw [← hcsum]
                exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
              exact_mod_cast Nat.add_le_add_right hcu_le_k 1
            exact le_trans hge (mul_le_mul_of_nonneg_right hpoly_le (Nat.cast_nonneg _))
        have hprod_ge :=
          Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Word T.X b.1)))
            (fun u _ => Real.rpow_nonneg (by norm_num) _) (fun u _ => hper_u u)
        have hlhs_eq :
            ∏ u : Word T.X b.1, (2 : ℝ) ^ ((c u : ℝ) *
              shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) =
              (2 : ℝ) ^ ((k : ℝ) * ∑ u : Word T.X b.1, P u *
                shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) := by
          rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          dsimp [P]
          field_simp [hk_pos.ne']
        have hrhs_eq :
            ∏ u : Word T.X b.1, ((k + 1 : ℝ) ^ mY) * (typeCount (c u) (N u) : ℝ) =
              ((k + 1 : ℝ) ^ (mU * mY)) * ∏ u : Word T.X b.1, (typeCount (c u) (N u) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
          congr 1
          dsimp [mU]
          rw [← pow_mul, mul_comm]
        rw [hlhs_eq, hrhs_eq] at hprod_ge
        exact hprod_ge
      have hk1_pos : 0 < (k + 1 : ℝ) ^ (mU * mY) := by positivity
      have hdiv : ((k + 1 : ℝ) ^ (mU * mY))⁻¹ *
          (2 : ℝ) ^ ((k : ℝ) * ∑ u : Word T.X b.1, P u *
            shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) ≤
          (hits.card : ℝ) := by
        rw [inv_mul_le_iff₀ hk1_pos]
        exact hprod_lb
      exact hdiv
    -- Now compare empirical mutual information with `∑ P u * klDiv (W u) π`:
    let W_N : Word T.X b.1 → Y0 → ℝ := fun u y =>
      if c u = 0 then π y else (N u y : ℝ) / (c u : ℝ)
    let M_prob : Y0 → ℝ := fun y => (M y : ℝ) / (k : ℝ)
    have hM_prob : IsProbDist M_prob := ⟨fun y => div_nonneg (Nat.cast_nonneg _) hk_pos.le, by
      have hMsumR : (∑ y : Y0, (M y : ℝ)) = (k : ℝ) := by rw [← Nat.cast_sum, hM_sum]
      have h1 : ∑ y : Y0, M_prob y = (∑ y : Y0, (M y : ℝ)) * (k : ℝ)⁻¹ := by
        calc ∑ y : Y0, M_prob y = ∑ y : Y0, (M y : ℝ) * (k : ℝ)⁻¹ :=
              Finset.sum_congr rfl (fun _ _ => div_eq_mul_inv _ _)
          _ = _ := (Finset.sum_mul _ _ _).symm
      rw [h1, hMsumR, mul_inv_cancel₀ hk_pos.ne']⟩
    have hW_N_prob : ∀ u, IsProbDist (W_N u) := fun u => by
      by_cases hcu : c u = 0
      · refine ⟨fun y => by simp [W_N, hcu, (hπ_pos y).le], ?_⟩
        have h1 : ∑ y : Y0, W_N u y = ∑ y : Y0, π y :=
          Finset.sum_congr rfl (fun y _ => by simp [W_N, hcu])
        rw [h1, hπ_sum]
      · have hcu_pos : (0 : ℝ) < (c u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcu)
        refine ⟨fun y => ?_, ?_⟩
        · simp only [W_N, hcu, ↓reduceIte]
          exact div_nonneg (Nat.cast_nonneg _) hcu_pos.le
        have h1 : ∑ y : Y0, W_N u y = (∑ y : Y0, (N u y : ℝ)) * (c u : ℝ)⁻¹ := by
          calc ∑ y : Y0, W_N u y = ∑ y : Y0, (N u y : ℝ) * (c u : ℝ)⁻¹ :=
                Finset.sum_congr rfl (fun _ _ => by simp [W_N, hcu, div_eq_mul_inv])
            _ = _ := (Finset.sum_mul _ _ _).symm
        rw [h1, ← Nat.cast_sum, hN_sum u, mul_inv_cancel₀ hcu_pos.ne']
    have hMI_le_KL :
        shannonEntropy M_prob -
          ∑ u : Word T.X b.1, P u *
            shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ)) ≤
          ∑ u : Word T.X b.1, P u * klDiv (W_N u) π := by
      -- Since `∑ u, P u * klDiv (W_N u) π =`
      -- `(shannonEntropy M_prob - ∑ u, P u * H(W_N u)) + klDiv M_prob π`:
      have hkl_M : 0 ≤ klDiv M_prob π := klDiv_nonneg hM_prob ⟨fun y => (hπ_pos y).le, hπ_sum⟩
        (fun y _ => hπ_pos y)
      have hid :
          ∑ u : Word T.X b.1, P u * klDiv (W_N u) π =
            (shannonEntropy M_prob -
              ∑ u : Word T.X b.1, P u *
                shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) +
            klDiv M_prob π := by
        have h1 : ∀ u : Word T.X b.1, P u * klDiv (W_N u) π =
            -(P u * shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) -
              ∑ y : Y0, (if c u = 0 then 0 else (N u y : ℝ) / (k : ℝ) * log2 (π y)) := by
          intro u
          by_cases hcu : c u = 0
          · have hPu : P u = 0 := by simp [P, hcu]
            simp [hcu, hPu]
          · have hcu_pos : (0 : ℝ) < (c u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcu)
            unfold klDiv shannonEntropy
            simp only [hcu, ↓reduceIte]
            have hW_N_eq : ∀ y, W_N u y = (N u y : ℝ) / (c u : ℝ) := fun y => by
              simp [W_N, hcu]
            have hmul_rhs :
                -(P u * -∑ x : Y0, (if (N u x : ℝ) / (c u : ℝ) = 0 then 0 else
                  (N u x : ℝ) / (c u : ℝ) * log2 ((N u x : ℝ) / (c u : ℝ)))) =
                ∑ x : Y0, P u * (if (N u x : ℝ) / (c u : ℝ) = 0 then 0 else
                  (N u x : ℝ) / (c u : ℝ) * log2 ((N u x : ℝ) / (c u : ℝ))) := by
              rw [← mul_neg, neg_neg, Finset.mul_sum]
            rw [Finset.mul_sum, hmul_rhs]
            have hsplit : ∑ y : Y0,
              P u * (if W_N u y = 0 then (0 : ℝ) else W_N u y * log2 (W_N u y / π y)) =
                ∑ y : Y0, (P u * (if (N u y : ℝ) / (c u : ℝ) = 0 then 0 else
                  (N u y : ℝ) / (c u : ℝ) * log2 ((N u y : ℝ) / (c u : ℝ))) -
                  (N u y : ℝ) / (k : ℝ) * log2 (π y)) := by
              refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [hW_N_eq y]
              by_cases hN0 : N u y = 0
              · simp [hN0]
              · have hN_pos : (0 : ℝ) < (N u y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
                have hdiv_ne : (N u y : ℝ) / (c u : ℝ) ≠ 0 := div_ne_zero hN_pos.ne' hcu_pos.ne'
                simp only [hdiv_ne, ↓reduceIte]
                rw [log2_div_sub (div_pos hN_pos hcu_pos) (hπ_pos y)]
                dsimp [P]
                field [hk_pos.ne', hcu_pos.ne']
            rw [hsplit, Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        have hM_eq : ∑ u : Word T.X b.1, ∑ y : Y0,
            (if c u = 0 then (0 : ℝ) else (N u y : ℝ) / (k : ℝ) * log2 (π y)) =
            ∑ y : Y0, M_prob y * log2 (π y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          have hterm : ∑ u : Word T.X b.1,
            (if c u = 0 then (0 : ℝ) else (N u y : ℝ) / (k : ℝ) * log2 (π y)) =
              (∑ u : Word T.X b.1, (N u y : ℝ)) / (k : ℝ) * log2 (π y) := by
            rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
            simp_rw [← div_eq_mul_inv]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            by_cases hcu : c u = 0
            · have hN0 : N u y = 0 := by
                have hle : N u y ≤ ∑ y' : Y0, N u y' :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
                linarith [hN_sum u]
              simp [hcu, hN0]
            · simp [hcu]
          rw [hterm]
          dsimp [M_prob, M]
          rw [Nat.cast_sum]
        rw [hM_eq]
        unfold klDiv shannonEntropy
        have hkl_expand : ∑ y : Y0,
          (if M_prob y = 0 then (0 : ℝ) else M_prob y * log2 (M_prob y / π y)) =
            ∑ y : Y0,
              ((if M_prob y = 0 then 0 else M_prob y * log2 (M_prob y)) - M_prob y * log2 (π y)) :=
                by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hMy : M_prob y = 0
          · simp [hMy]
          · have hMy_pos : 0 < M_prob y := lt_of_le_of_ne (hM_prob.1 y) (Ne.symm hMy)
            simp only [hMy, ↓reduceIte]
            rw [log2_div_sub hMy_pos (hπ_pos y)]
            ring
        rw [hkl_expand, Finset.sum_sub_distrib]
        ring
      linarith
    have hKL_approx :
        ∑ u : Word T.X b.1, P u * klDiv (W_N u) π ≤
          ∑ u : Word T.X b.1, P u * klDiv (W u) π +
            (mU * mY : ℝ) * (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ)) := by
      have hdiff_sum :
          ∑ u : Word T.X b.1, P u * klDiv (W_N u) π - ∑ u : Word T.X b.1, P u * klDiv (W u) π ≤
            (mU * mY : ℝ) * (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ)) := by
        let Q : Word T.X b.1 → Y0 → ℝ := fun u y => (N u y : ℝ) / (k : ℝ)
        let Q' : Word T.X b.1 → Y0 → ℝ := fun u y => P u * W u y
        have hQ_bounds : ∀ u y, 0 ≤ Q u y ∧ Q u y ≤ 1 := fun u y => by
          have hle : N u y ≤ k := by
            have h1 : N u y ≤ ∑ y' : Y0, N u y' :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
            have h2 : c u ≤ k := by
              rw [← hcsum]
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
            linarith [hN_sum u]
          exact ⟨by dsimp [Q]; positivity, by dsimp [Q]; rw [div_le_one hk_pos]; exact_mod_cast hle⟩
        have hQ'_bounds : ∀ u y, 0 ≤ Q' u y ∧ Q' u y ≤ 1 := fun u y =>
          ⟨mul_nonneg (hP.1 u) ((hW u).1 y), by
            dsimp [Q']
            exact le_trans (mul_le_mul_of_nonneg_left (isProbDist_le_one (hW u) y) (hP.1 u))
              (by rw [mul_one]; exact isProbDist_le_one hP u)⟩
        have hQ_diff : ∀ u y, |Q u y - Q' u y| ≤ 1 / (k : ℝ) := fun u y => by
          dsimp [Q, Q', P]
          have heq : (N u y : ℝ) / (k : ℝ) - (c u : ℝ) / (k : ℝ) * W u y =
              ((N u y : ℝ) - (c u : ℝ) * W u y) / (k : ℝ) := by ring
          rw [heq, abs_div, abs_of_pos hk_pos]
          exact div_le_div_of_nonneg_right (hN_diff u y) hk_pos.le
        have hLHS_eq : ∀ u : Word T.X b.1, P u * klDiv (W_N u) π =
            (∑ y : Y0, (Q u y * Real.log (Q u y) - Q u y * Real.log (π y)) / Real.log 2) -
              (if P u = 0 then 0 else P u * Real.log (P u) / Real.log 2) := by
          intro u
          by_cases hcu : c u = 0
          · have hPu : P u = 0 := by simp [P, hcu]
            have hQ0 : ∀ y, Q u y = 0 := fun y => by
              have hN0 : N u y = 0 := by
                have h1 := Finset.single_le_sum (f := fun y' => N u y')
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
                linarith [hN_sum u]
              simp [Q, hN0]
            simp [hPu, hQ0]
          · have hcu_pos : (0 : ℝ) < (c u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcu)
            have hPu_pos : 0 < P u := div_pos hcu_pos hk_pos
            rw [klDiv_eq_mul_log_sub hπ_pos, Finset.mul_sum]
            have hsum_y :
                ∑ y : Y0,
                  P u * ((W_N u y * Real.log (W_N u y) - W_N u y * Real.log (π y)) / Real.log 2) =
                  ∑ y : Y0, ((Q u y * Real.log (Q u y) - Q u y * Real.log (π y)) / Real.log 2 -
                    Q u y * Real.log (P u) / Real.log 2) := by
              refine Finset.sum_congr rfl (fun y _ => ?_)
              have hWN_eq : W_N u y = (N u y : ℝ) / (c u : ℝ) := by simp [W_N, hcu]
              have hQ_eq : Q u y = P u * W_N u y := by
                rw [hWN_eq]; dsimp [Q, P]; field_simp [hk_pos.ne', hcu_pos.ne']
              by_cases hN0 : N u y = 0
              · have hQy0 : Q u y = 0 := by simp [Q, hN0]
                have hWN0 : W_N u y = 0 := by simp [hWN_eq, hN0]
                simp [hQy0, hWN0]
              · have hN_pos : (0 : ℝ) < (N u y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
                have hWN_pos : 0 < W_N u y := by rw [hWN_eq]; positivity
                rw [hQ_eq, Real.log_mul hPu_pos.ne' hWN_pos.ne']
                ring
            have hsumQ : ∑ y : Y0, Q u y = P u := by
              have hQsum : ∑ y : Y0, Q u y = (∑ y : Y0, (N u y : ℝ)) * (k : ℝ)⁻¹ := by
                calc ∑ y : Y0, Q u y = ∑ y : Y0, (N u y : ℝ) * (k : ℝ)⁻¹ :=
                      Finset.sum_congr rfl (fun _ _ => div_eq_mul_inv _ _)
                  _ = _ := (Finset.sum_mul _ _ _).symm
              rw [hQsum, ← Nat.cast_sum, hN_sum u]
              rfl
            have hsum_log : ∑ y : Y0, Q u y * Real.log (P u) / Real.log 2 =
                P u * Real.log (P u) / Real.log 2 := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← Finset.sum_mul, hsumQ]
            rw [hsum_y, Finset.sum_sub_distrib, hsum_log]
            simp only [hPu_pos.ne', ↓reduceIte]
        have hRHS_eq : ∀ u : Word T.X b.1, P u * klDiv (W u) π =
            (∑ y : Y0, (Q' u y * Real.log (Q' u y) - Q' u y * Real.log (π y)) / Real.log 2) -
              (if P u = 0 then 0 else P u * Real.log (P u) / Real.log 2) := by
          intro u
          by_cases hPu : P u = 0
          · have hQ'0 : ∀ y, Q' u y = 0 := fun y => by simp [Q', hPu]
            simp [hPu, hQ'0]
          · have hPu_pos : 0 < P u := lt_of_le_of_ne (hP.1 u) (Ne.symm hPu)
            rw [klDiv_eq_mul_log_sub hπ_pos, Finset.mul_sum]
            have hsum_y :
                ∑ y : Y0, P u * ((W u y * Real.log (W u y) - W u y * Real.log (π y)) / Real.log 2) =
                  ∑ y : Y0, ((Q' u y * Real.log (Q' u y) - Q' u y * Real.log (π y)) / Real.log 2 -
                    Q' u y * Real.log (P u) / Real.log 2) := by
              refine Finset.sum_congr rfl (fun y _ => ?_)
              by_cases hWy : W u y = 0
              · have hQ'0 : Q' u y = 0 := by simp [Q', hWy]
                simp [hWy, hQ'0]
              · have hWy_pos : 0 < W u y := lt_of_le_of_ne ((hW u).1 y) (Ne.symm hWy)
                change P u * ((W u y * Real.log (W u y) - W u y * Real.log (π y)) / Real.log 2) =
                  ((P u * W u y * Real.log (P u * W u y) - P u * W u y *
                    Real.log (π y)) / Real.log 2 -
                    P u * W u y * Real.log (P u) / Real.log 2)
                rw [Real.log_mul hPu_pos.ne' hWy_pos.ne']
                ring
            have hsumQ' : ∑ y : Y0, Q' u y = P u := by
              have hQ'sum : ∑ y : Y0, Q' u y = P u * ∑ y : Y0, W u y := by
                calc ∑ y : Y0, Q' u y = ∑ y : Y0, P u * W u y := rfl
                  _ = P u * ∑ y : Y0, W u y := (Finset.mul_sum _ _ _).symm
              rw [hQ'sum, (hW u).2, mul_one]
            have hsum_log : ∑ y : Y0, Q' u y * Real.log (P u) / Real.log 2 =
                P u * Real.log (P u) / Real.log 2 := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← Finset.sum_mul, hsumQ']
            rw [hsum_y, Finset.sum_sub_distrib, hsum_log]
            simp only [hPu, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun u _ => hLHS_eq u),
          Finset.sum_congr rfl (fun u _ => hRHS_eq u),
          Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        have hcancel :
            (∑ u : Word T.X b.1, ∑ y : Y0,
              (Q u y * Real.log (Q u y) - Q u y * Real.log (π y)) / Real.log 2) -
              ∑ u : Word T.X b.1, (if P u = 0 then 0 else P u * Real.log (P u) / Real.log 2) -
            ((∑ u : Word T.X b.1, ∑ y : Y0,
              (Q' u y * Real.log (Q' u y) - Q' u y * Real.log (π y)) / Real.log 2) -
              ∑ u : Word T.X b.1, (if P u = 0 then 0 else P u * Real.log (P u) / Real.log 2)) =
            ∑ u : Word T.X b.1, ∑ y : Y0,
              ((Q u y * Real.log (Q u y) - Q' u y * Real.log (Q' u y)) / Real.log 2 +
                (Q' u y - Q u y) * Real.log (π y) / Real.log 2) := by
          have hsub_in : ∀ u : Word T.X b.1,
              (∑ y : Y0, (Q u y * Real.log (Q u y) - Q u y * Real.log (π y)) / Real.log 2) -
              (∑ y : Y0, (Q' u y * Real.log (Q' u y) - Q' u y * Real.log (π y)) / Real.log 2) =
              ∑ y : Y0, ((Q u y * Real.log (Q u y) - Q' u y * Real.log (Q' u y)) / Real.log 2 +
                (Q' u y - Q u y) * Real.log (π y) / Real.log 2) := fun u => by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun y _ => by ring)
          rw [← Finset.sum_congr rfl (fun u _ => hsub_in u), Finset.sum_sub_distrib]
          ring
        rw [hcancel]
        have hterm_ub : ∀ u : Word T.X b.1, ∀ y : Y0,
            (Q u y * Real.log (Q u y) - Q' u y * Real.log (Q' u y)) / Real.log 2 +
              (Q' u y - Q u y) * Real.log (π y) / Real.log 2 ≤
              3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ) := by
          intro u y
          have hml := mul_log_abs_sub_le (hQ_bounds u y).1 (hQ_bounds u y).2
            (hQ'_bounds u y).1 (hQ'_bounds u y).2
          have hrt_le : Real.sqrt |Q u y - Q' u y| ≤ 1 / Real.sqrt (k : ℝ) := by
            have h1 := Real.sqrt_le_sqrt (hQ_diff u y)
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
            exact h1
          have hterm1 : (Q u y * Real.log (Q u y) - Q' u y * Real.log (Q' u y)) / Real.log 2 ≤
              3 / Real.log 2 / Real.sqrt (k : ℝ) := by
            have hle1 : Q u y * Real.log (Q u y) - Q' u y * Real.log (Q' u y) ≤
              3 / Real.sqrt (k : ℝ) :=
              le_trans (le_abs_self _) (le_trans hml (by
                calc 3 * Real.sqrt |Q u y - Q' u y| ≤ 3 * (1 / Real.sqrt (k : ℝ)) :=
                      mul_le_mul_of_nonneg_left hrt_le (by norm_num)
                  _ = 3 / Real.sqrt (k : ℝ) := by ring))
            have hdiv : (Q u y * Real.log (Q u y) - Q' u y * Real.log (Q' u y)) / Real.log 2 ≤
                (3 / Real.sqrt (k : ℝ)) / Real.log 2 :=
              div_le_div_of_nonneg_right hle1 log_two_pos.le
            have hring : (3 / Real.sqrt (k : ℝ)) / Real.log 2 =
              3 / Real.log 2 / Real.sqrt (k : ℝ) := by ring
            linarith
          have hterm2 : (Q' u y - Q u y) * Real.log (π y) / Real.log 2 ≤ C_pi / (k : ℝ) := by
            have hpi_le_1 : π y ≤ 1 := by
              have h1 := Finset.single_le_sum (f := fun y' => π y')
                (fun y' _ => (hπ_pos y').le) (Finset.mem_univ y)
              linarith
            have hlog_pi_np : Real.log (π y) ≤ 0 := Real.log_nonpos (hπ_pos y).le hpi_le_1
            have hlog_pi_lb : -C_pi ≤ Real.log (π y) / Real.log 2 := by
              rw [hC_pi]
              rw [neg_neg]
              exact log2_le_log2 hη_min_pos (hπ_lb y)
            have hneg_log_le : -(Real.log (π y) / Real.log 2) ≤ C_pi := by linarith
            have habs_log : |Real.log (π y) / Real.log 2| ≤ C_pi := by
              rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hlog_pi_np log_two_pos.le)]
              exact hneg_log_le
            have habs_diff : |Q' u y - Q u y| ≤ 1 / (k : ℝ) := by
              rw [abs_sub_comm]; exact hQ_diff u y
            have heq : (Q' u y - Q u y) * Real.log (π y) / Real.log 2 =
                (Q' u y - Q u y) * (Real.log (π y) / Real.log 2) := by ring
            rw [heq]
            refine le_trans (le_abs_self _) ?_
            rw [abs_mul]
            calc
              |Q' u y - Q u y| * |Real.log (π y) / Real.log 2| ≤ (1 / (k : ℝ)) * C_pi :=
                mul_le_mul habs_diff habs_log (abs_nonneg _) (by positivity)
              _ = C_pi / (k : ℝ) := by ring
          linarith
        calc
          ∑ u : Word T.X b.1, ∑ y : Y0,
              ((Q u y * Real.log (Q u y) - Q' u y * Real.log (Q' u y)) / Real.log 2 +
                (Q' u y - Q u y) * Real.log (π y) / Real.log 2)
              ≤ ∑ _u : Word T.X b.1, ∑ _y : Y0,
                  (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ)) :=
                Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun y _ => hterm_ub u y))
          _ = (mU * mY : ℝ) * (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ)) := by
              simp [mU, mY, mul_assoc]; ring
      linarith
    -- Now combine `hcov_card`, `hZ_M_card`, `hMI_le_KL`, `hKL_approx`, `hKL_le`:
    let errK : ℝ := (mU * mY : ℝ) * (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ))
    let I_ub : ℝ := R_b T b D + ε * (b.1 : ℝ) / 4 + errK
    have hI_ub_nn : 0 ≤ I_ub := by
      have hR := R_b_nonneg T b D hD.le
      have herr_nn : 0 ≤ errK := by dsimp [errK]; positivity
      dsimp [I_ub]; positivity
    let P_cov : ℝ := ((k + 1 : ℝ) ^ (mU * mY))⁻¹ * (2 : ℝ) ^ (-(k : ℝ) * I_ub)
    have hP_cov_pos : 0 < P_cov := by dsimp [P_cov]; positivity
    have hP_cov_le : P_cov ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ (mU * mY) := one_le_pow₀ (by linarith)
      have hk1_inv : ((k + 1 : ℝ) ^ (mU * mY))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
      have hpow1 : (2 : ℝ) ^ (-(k : ℝ) * I_ub) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg
          (by linarith) hI_ub_nn)
      calc P_cov = ((k + 1 : ℝ) ^ (mU * mY))⁻¹ * (2 : ℝ) ^ (-(k : ℝ) * I_ub) := rfl
        _ ≤ 1 * 1 := mul_le_mul hk1_inv hpow1 (Real.rpow_nonneg (by norm_num) _) zero_le_one
        _ = 1 := one_mul 1
    let π_Z : Z_M → ℝ := fun _ => 1 / (Z_M.card : ℝ)
    have hZM_card_pos : (0 : ℝ) < (Z_M.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hZ_M_ne)
    have hπZ_nn : ∀ z : Z_M, 0 ≤ π_Z z := fun _ => by dsimp [π_Z]; positivity
    have hπZ_sum : ∑ z : Z_M, π_Z z = 1 := by
      have h1 : ∑ z : Z_M, π_Z z = ∑ _z : Z_M, (1 / (Z_M.card : ℝ)) := rfl
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div,
        div_self hZM_card_pos.ne']
    have hcov_prob : ∀ w ∈ U_c, P_cov ≤ ∑ z : Z_M, if w ∈ B z then π_Z z else 0 := by
      intro w hwU
      have hweight_sum' : ∑ z : Z_M, (if w ∈ B z then π_Z z else 0) =
          ((Z_M.attach.filter (fun z => w ∈ B z)).card : ℝ) / (Z_M.card : ℝ) := by
        rw [← Finset.sum_filter]
        have h1 : ∑ _z ∈ Finset.univ.filter (fun z : Z_M => w ∈ B z), π_Z _z =
            ((Finset.univ.filter (fun z : Z_M => w ∈ B z)).card : ℝ) / (Z_M.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp [π_Z]; ring
        have hcard_eq : (Finset.univ.filter (fun z : Z_M => w ∈ B z)).card =
            (Z_M.attach.filter (fun z => w ∈ B z)).card :=
          Finset.card_bij (fun z _ => z)
            (fun z hz => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact ⟨Finset.mem_attach _ _, hz⟩)
            (fun _ _ _ _ h => h)
            (fun z hz => by
              simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hz
              exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩)
        rw [h1, hcard_eq]
      rw [hweight_sum', le_div_iff₀ hZM_card_pos]
      have h1 := hcov_card w hwU
      have hH_diff : shannonEntropy M_prob -
          ∑ u : Word T.X b.1, P u *
            shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ)) ≤ I_ub := by
        dsimp [I_ub, errK]
        linarith [hMI_le_KL, hKL_approx, hKL_le]
      have h2 : (2 : ℝ) ^ (-(k : ℝ) * I_ub) * (Z_M.card : ℝ) ≤
          (2 : ℝ) ^ ((k : ℝ) * ∑ u : Word T.X b.1, P u *
            shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) := by
        calc
          (2 : ℝ) ^ (-(k : ℝ) * I_ub) * (Z_M.card : ℝ)
              ≤ (2 : ℝ) ^ (-(k : ℝ) * I_ub) *
                  (2 : ℝ) ^ ((k : ℝ) * shannonEntropy M_prob) :=
                mul_le_mul_of_nonneg_left hZ_M_card (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ ((k : ℝ) * (shannonEntropy M_prob - I_ub)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; ring
          _ ≤ (2 : ℝ) ^ ((k : ℝ) * ∑ u : Word T.X b.1, P u *
                shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
              exact mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
      calc
        P_cov * (Z_M.card : ℝ)
            = ((k + 1 : ℝ) ^ (mU * mY))⁻¹ * ((2 : ℝ) ^ (-(k : ℝ) * I_ub) * (Z_M.card : ℝ)) := by
              dsimp [P_cov]; ring
        _ ≤ ((k + 1 : ℝ) ^ (mU * mY))⁻¹ *
              (2 : ℝ) ^ ((k : ℝ) * ∑ u : Word T.X b.1, P u *
                shannonEntropy (fun y => if c u = 0 then 0 else (N u y : ℝ) / (c u : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ ((Z_M.attach.filter (fun z => w ∈ B z)).card : ℝ) := h1
    let L_num : ℝ := 1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)
    have hL_num_pos : 0 < L_num := by
      have hX_nn : 0 ≤ Real.log (T.X : ℝ) := Real.log_nonneg hX1
      dsimp [L_num]; positivity
    let K_c : ℕ := Nat.ceil (L_num / P_cov)
    have hK_c_ge1 : 1 ≤ K_c := Nat.one_le_ceil_iff.mpr (div_pos hL_num_pos hP_cov_pos)
    have hK_c_spec : L_num ≤ P_cov * (K_c : ℝ) := by
      have hceil := Nat.le_ceil (L_num / P_cov)
      rw [div_le_iff₀ hP_cov_pos] at hceil
      linarith
    have hU_c_card : (U_c.card : ℝ) ≤ (T.X : ℝ) ^ (k * b.1) := by
      have hsub : U_c.card ≤ Fintype.card (Fin k → Word T.X b.1) := Finset.card_le_univ _
      have hcard : Fintype.card (Fin k → Word T.X b.1) = T.X ^ (k * b.1) := by
        simp only [Fintype.card_fun, Fintype.card_fin]
        rw [← pow_mul, mul_comm]
      exact_mod_cast (hcard ▸ hsub)
    have hgreedy_cond : (U_c.card : ℝ) * (1 - P_cov) ^ K_c < 1 := by
      have h1P_exp : 1 - P_cov ≤ Real.exp (-P_cov) := by linarith [Real.add_one_le_exp (-P_cov)]
      have h1P_nn : 0 ≤ 1 - P_cov := sub_nonneg.mpr hP_cov_le
      have hpow_exp : (1 - P_cov) ^ K_c ≤ Real.exp (-P_cov * (K_c : ℝ)) := by
        calc
          (1 - P_cov) ^ K_c ≤ (Real.exp (-P_cov)) ^ K_c := pow_le_pow_left₀ h1P_nn h1P_exp K_c
          _ = Real.exp ((K_c : ℝ) * (-P_cov)) := (Real.exp_nat_mul (-P_cov) K_c).symm
          _ = Real.exp (-P_cov * (K_c : ℝ)) := by ring_nf
      have hU_exp : (U_c.card : ℝ) ≤ Real.exp ((k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) := by
        have hX_pos : (0 : ℝ) < (T.X : ℝ) := Nat.cast_pos.mpr T.hX
        calc
          (U_c.card : ℝ) ≤ (T.X : ℝ) ^ (k * b.1) := hU_c_card
          _ = Real.exp (((k * b.1 : ℕ) : ℝ) * Real.log (T.X : ℝ)) := by
              rw [Real.exp_nat_mul, Real.exp_log hX_pos]
          _ = Real.exp ((k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) := by push_cast; ring_nf
      have hexp_neg1 : Real.exp (-1) < 1 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [Real.exp_neg]
        exact inv_lt_one_of_one_lt₀ (by linarith)
      calc
        (U_c.card : ℝ) * (1 - P_cov) ^ K_c
            ≤ Real.exp ((k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) * Real.exp (-P_cov * (K_c : ℝ)) :=
              mul_le_mul hU_exp hpow_exp (pow_nonneg h1P_nn K_c) (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) - P_cov * (K_c : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by dsimp [L_num] at hK_c_spec; linarith)
        _ < 1 := hexp_neg1
    obtain ⟨f, hf⟩ :=
      greedy_cover_of_weighted_sets U_c B π_Z hπZ_nn hπZ_sum P_cov hP_cov_pos hP_cov_le
      hcov_prob K_c hgreedy_cond
    refine ⟨K_c, fun j => B (f j), hK_c_ge1, hf, fun j => ?_, fun hb1 j => ?_, ?_⟩
    · -- JDecoder for `B (f j)`: apply `decJ_y ((f j).1 r)` on block `r`:
      let z := (f j).1
      let dec : JDecoder T (k * b.1) := fun q idx =>
        let p := finProdFinEquiv.symm idx
        decJ_y (z p.1) (fun j' => q (finProdFinEquiv (p.1, j'))) p.2
      refine ⟨dec, fun u hu q => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      have hw_joint : ∀ u0 y0, (Finset.univ.filter (fun r : Fin k =>
        w r = u0 ∧ z r = y0)).card = N u0 y0 :=
        (Finset.mem_filter.mp hw).2
      have hsum_split :
          ∑ idx : Fin (k * b.1), ∑ a : Fin T.A,
            (dec q idx).probs a * (T.c (blockWordEquiv T.X k b.1 b.2 w idx) (q idx) a : ℝ) =
          ∑ r : Fin k, ∑ i : Fin b.1, ∑ a : Fin T.A,
            (decJ_y (z r) (fun j' => q (finProdFinEquiv (r, j'))) i).probs a *
              (T.c (w r i) (q (finProdFinEquiv (r, i))) a : ℝ) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun i _ => ?_))
        dsimp [dec]
        rw [Equiv.symm_apply_apply, blockWordEquiv_apply]
      rw [hsum_split]
      have hle_z :
          ∑ r : Fin k, ∑ i : Fin b.1, ∑ a : Fin T.A,
            (decJ_y (z r) (fun j' => q (finProdFinEquiv (r, j'))) i).probs a *
              (T.c (w r i) (q (finProdFinEquiv (r, i))) a : ℝ) ≤
          ∑ r : Fin k, (z r).1 (w r) :=
        Finset.sum_le_sum (fun r _ => hdecJ_y (z r) (w r) (fun j' => q (finProdFinEquiv (r, j'))))
      have hsum_z_eq : ∑ r : Fin k, (z r).1 (w r) =
          ∑ u0 : Word T.X b.1, ∑ y0 : Y0, (N u0 y0 : ℝ) * y0.1 u0 := by
        let gpair : Fin k → Word T.X b.1 × Y0 := fun r => (w r, z r)
        have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin k)) gpair
          (fun r => (z r).1 (w r))
        rw [← hfib, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun u0 _ => Finset.sum_congr rfl (fun y0 _ => ?_))
        have hterm : ∑ r ∈ Finset.univ.filter (fun r : Fin k => gpair r = (u0, y0)), (z r).1 (w r) =
            ∑ _r ∈ Finset.univ.filter (fun r : Fin k => w r = u0 ∧ z r = y0), y0.1 u0 := by
          have hflt : Finset.univ.filter (fun r : Fin k => gpair r = (u0, y0)) =
              Finset.univ.filter (fun r : Fin k => w r = u0 ∧ z r = y0) := by
            ext r; simp [gpair, Prod.ext_iff]
          rw [hflt]
          refine Finset.sum_congr rfl (fun r hr => ?_)
          have hrp := (Finset.mem_filter.mp hr).2
          rw [hrp.1, hrp.2]
        rw [hterm, Finset.sum_const, hw_joint u0 y0, nsmul_eq_mul]
      have hcost_N : ∑ u0 : Word T.X b.1, ∑ y0 : Y0, (N u0 y0 : ℝ) * y0.1 u0 ≤
          ((k * b.1 : ℕ) : ℝ) * (D : ℝ) := by
        calc
          ∑ u0 : Word T.X b.1, ∑ y0 : Y0, (N u0 y0 : ℝ) * y0.1 u0
              ≤ ∑ u0 : Word T.X b.1, (c u0 : ℝ) * ∑ y0 : Y0, W u0 y0 * y0.1 u0 :=
                Finset.sum_le_sum (fun u0 _ => hN_cost u0)
          _ = (k : ℝ) * ∑ u0 : Word T.X b.1, P u0 * ∑ y0 : Y0, W u0 y0 * y0.1 u0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun u0 _ => ?_)
              dsimp [P]; field [hk_pos.ne']
          _ ≤ (k : ℝ) * ((b.1 : ℝ) * (D : ℝ)) := mul_le_mul_of_nonneg_left hcost_le hk_pos.le
          _ = ((k * b.1 : ℕ) : ℝ) * (D : ℝ) := by push_cast; ring
      exact le_trans hle_z (le_trans hsum_z_eq.le hcost_N)
    · -- LDecoder when `b = 1`:
      subst hb1
      choose decL_y hdecL_y using (hdecL_of_y rfl)
      let z := (f j).1
      let decL : LDecoder T (k * (1 : ℕ+).1) := fun idx q_idx =>
        let p := finProdFinEquiv.symm idx
        decL_y (z p.1) q_idx
      refine ⟨decL, fun u hu q => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      have hw_joint : ∀ u0 y0, (Finset.univ.filter (fun r : Fin k =>
        w r = u0 ∧ z r = y0)).card = N u0 y0 :=
        (Finset.mem_filter.mp hw).2
      have hsum_split :
          ∑ idx : Fin (k * (1 : ℕ+).1), ∑ a : Fin T.A,
            (decL idx (q idx)).probs a *
              (T.c (blockWordEquiv T.X k (1 : ℕ+).1 (1 : ℕ+).2 w idx) (q idx) a : ℝ) =
          ∑ r : Fin k, ∑ a : Fin T.A,
            (decL_y (z r) (q (finProdFinEquiv (r, 0)))).probs a *
              (T.c (w r 0) (q (finProdFinEquiv (r, 0))) a : ℝ) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_eq_single 0]
        · dsimp [decL]
          rw [Equiv.symm_apply_apply, blockWordEquiv_apply]
        · intro i _ hi
          exact False.elim
            (hi (Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 pnat_one_val))))
        · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
      rw [hsum_split]
      have hle_z :
          ∑ r : Fin k, ∑ a : Fin T.A,
            (decL_y (z r) (q (finProdFinEquiv (r, 0)))).probs a *
              (T.c (w r 0) (q (finProdFinEquiv (r, 0))) a : ℝ) ≤
          ∑ r : Fin k, (z r).1 (w r) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        have h := hdecL_y (z r) (w r 0) (q (finProdFinEquiv (r, 0)))
        have heq_w : (fun _ : Fin (1 : ℕ+).1 => w r 0) = w r :=
          funext fun i =>
            congrArg (w r) (Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 pnat_one_val)).symm)
        rwa [heq_w] at h
      have hsum_z_eq : ∑ r : Fin k, (z r).1 (w r) =
          ∑ u0 : Word T.X 1, ∑ y0 : Y0, (N u0 y0 : ℝ) * y0.1 u0 := by
        let gpair : Fin k → Word T.X 1 × Y0 := fun r => (w r, z r)
        have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin k)) gpair
          (fun r => (z r).1 (w r))
        rw [← hfib, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun u0 _ => Finset.sum_congr rfl (fun y0 _ => ?_))
        have hflt : Finset.univ.filter (fun r : Fin k => gpair r = (u0, y0)) =
            Finset.univ.filter (fun r : Fin k => w r = u0 ∧ z r = y0) := by
          ext r; simp [gpair, Prod.ext_iff]
        rw [hflt]
        have hterm : ∑ r ∈ Finset.univ.filter (fun r : Fin k =>
          w r = u0 ∧ z r = y0), (z r).1 (w r) =
            ∑ _r ∈ Finset.univ.filter (fun r : Fin k => w r = u0 ∧ z r = y0), y0.1 u0 := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          have hrp := (Finset.mem_filter.mp hr).2
          rw [hrp.1, hrp.2]
        rw [hterm, Finset.sum_const, hw_joint u0 y0, nsmul_eq_mul]
      have hcost_N : ∑ u0 : Word T.X 1, ∑ y0 : Y0, (N u0 y0 : ℝ) * y0.1 u0 ≤
          ((k * 1 : ℕ) : ℝ) * (D : ℝ) := by
        calc
          ∑ u0 : Word T.X 1, ∑ y0 : Y0, (N u0 y0 : ℝ) * y0.1 u0
              ≤ ∑ u0 : Word T.X 1, (c u0 : ℝ) * ∑ y0 : Y0, W u0 y0 * y0.1 u0 :=
                Finset.sum_le_sum (fun u0 _ => hN_cost u0)
          _ = (k : ℝ) * ∑ u0 : Word T.X 1, P u0 * ∑ y0 : Y0, W u0 y0 * y0.1 u0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun u0 _ => ?_)
              dsimp [P]; field [hk_pos.ne']
          _ ≤ (k : ℝ) * (((1 : ℕ+) : ℕ) * (D : ℝ)) := mul_le_mul_of_nonneg_left hcost_le hk_pos.le
          _ = ((k * 1 : ℕ) : ℝ) * (D : ℝ) := by simp
      exact le_trans hle_z (le_trans hsum_z_eq.le hcost_N)
    · -- Size bound `K_c ≤ L_num / P_cov + 1`:
      have hceil_lt : (K_c : ℝ) < L_num / P_cov + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hL_num_pos.le hP_cov_pos.le)
      have hinv_eq : L_num / P_cov =
        L_num * ((k + 1 : ℝ) ^ (mU * mY)) * (2 : ℝ) ^ ((k : ℝ) * I_ub) := by
        dsimp [P_cov]
        have hpow_neg : ((2 : ℝ) ^ (-(k : ℝ) * I_ub))⁻¹ = (2 : ℝ) ^ ((k : ℝ) * I_ub) := by
          rw [← Real.rpow_neg (by norm_num), neg_mul, neg_neg]
        rw [div_eq_mul_inv, mul_inv, inv_inv, hpow_neg]
        ring
      linarith

private lemma block_type_exists_k (T : LossTable) (b : ℕ+) (mU mY : ℕ)
    (ε C_pi : ℝ) (hε : 0 < ε) (hC_pi_nn : 0 ≤ C_pi) :
    let C1 : ℝ := (mU * mY : ℝ) * (3 / Real.log 2)
    let C2 : ℝ := (mU * mY : ℝ) * C_pi
    ∃ k : ℕ, 0 < k ∧
      C1 / Real.sqrt (k : ℝ) + C2 / (k : ℝ) ≤ ε * (b.1 : ℝ) / 4 ∧
      (log2 (((k + 1 : ℝ) ^ (mU + mU * mY)) *
        (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1) + 1) /
        ((k : ℝ) * (b.1 : ℝ)) ≤ ε / 2 := by
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hX1 : (1 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast T.hX
    intro C1 C2
    have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
    have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
    have hlog_le_sqrt : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 2 * Real.sqrt x := fun x hx => by
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by positivity)
      have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
        have h1 : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        conv_lhs => rw [h1, Real.log_pow]
        ring
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      linarith
    -- Also `log2 z ≤ 2 * z^(1/4)`? No, `2 * Real.sqrt x / Real.log 2 / k` goes to 0 as `1 / √k`!
    -- Let `Mexp := mU + mU * mY + 2`. For any `k ≥ 1`,
    -- `(k+1)^(mU+mU*mY) * (2 + k*b*X) + 1 ≤ (k + 2 + b*X)^(mU+mU*mY+2)`:
    -- Let's choose `k` cleanly via `Nat.exists_nat_gt`!
    let Mexp : ℕ := mU + mU * mY + 2
    let Bconst : ℝ := 2 + (b.1 : ℝ) * (T.X : ℝ)
    let errB : ℝ := C1 + C2 + (Mexp : ℝ) * 4 / Real.log 2 + 4
    obtain ⟨N0, hN0⟩ :=
      exists_nat_gt ((errB / (min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2)) + Bconst + 2) ^ 2)
    let k : ℕ := N0 + 1
    have hk_pos : 0 < k := Nat.succ_pos N0
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hsqrt_gt : errB / min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) + Bconst + 2 <
      Real.sqrt (k : ℝ) := by
      have hk_gt : (errB / min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) + Bconst + 2) ^ 2 <
        (k : ℝ) := by
        have : (N0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self N0
        linarith
      have hnonneg : 0 ≤ errB / min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) + Bconst + 2 := by
        dsimp [errB, Bconst]; positivity
      rw [← Real.sqrt_sq hnonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hk_gt
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR_pos
    have hk_ge_1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      have : (2 : ℝ) < Real.sqrt (k : ℝ) := by
        have : 0 ≤ errB / min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) + Bconst := by
          dsimp [errB, Bconst]; positivity
        linarith
      linarith
    have hk_ge_sqrt : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      calc
        Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_left hk_ge_1 hsqrt_pos.le
        _ = (k : ℝ) := Real.mul_self_sqrt hkR_pos.le
    refine ⟨k, hk_pos, ?_, ?_⟩
    · have hmin_pos : 0 < min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) :=
        lt_min (by positivity) (by positivity)
      have h1 : (C1 + C2) / Real.sqrt (k : ℝ) ≤ ε * (b.1 : ℝ) / 4 := by
        have hlt : errB / min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) < Real.sqrt (k : ℝ) := by
          have : 0 ≤ Bconst + 2 := by dsimp [Bconst]; positivity
          linarith
        have herr_lt : errB / Real.sqrt (k : ℝ) < min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) :=
          (div_lt_iff₀ hsqrt_pos).mpr (by
            have h := (div_lt_iff₀ hmin_pos).mp hlt
            linarith)
        have hC_le : (C1 + C2) / Real.sqrt (k : ℝ) ≤ errB / Real.sqrt (k : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
          have h1 : 0 ≤ (Mexp : ℝ) * 4 / Real.log 2 + 4 := by positivity
          dsimp [errB]; linarith
        exact le_trans (le_trans hC_le herr_lt.le) (min_le_left _ _)
      have h2 : C2 / (k : ℝ) ≤ C2 / Real.sqrt (k : ℝ) :=
        div_le_div_of_nonneg_left hC2_nn hsqrt_pos hk_ge_sqrt
      linarith [show (C1 + C2) / Real.sqrt (k : ℝ) =
        C1 / Real.sqrt (k : ℝ) + C2 / Real.sqrt (k : ℝ) by ring]
    · -- Bound `log2 (...) / (k * b) ≤ ε / 2`:
      have hk_ge_B : Bconst ≤ (k : ℝ) := le_trans (by
        have : 0 ≤ errB / min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) := by
          dsimp [errB]; positivity
        linarith) (le_trans hsqrt_gt.le hk_ge_sqrt)
      have hlogX_le_X : Real.log (T.X : ℝ) ≤ (T.X : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr T.hX : (0 : ℝ) < (T.X : ℝ))
        linarith
      have hlin_le : 1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1 ≤ (k : ℝ) * Bconst := by
        have hbX_le : (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) ≤
          (k : ℝ) * ((b.1 : ℝ) * (T.X : ℝ)) := by
          have : (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) =
            (k : ℝ) * ((b.1 : ℝ) * Real.log (T.X : ℝ)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogX_le_X
            hb_pos.le) hkR_pos.le
        have h1_le_k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        dsimp [Bconst]
        nlinarith
      have hpoly_ub :
          ((k + 1 : ℝ) ^ (mU + mU * mY)) * (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1 ≤
            2 * (2 * (k : ℝ)) ^ Mexp := by
        have hk1_le : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          linarith
        have hkB_le : (k : ℝ) * Bconst ≤ (k : ℝ) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left hk_ge_B hkR_pos.le
        have hk2_le : (k : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 := by
          have : 0 ≤ (k : ℝ) := hkR_pos.le
          nlinarith
        have hterm1 : ((k + 1 : ℝ) ^ (mU + mU * mY)) *
          (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) ≤
            (2 * (k : ℝ)) ^ (mU + mU * mY) * (2 * (k : ℝ)) ^ 2 := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hk1_le _)
            (le_trans hlin_le (le_trans hkB_le hk2_le)) (by positivity) (by positivity)
        have hpow_eq : (2 * (k : ℝ)) ^ (mU + mU * mY) * (2 * (k : ℝ)) ^ 2 = (2 * (k : ℝ)) ^ Mexp :=
          by
          dsimp [Mexp]; rw [← pow_add]
        have hpow_ge1 : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ Mexp := by
          have : (1 : ℝ) ≤ 2 * (k : ℝ) := by
            linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_pos]
          exact one_le_pow₀ this
        linarith
      have hlog_lhs_pos : 0 < ((k + 1 : ℝ) ^ (mU + mU * mY)) *
          (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1 := by
        have : 0 ≤ Real.log (T.X : ℝ) := Real.log_nonneg hX1
        positivity
      have hlog_ub : log2 (((k + 1 : ℝ) ^ (mU + mU * mY)) *
          (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1) ≤
          (Mexp : ℝ) * 4 * Real.sqrt (k : ℝ) / Real.log 2 + 1 := by
        have h1 := log2_le_log2 hlog_lhs_pos hpoly_ub
        have h2k_pos : 0 < 2 * (k : ℝ) := by positivity
        rw [log2_mul_add (by norm_num) (pow_pos h2k_pos Mexp), log2_two,
          log2_pow_eq h2k_pos Mexp] at h1
        have hlog2k : log2 (2 * (k : ℝ)) ≤ 4 * Real.sqrt (k : ℝ) / Real.log 2 := by
          unfold log2
          have h2k_ge1 : 1 ≤ 2 * (k : ℝ) := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
            linarith
          have hls := hlog_le_sqrt (2 * (k : ℝ)) h2k_ge1
          have hrt2 : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          have hrt_prod : Real.sqrt (2 * (k : ℝ)) ≤ 2 * Real.sqrt (k : ℝ) := by
            rw [Real.sqrt_mul (by norm_num)]
            exact mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _)
          have hlog_le : Real.log (2 * (k : ℝ)) ≤ 4 * Real.sqrt (k : ℝ) := by linarith
          exact div_le_div_of_nonneg_right hlog_le log_two_pos.le
        have hM_mul : (Mexp : ℝ) * log2 (2 * (k : ℝ)) ≤
          (Mexp : ℝ) * (4 * Real.sqrt (k : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog2k (Nat.cast_nonneg _)
        have hM_eq : (Mexp : ℝ) * (4 * Real.sqrt (k : ℝ) / Real.log 2) =
            (Mexp : ℝ) * 4 * Real.sqrt (k : ℝ) / Real.log 2 := by ring
        linarith
      have hmin_pos : 0 < min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) :=
        lt_min (by positivity) (by positivity)
      have hlt_err : errB / Real.sqrt (k : ℝ) < ε * (b.1 : ℝ) / 2 := by
        have hlt : errB / min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) < Real.sqrt (k : ℝ) := by
          have : 0 ≤ Bconst + 2 := by dsimp [Bconst]; positivity
          linarith
        have h1 : errB / Real.sqrt (k : ℝ) < min (ε * (b.1 : ℝ) / 4) (ε * (b.1 : ℝ) / 2) :=
          (div_lt_iff₀ hsqrt_pos).mpr (by
            have h := (div_lt_iff₀ hmin_pos).mp hlt
            linarith)
        exact lt_of_lt_of_le h1 (min_le_right _ _)
      have hnum_le : log2 (((k + 1 : ℝ) ^ (mU + mU * mY)) *
          (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1) + 1 ≤
          errB * Real.sqrt (k : ℝ) := by
        have h1 : (Mexp : ℝ) * 4 * Real.sqrt (k : ℝ) / Real.log 2 + 2 ≤
            (errB) * Real.sqrt (k : ℝ) := by
          have heq : (Mexp : ℝ) * 4 * Real.sqrt (k : ℝ) / Real.log 2 =
              ((Mexp : ℝ) * 4 / Real.log 2) * Real.sqrt (k : ℝ) := by ring
          rw [heq]
          have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) :=
            Real.one_le_sqrt.mpr (by exact_mod_cast hk_pos)
          have h2 : 2 ≤ 4 * Real.sqrt (k : ℝ) := by linarith only [hsqrt1]
          have h3 : ((Mexp : ℝ) * 4 / Real.log 2) * Real.sqrt (k : ℝ) + 4 * Real.sqrt (k : ℝ) ≤
              errB * Real.sqrt (k : ℝ) := by
            have hCnn : 0 ≤ C1 + C2 := by positivity
            have h1' : (Mexp : ℝ) * 4 / Real.log 2 + 4 ≤ errB := by
              dsimp [errB]; linarith only [hCnn]
            calc ((Mexp : ℝ) * 4 / Real.log 2) * Real.sqrt (k : ℝ) + 4 * Real.sqrt (k : ℝ)
                = ((Mexp : ℝ) * 4 / Real.log 2 + 4) * Real.sqrt (k : ℝ) :=
                  (add_mul _ _ _).symm
              _ ≤ errB * Real.sqrt (k : ℝ) :=
                  mul_le_mul_of_nonneg_right h1' hsqrt_pos.le
          linarith only [h2, h3]
        linarith
      calc
        (log2 (((k + 1 : ℝ) ^ (mU + mU * mY)) *
            (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1) + 1) / ((k : ℝ) * (b.1 : ℝ))
            ≤ (errB * Real.sqrt (k : ℝ)) / ((k : ℝ) * (b.1 : ℝ)) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = (errB / Real.sqrt (k : ℝ)) / (b.1 : ℝ) := by
            have hk_sq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
              (Real.mul_self_sqrt hkR_pos.le).symm
            calc (errB * Real.sqrt (k : ℝ)) / ((k : ℝ) * (b.1 : ℝ))
                = (errB * Real.sqrt (k : ℝ)) /
                    ((Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (b.1 : ℝ)) := by
                  conv_lhs => rhs; rw [hk_sq]
              _ = (errB / Real.sqrt (k : ℝ)) / (b.1 : ℝ) := by
                  have hmul : (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (b.1 : ℝ) =
                      (Real.sqrt (k : ℝ) * (b.1 : ℝ)) * Real.sqrt (k : ℝ) := by ring
                  rw [hmul, mul_div_mul_right _ _ hsqrt_pos.ne', ← div_div]
        _ ≤ (ε * (b.1 : ℝ) / 2) / (b.1 : ℝ) :=
            div_le_div_of_nonneg_right hlt_err.le hb_pos.le
        _ = ε / 2 := by rw [div_right_comm, mul_div_cancel_right₀ _ hb_pos.ne']

private lemma block_type_card_sum_fin {ι : Type*} [Fintype ι] (K : ι → ℕ) :
    (Fintype.card (Σ c : ι, Fin (K c)) : ℝ) = ∑ c : ι, (K c : ℝ) := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun c _ => by rw [Fintype.card_fin])

private lemma block_type_single_term_ub (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 < D)
    {ε C_pi : ℝ} (hε : 0 < ε) (_hC_pi_nn : 0 ≤ C_pi)
    {mU mY k : ℕ} (hk_err1 : (mU * mY : ℝ) * (3 / Real.log 2) / Real.sqrt (k : ℝ) +
      (mU * mY : ℝ) * C_pi / (k : ℝ) ≤ ε * (b.1 : ℝ) / 4)
    {Kc_val : ℝ}
    (hKc_ub : Kc_val ≤ (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) *
      ((k + 1 : ℝ) ^ (mU * mY)) *
      (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 4 +
        ((mU * mY : ℝ) * (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ))))) + 1) :
    Kc_val ≤ ((1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) * ((k + 1 : ℝ) ^ (mU * mY)) + 1) *
      (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) := by
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hX1 : (1 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast T.hX
  have herr_le : (mU * mY : ℝ) * (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ)) ≤
      ε * (b.1 : ℝ) / 4 := by
    have : (mU * mY : ℝ) * (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ)) =
        (mU * mY : ℝ) * (3 / Real.log 2) / Real.sqrt (k : ℝ) +
        (mU * mY : ℝ) * C_pi / (k : ℝ) := by ring
    linarith
  have hpow_le_2 : (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 4 +
      ((mU * mY : ℝ) * (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ))))) ≤
      (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) := by
    refine Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hR := R_b_nonneg T b D hD.le
    positivity
  have hlog_nn : 0 ≤ Real.log (T.X : ℝ) := Real.log_nonneg hX1
  have hA_nn : 0 ≤ (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) *
      ((k + 1 : ℝ) ^ (mU * mY)) := by positivity
  have hstep1 : Kc_val ≤ (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) *
      ((k + 1 : ℝ) ^ (mU * mY)) *
      (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) + 1 :=
    le_trans hKc_ub (add_le_add_left (mul_le_mul_of_nonneg_left hpow_le_2 hA_nn) 1)
  calc
    Kc_val ≤ (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) *
        ((k + 1 : ℝ) ^ (mU * mY)) *
        (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) + 1 := hstep1
    _ ≤ (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) *
        ((k + 1 : ℝ) ^ (mU * mY)) *
        (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) +
        1 * (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) :=
        add_le_add_right (by simpa using hpow_ge1) _
    _ = _ := by ring

private lemma block_type_agg_bound (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 < D)
    {ε : ℝ} (_hε : 0 < ε) {mU mY k K_total Types_card : ℕ}
    (hk_pos : 0 < k) (hK_total_ge1 : 1 ≤ K_total)
    (hk_err2 : (log2 (((k + 1 : ℝ) ^ (mU + mU * mY)) *
      (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1) + 1) /
      ((k : ℝ) * (b.1 : ℝ)) ≤ ε / 2)
    (hTypes_card : (Types_card : ℝ) ≤ (k + 1 : ℝ) ^ mU)
    (hK_sum_ub : (K_total : ℝ) ≤ (Types_card : ℝ) *
      (((1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) * ((k + 1 : ℝ) ^ (mU * mY)) + 1) *
        (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)))) :
    log2 (K_total : ℝ) / ((k * b.1 : ℕ) : ℝ) ≤ R_b T b D / (b.1 : ℝ) + ε := by
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hX1 : (1 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast T.hX
  have hlog_nn : 0 ≤ Real.log (T.X : ℝ) := Real.log_nonneg hX1
  have hK_total_ub : (K_total : ℝ) ≤
      ((k + 1 : ℝ) ^ (mU + mU * mY) * (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1) *
      (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) := by
    have hR := R_b_nonneg T b D hD.le
    calc
      (K_total : ℝ)
          ≤ (Types_card : ℝ) *
            (((1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) * ((k + 1 : ℝ) ^ (mU * mY)) + 1) *
              (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2))) := hK_sum_ub
      _ ≤ (k + 1 : ℝ) ^ mU *
            (((1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) * ((k + 1 : ℝ) ^ (mU * mY)) + 1) *
              (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right hTypes_card (by positivity)
      _ ≤ ((k + 1 : ℝ) ^ (mU + mU * mY) *
              (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1) *
            (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hpow_add : (k + 1 : ℝ) ^ mU * ((k + 1 : ℝ) ^ (mU * mY)) =
              (k + 1 : ℝ) ^ (mU + mU * mY) := by rw [← pow_add]
            have hpoly_ge1 : (k + 1 : ℝ) ^ mU ≤ (k + 1 : ℝ) ^ (mU + mU * mY) :=
              pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)
            calc
              (k + 1 : ℝ) ^ mU *
                ((1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) * ((k + 1 : ℝ) ^ (mU * mY)) + 1)
                  = (k + 1 : ℝ) ^ (mU + mU * mY) * (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) +
                      (k + 1 : ℝ) ^ mU * 1 := by rw [← hpow_add]; ring
              _ ≤ (k + 1 : ℝ) ^ (mU + mU * mY) * (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) +
                    (k + 1 : ℝ) ^ (mU + mU * mY) * 1 + 1 := by linarith
              _ = (k + 1 : ℝ) ^ (mU + mU * mY) *
                  (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1 := by ring
  have hK_pos : (0 : ℝ) < (K_total : ℝ) := by exact_mod_cast hK_total_ge1
  have hpoly_pos : 0 < (k + 1 : ℝ) ^ (mU + mU * mY) *
      (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1 := by positivity
  have h2_pos : 0 < (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlog := log2_le_log2 hK_pos hK_total_ub
  rw [log2_mul_add hpoly_pos h2_pos, log2_two_rpow] at hlog
  have hkb_pos : (0 : ℝ) < ((k * b.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (mul_pos hk_pos b.2)
  have hkb_eq : ((k * b.1 : ℕ) : ℝ) = (k : ℝ) * (b.1 : ℝ) := by push_cast; rfl
  rw [div_le_iff₀ hkb_pos]
  have hk_div : ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) =
      ((k * b.1 : ℕ) : ℝ) * (R_b T b D / (b.1 : ℝ) + ε / 2) := by
    rw [hkb_eq]; field_simp [hb_pos.ne']
  have hpoly_le : log2 ((k + 1 : ℝ) ^ (mU + mU * mY) *
      (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1) ≤
      ((k * b.1 : ℕ) : ℝ) * (ε / 2) := by
    have h1 : log2 ((k + 1 : ℝ) ^ (mU + mU * mY) *
        (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ) + 1) + 1) ≤
        ((k : ℝ) * (b.1 : ℝ)) * (ε / 2) := by
      have hkbR : (0 : ℝ) < (k : ℝ) * (b.1 : ℝ) := by positivity
      have hk_err2' := (div_le_iff₀ hkbR).mp hk_err2
      linarith
    rwa [hkb_eq]
  linarith

/-- Core block type-covering engine returning `K_J` (and `K_L` when `b = 1`) upper bound. -/
theorem block_type_covering_bound (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 < D) :
    R_J T D hD.le ≤ R_b T b D / (b.1 : ℝ) ∧
    (b = 1 → R_L T D hD.le ≤ R_b T 1 D) := by
  classical
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  suffices hε_all : ∀ ε : ℝ, 0 < ε →
      R_J T D hD.le ≤ R_b T b D / (b.1 : ℝ) + ε ∧
      (b = 1 → R_L T D hD.le ≤ R_b T 1 D + ε) by
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 := (hε_all ((R_J T D hD.le - R_b T b D / (b.1 : ℝ)) / 2) (by linarith)).1
      linarith
    · intro hb1
      subst hb1
      by_contra hlt
      push Not at hlt
      have h1 := (hε_all ((R_L T D hD.le - R_b T 1 D) / 2) (by linarith)).2 rfl
      linarith
  intro ε hε
  obtain ⟨Y0, hY0_ne, η_min, hη_min_pos, hY0_sub, hY0_chan⟩ :=
    exists_channel_R_b T b hD (ε := ε * (b.1 : ℝ) / 4) (by positivity)
  have hη_min_le : η_min ≤ 1 := by
    obtain ⟨W0, π0, _, hπ0_lb, hπ0_sum, _, _⟩ :=
      hY0_chan (fun u => if u = (word_nonempty T b).some then 1 else 0) (isProbDist_dirac _)
    let y0 : Y0 := ⟨hY0_ne.choose, hY0_ne.choose_spec⟩
    have h1 : π0 y0 ≤ ∑ y : Y0, π0 y :=
      Finset.single_le_sum (fun y _ => le_trans hη_min_pos.le (hπ0_lb y)) (Finset.mem_univ y0)
    linarith [hπ0_lb y0]
  let C_pi : ℝ := -log2 η_min
  have hC_pi_nn : 0 ≤ C_pi := by
    dsimp [C_pi]; rw [neg_nonneg]; exact log2_nonpos hη_min_pos.le hη_min_le
  have : Nonempty Y0 := ⟨⟨hY0_ne.choose, hY0_ne.choose_spec⟩⟩
  have hdecJ_of_y : ∀ y : Y0, ∃ dec : JDecoder T b.1, ∀ u q,
      (∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ y.1 u :=
    fun y => jdecoder_exists_of_upperVector T b y.1 (hY0_sub y.1 y.2)
  choose decJ_y hdecJ_y using hdecJ_of_y
  have hdecL_of_y : b = 1 → ∀ y : Y0, ∃ dec : Fin T.Q → Simplex T.A T.hA, ∀ x q,
      (∑ a : Fin T.A, (dec q).probs a * (T.c x q a : ℝ)) ≤ y.1 (fun _ => x) := by
    intro hb1 y
    subst hb1
    exact ldecoder_exists_of_one_upperVector T (fun x => y.1 (fun _ => x)) (by
      let z0 : Fin (1 : ℕ+).1 := ⟨0, PNat.pos 1⟩
      have hy_eq : (fun u : Word T.X (1 : ℕ+).1 => y.1 (fun _ => u z0)) = y.1 :=
        funext fun u => congrArg y.1 (funext fun i =>
          congrArg u (Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 pnat_one_val)).symm))
      have hsub := hY0_sub y.1 y.2
      rw [← hy_eq] at hsub
      exact hsub)
  let mU : ℕ := Fintype.card (Word T.X b.1)
  let mY : ℕ := Fintype.card Y0
  obtain ⟨k, hk_pos, hk_err1, hk_err2⟩ := block_type_exists_k T b mU mY ε C_pi hε hC_pi_nn
  let Types : Finset (Word T.X b.1 → Fin (k + 1)) :=
    Finset.univ.filter (fun c => ∑ u : Word T.X b.1, (c u).1 = k)
  have hTypes_ne : Types.Nonempty := by
    let u0 : Word T.X b.1 := (word_nonempty T b).some
    let c0 : Word T.X b.1 → Fin (k + 1) := fun u => if u = u0 then ⟨k, Nat.lt_succ_self k⟩ else 0
    refine ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Finset.sum_eq_single u0]
    · simp [c0]
    · intro u _ hu; simp [c0, hu]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ u0))
  have hTypes_card : (Types.card : ℝ) ≤ (k + 1 : ℝ) ^ mU := by
    have h1 : Types.card ≤ Fintype.card (Word T.X b.1 → Fin (k + 1)) := Finset.card_le_univ _
    have h2 : Fintype.card (Word T.X b.1 → Fin (k + 1)) = (k + 1) ^ mU := by
      rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast (h2 ▸ h1)
  have hper_type : ∀ c : Types, ∃ (K_c : ℕ) (cov : Fin K_c → Finset (Fin k → Word T.X b.1)),
      1 ≤ K_c ∧
      (∀ w ∈ Finset.univ.filter (fun w => ∀ u, (Finset.univ.filter (fun r =>
        w r = u)).card = (c.1 u).1),
        ∃ j, w ∈ cov j) ∧
      (∀ j, ∃ dec : JDecoder T (k * b.1), IsJFeasible T ⟨k * b.1, mul_pos hk_pos b.2⟩ D
        (Finset.image (blockWordEquiv T.X k b.1 b.2) (cov j)) dec) ∧
      (b = 1 → ∀ j, ∃ dec : LDecoder T (k * b.1), IsLFeasible T ⟨k * b.1, mul_pos hk_pos b.2⟩ D
        (Finset.image (blockWordEquiv T.X k b.1 b.2) (cov j)) dec) ∧
      (K_c : ℝ) ≤ (1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) *
        ((k + 1 : ℝ) ^ (mU * mY)) *
        (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 4 +
          ((mU * mY : ℝ) * (3 / Real.log 2 / Real.sqrt (k : ℝ) + C_pi / (k : ℝ))))) + 1 :=
    fun c => block_single_type_cover T b hD ε hε Y0 η_min hη_min_pos hY0_sub hY0_chan
      C_pi rfl hC_pi_nn decJ_y hdecJ_y hdecL_of_y k hk_pos (fun u => (c.1 u).1)
      (Finset.mem_filter.mp c.2).2
  choose K_c cov_c hKc_ge1 hKc_cov hKc_J hKc_L hKc_ub using hper_type
  let Idx := Σ c : Types, Fin (K_c c)
  let K_total : ℕ := Fintype.card Idx
  have hK_total_ge1 : 1 ≤ K_total := by
    let c0 : Types := ⟨hTypes_ne.choose, hTypes_ne.choose_spec⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨c0, ⟨0, hKc_ge1 c0⟩⟩⟩
  let eIdx : Fin K_total ≃ Idx := (Fintype.equivFin Idx).symm
  let kb : ℕ+ := ⟨k * b.1, mul_pos hk_pos b.2⟩
  let fullCov : Fin K_total → Finset (Word T.X kb.1) := fun j =>
    Finset.image (blockWordEquiv T.X k b.1 b.2) (cov_c (eIdx j).1 (eIdx j).2)
  have hfull_cov : ∀ u : Word T.X kb.1, ∃ j : Fin K_total, u ∈ fullCov j := by
    intro u
    let w : Fin k → Word T.X b.1 := (blockWordEquiv T.X k b.1 b.2).symm u
    let cw : Word T.X b.1 → Fin (k + 1) := fun x =>
      ⟨(Finset.univ.filter (fun r => w r = x)).card,
        Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))⟩
    have hcw_mem : cw ∈ Types := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpart : (Finset.univ : Finset (Fin k)) =
          Finset.biUnion Finset.univ (fun x : Word T.X b.1 => Finset.univ.filter (fun r =>
            w r = x)) := by
        ext r; simp
      calc
        ∑ x : Word T.X b.1, (cw x).1
            = ∑ x : Word T.X b.1, (Finset.univ.filter (fun r : Fin k => w r = x)).card := rfl
        _ = (Finset.biUnion Finset.univ (fun x : Word T.X b.1 =>
              Finset.univ.filter (fun r : Fin k => w r = x))).card := by
            rw [Finset.card_biUnion]
            intro x1 _ x2 _ hx
            rw [Function.onFun, Finset.disjoint_left]
            intro r hr1 hr2
            simp only [Finset.mem_filter] at hr1 hr2
            exact hx (hr1.2.symm.trans hr2.2)
        _ = (Finset.univ : Finset (Fin k)).card := by rw [← hpart]
        _ = k := Finset.card_fin k
    let cSub : Types := ⟨cw, hcw_mem⟩
    have hw_mem : w ∈ Finset.univ.filter (fun w' =>
        ∀ x, (Finset.univ.filter (fun r => w' r = x)).card = (cSub.1 x).1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => rfl⟩
    obtain ⟨j0, hj0⟩ := hKc_cov cSub w hw_mem
    refine ⟨eIdx.symm ⟨cSub, j0⟩, ?_⟩
    dsimp [fullCov]
    rw [Equiv.apply_symm_apply]
    refine Finset.mem_image.mpr ⟨w, hj0, ?_⟩
    exact (blockWordEquiv T.X k b.1 b.2).apply_symm_apply u
  have hK_sum_ub : (K_total : ℝ) ≤ (Types.card : ℝ) *
      (((1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) * ((k + 1 : ℝ) ^ (mU * mY)) + 1) *
        (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2))) := by
    have hcard_sum : (K_total : ℝ) = ∑ c : Types, (K_c c : ℝ) :=
      block_type_card_sum_fin K_c
    have hKc_each : ∀ c : Types, (K_c c : ℝ) ≤
        ((1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) * ((k + 1 : ℝ) ^ (mU * mY)) + 1) *
        (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) :=
      fun c => block_type_single_term_ub T b hD hε hC_pi_nn hk_err1 (hKc_ub c)
    rw [hcard_sum]
    calc
      ∑ c : Types, (K_c c : ℝ)
          ≤ ∑ _c : Types,
            ((1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) * ((k + 1 : ℝ) ^ (mU * mY)) + 1) *
              (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2)) :=
            Finset.sum_le_sum (fun c _ => hKc_each c)
      _ = (Types.card : ℝ) *
          (((1 + (k : ℝ) * (b.1 : ℝ) * Real.log (T.X : ℝ)) * ((k + 1 : ℝ) ^ (mU * mY)) + 1) *
            (2 : ℝ) ^ ((k : ℝ) * (R_b T b D + ε * (b.1 : ℝ) / 2))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hlogK_bound : log2 (K_total : ℝ) / (kb.1 : ℝ) ≤ R_b T b D / (b.1 : ℝ) + ε :=
    block_type_agg_bound T b hD hε hk_pos hK_total_ge1 hk_err2 hTypes_card hK_sum_ub
  constructor
  · have hKJ_le : K_J T kb D hD.le ≤ K_total := by
      have hfeasJ : HasJCoverSize T kb D K_total :=
        ⟨hK_total_ge1, fullCov, hfull_cov, fun j => hKc_J (eIdx j).1 (eIdx j).2⟩
      have hspec : ∃ K ≤ T.X ^ kb.1, HasJCoverSize T kb D K := by
        by_cases hle : K_total ≤ T.X ^ kb.1
        · exact ⟨K_total, hle, hfeasJ⟩
        · exact exists_exact_J_cover T kb D hD.le
      -- Actually `Nat.find_min'` directly uses `K_J_spec` vs `exact_cover`:
      by_cases hle : K_total ≤ T.X ^ kb.1
      · exact Nat.find_min' (exists_exact_J_cover T kb D hD.le) ⟨hle, hfeasJ⟩
      · exact le_trans (K_J_spec T kb D hD.le).1 (le_of_not_ge hle)
    have hRJ_le : R_J T D hD.le ≤ log2 (K_J T kb D hD.le : ℝ) / (kb.1 : ℝ) :=
      ciInf_le ⟨0, by
        rintro _ ⟨kb', rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T kb' D hD.le))
          (Nat.cast_nonneg _)⟩ kb
    have hlog_le : log2 (K_J T kb D hD.le : ℝ) / (kb.1 : ℝ) ≤ log2 (K_total : ℝ) / (kb.1 : ℝ) :=
      div_le_div_of_nonneg_right (log2_le_log2 (by exact_mod_cast K_J_ge_one T kb D hD.le)
        (by exact_mod_cast hKJ_le)) (Nat.cast_nonneg _)
    linarith
  · intro hb1
    have hKL_le : K_L T kb D hD.le ≤ K_total := by
      have hfeasL : HasLCoverSize T kb D K_total :=
        ⟨hK_total_ge1, fullCov, hfull_cov, fun j => hKc_L (eIdx j).1 hb1 (eIdx j).2⟩
      by_cases hle : K_total ≤ T.X ^ kb.1
      · exact Nat.find_min' (exists_exact_L_cover T kb D hD.le) ⟨hle, hfeasL⟩
      · exact le_trans (K_L_spec T kb D hD.le).1 (le_of_not_ge hle)
    have hRL_le : R_L T D hD.le ≤ log2 (K_L T kb D hD.le : ℝ) / (kb.1 : ℝ) :=
      ciInf_le ⟨0, by
        rintro _ ⟨kb', rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_L_ge_one T kb' D hD.le))
          (Nat.cast_nonneg _)⟩ kb
    have hlog_le : log2 (K_L T kb D hD.le : ℝ) / (kb.1 : ℝ) ≤ log2 (K_total : ℝ) / (kb.1 : ℝ) :=
      div_le_div_of_nonneg_right (log2_le_log2 (by exact_mod_cast K_L_ge_one T kb D hD.le)
        (by exact_mod_cast hKL_le)) (Nat.cast_nonneg _)
    subst hb1
    simp only [pnat_one_val, Nat.cast_one, div_one] at hlogK_bound
    linarith

theorem R_J_le_R_b_div (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 < D) :
    R_J T D hD.le ≤ R_b T b D / (b.1 : ℝ) :=
  (block_type_covering_bound T b hD).1

theorem R_L_le_R_1 (T : LossTable) {D : ℚ} (hD : 0 < D) :
    R_L T D hD.le ≤ R_b T 1 D :=
  (block_type_covering_bound T 1 hD).2 rfl

end TypeCoveringBridge





/-! ## Section 4: Single-Price Conflict Graph Formula (Theorem G, §9.1) -/

section TheoremG

lemma finset_mul_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    c * s.sup' hs f = s.sup' hs (fun x => c * f x) := by
  apply le_antisymm
  · obtain ⟨x0, hx0, heq⟩ := Finset.exists_mem_eq_sup' hs f
    rw [heq]
    exact Finset.le_sup' (fun x => c * f x) hx0
  · refine Finset.sup'_le hs _ (fun x hx => ?_)
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc

private lemma conflict_graph_tensor_ineq_two_valued {n : ℕ} (hn : 0 < n)
    (edge : Fin n → Fin n → Bool) (hsymm : ∀ i j, edge i j = edge j i)
    (w : Fin n → ℝ) (t : ℝ) (ht : 2 ≤ t) (hw0 : ∀ i, 0 ≤ w i)
    (hcov : ∀ S : Finset (Fin n), (∀ i ∈ S, ∀ j ∈ S, edge i j = false) →
      (t - 1) * (∑ i ∈ S, w i) ≤
        ∑ y ∈ Finset.univ.filter (fun y => ∃ i ∈ S, edge i y = true), w y)
    (T : ℝ) (hT : 1 ≤ T) (a b : Fin n → ℝ)
    (ha_two : ∀ i, a i = T⁻¹ ∨ a i = 1) (ha_max : ∃ i0, a i0 = 1)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1) (hb_max : ∃ j0, b j0 = 1) :
    let V : ℝ := max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1)))
    let A : Fin n → ℝ := fun y =>
      Finset.univ.sup' (fin_univ_nonempty hn) (fun i => a i * if edge i y = true then T else 1)
    let B : Fin n → ℝ := fun y =>
      Finset.univ.sup' (fin_univ_nonempty hn) (fun j => b j * if j = y then 1 else T⁻¹)
    ∑ i, w i * a i * b i ≤ V * ∑ y, w y * A y * B y := by
  intro V A B
  classical
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hr1 : 1 ≤ t - 1 := by linarith
  have hV_ge_inv : T⁻¹ ≤ V := le_max_left _ _
  have hV_ge_br : (1 + (t - 1) / T ^ 2) / (1 + (t - 1)) ≤ V := le_max_right _ _
  have hV_le_one : V ≤ 1 := by
    apply max_le
    · rw [inv_le_one_iff₀]; exact Or.inr hT
    · rw [div_le_one (by linarith)]
      have hsq1 : 1 ≤ T ^ 2 := one_le_pow₀ hT
      have hdiv : (t - 1) / T ^ 2 ≤ t - 1 :=
        div_le_self (by linarith) hsq1
      linarith
  have hV_nn : 0 ≤ V := le_trans (inv_nonneg.mpr hT_pos.le) hV_ge_inv
  have hVT : 1 ≤ V * T := by
    calc (1 : ℝ) = T⁻¹ * T := (inv_mul_cancel₀ hT_pos.ne').symm
      _ ≤ V * T := mul_le_mul_of_nonneg_right hV_ge_inv hT_pos.le
  have hV_rel : 1 - V ≤ (t - 1) * (V - T⁻¹ ^ 2) := by
    have h1r_pos : 0 < 1 + (t - 1) := by linarith
    have hmul : 1 + (t - 1) / T ^ 2 ≤ V * (1 + (t - 1)) :=
      (div_le_iff₀ h1r_pos).mp hV_ge_br
    have hsq : T⁻¹ ^ 2 = 1 / T ^ 2 := by rw [inv_eq_one_div, div_pow, one_pow]
    have hdiv_eq : (t - 1) * (1 / T ^ 2) = (t - 1) / T ^ 2 := by ring
    rw [hsq]
    nlinarith [hmul, hdiv_eq]
  have hV_sub_nn : 0 ≤ V - T⁻¹ ^ 2 := by
    have h0 : 0 ≤ (t - 1) * (V - T⁻¹ ^ 2) := le_trans (sub_nonneg.mpr hV_le_one) hV_rel
    exact nonneg_of_mul_nonneg_right h0 (by linarith)
  let S : Finset (Fin n) := Finset.univ.filter (fun i => a i = 1)
  let NS : Finset (Fin n) := Finset.univ.filter (fun y => ∃ i ∈ S, edge i y = true)
  let I : Finset (Fin n) := S \ NS
  have hI_indep : ∀ i ∈ I, ∀ j ∈ I, edge i j = false := by
    intro i hi j hj
    have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
    have hjNS : j ∉ NS := (Finset.mem_sdiff.mp hj).2
    by_cases hij : edge i j = true
    · exfalso; exact hjNS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hiS, hij⟩)
    · exact Bool.eq_false_iff.mpr hij
  let NI : Finset (Fin n) := Finset.univ.filter (fun y => ∃ i ∈ I, edge i y = true)
  have hNI_sub : NI ⊆ NS \ S := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨_, i, hiI, hiy⟩
    have hiS : i ∈ S := (Finset.mem_sdiff.mp hiI).1
    have hiNS : i ∉ NS := (Finset.mem_sdiff.mp hiI).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, i, hiS, hiy⟩, ?_⟩
    intro hyS
    rw [hsymm i y] at hiy
    exact hiNS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, y, hyS, hiy⟩)
  have hA_ge1 : ∀ y, 1 ≤ A y := by
    intro y
    obtain ⟨i0, hi0⟩ := ha_max
    have hle : a i0 * (if edge i0 y = true then T else 1) ≤ A y :=
      Finset.le_sup' (fun i => a i * if edge i y = true then T else 1) (Finset.mem_univ i0)
    split_ifs at hle
    · rw [hi0, one_mul] at hle; exact le_trans hT hle
    · rw [hi0, mul_one] at hle; exact hle
  have hA_eq_T : ∀ y ∈ NS, A y = T := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨_, i, hiS, hiy⟩
    have hai : a i = 1 := (Finset.mem_filter.mp hiS).2
    apply le_antisymm
    · refine Finset.sup'_le (fin_univ_nonempty hn) _ (fun k _ => ?_)
      have hak : a k ≤ 1 := by
        rcases ha_two k with hk | hk
        · rw [hk, inv_le_one_iff₀]; exact Or.inr hT
        · rw [hk]
      split_ifs
      · exact mul_le_of_le_one_left hT_pos.le hak
      · rw [mul_one]; exact le_trans hak hT
    · have hle : a i * (if edge i y = true then T else 1) ≤ A y :=
        Finset.le_sup' (fun k => a k * if edge k y = true then T else 1) (Finset.mem_univ i)
      simpa [hiy, hai] using hle
  have hA_eq_1 : ∀ y ∉ NS, A y = 1 := by
    intro y hy
    apply le_antisymm _ (hA_ge1 y)
    refine Finset.sup'_le (fin_univ_nonempty hn) _ (fun k _ => ?_)
    split_ifs with he
    · have hkS : k ∉ S := fun hkS => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, k, hkS, he⟩)
      have hak : a k = T⁻¹ := by
        rcases ha_two k with h | h
        · exact h
        · exfalso; exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      rw [hak, inv_mul_cancel₀ hT_pos.ne']
    · rw [mul_one]
      rcases ha_two k with h | h
      · rw [h, inv_le_one_iff₀]; exact Or.inr hT
      · rw [h]
  have hb_le_B : ∀ y, b y ≤ B y := fun y => by
    have h := Finset.le_sup' (fun j => b j * if j = y then 1 else T⁻¹) (Finset.mem_univ y)
    have h1 : b y * (if y = y then 1 else T⁻¹) = b y := by simp
    dsimp [B]; rwa [h1] at h
  have hB_le_1 : ∀ y, B y ≤ 1 := fun y => by
    refine Finset.sup'_le (fin_univ_nonempty hn) _ (fun j _ => ?_)
    split_ifs
    · rw [mul_one]; exact hb1 j
    · have hinv1 : T⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; exact Or.inr hT
      exact le_trans (mul_le_mul_of_nonneg_left hinv1 (hb0 j)) (by rw [mul_one]; exact hb1 j)
  have hB_ge_inv : ∀ y, T⁻¹ ≤ B y := by
    intro y
    obtain ⟨j0, hj0⟩ := hb_max
    have h := Finset.le_sup' (fun j => b j * if j = y then 1 else T⁻¹) (Finset.mem_univ j0)
    split_ifs at h
    · rw [hj0, one_mul] at h
      exact le_trans (by rw [inv_le_one_iff₀]; exact Or.inr hT) h
    · rw [hj0, one_mul] at h
      exact h
  let diff : Fin n → ℝ := fun y => V * A y * B y - a y * b y
  have hpoint_I : ∀ y ∈ I, -(1 - V) ≤ diff y := by
    intro y hy
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
    have hyNS : y ∉ NS := (Finset.mem_sdiff.mp hy).2
    have hay : a y = 1 := (Finset.mem_filter.mp hyS).2
    have hAy : A y = 1 := hA_eq_1 y hyNS
    dsimp [diff]
    rw [hAy, hay, mul_one, one_mul]
    have h1 : V * B y - b y = (B y - b y) - (1 - V) * B y := by ring
    rw [h1]
    have hsub1 : 0 ≤ B y - b y := sub_nonneg.mpr (hb_le_B y)
    have hsub2 : (1 - V) * B y ≤ 1 - V :=
      mul_le_of_le_one_right (sub_nonneg.mpr hV_le_one) (hB_le_1 y)
    linarith
  have hpoint_NS_diff_S : ∀ y ∈ NS \ S, V - T⁻¹ ^ 2 ≤ diff y := by
    intro y hy
    have hyNS : y ∈ NS := (Finset.mem_sdiff.mp hy).1
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    have hay : a y = T⁻¹ := by
      rcases ha_two y with h | h
      · exact h
      · exfalso; exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
    have hAy : A y = T := hA_eq_T y hyNS
    dsimp [diff]
    rw [hAy, hay]
    have hVT_ge_inv : 0 ≤ V * T - T⁻¹ := by
      have hinv1 : T⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; exact Or.inr hT
      linarith
    have hge1 : (V * T - T⁻¹) * B y ≤ V * T * B y - T⁻¹ * b y := by
      have hmul : T⁻¹ * b y ≤ T⁻¹ * B y :=
        mul_le_mul_of_nonneg_left (hb_le_B y) (inv_nonneg.mpr hT_pos.le)
      linarith
    have hge2 : (V * T - T⁻¹) * T⁻¹ ≤ (V * T - T⁻¹) * B y :=
      mul_le_mul_of_nonneg_left (hB_ge_inv y) hVT_ge_inv
    have heq : (V * T - T⁻¹) * T⁻¹ = V - T⁻¹ ^ 2 := by
      have hmul : V * T * T⁻¹ = V := by
        rw [mul_assoc, mul_inv_cancel₀ hT_pos.ne', mul_one]
      rw [sub_mul, hmul, sq]
    linarith
  have hpoint_other : ∀ y, y ∉ I → y ∉ NS \ S → 0 ≤ diff y := by
    intro y hyI hyNS
    by_cases hyS : y ∈ S
    · have hyNS' : y ∈ NS := by
        by_contra hnot
        exact hyI (Finset.mem_sdiff.mpr ⟨hyS, hnot⟩)
      have hay : a y = 1 := (Finset.mem_filter.mp hyS).2
      have hAy : A y = T := hA_eq_T y hyNS'
      dsimp [diff]
      rw [hAy, hay, one_mul]
      have h1 : b y ≤ V * T * B y := by
        calc b y = 1 * b y := (one_mul _).symm
          _ ≤ (V * T) * B y := mul_le_mul hVT (hb_le_B y) (hb0 y) (by positivity)
      linarith
    · have hnotNS : y ∉ NS := fun h => hyNS (Finset.mem_sdiff.mpr ⟨h, hyS⟩)
      have hay : a y = T⁻¹ := by
        rcases ha_two y with h | h
        · exact h
        · exfalso; exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      have hAy : A y = 1 := hA_eq_1 y hnotNS
      dsimp [diff]
      rw [hAy, hay, mul_one]
      have h1 : T⁻¹ * b y ≤ V * B y :=
        mul_le_mul hV_ge_inv (hb_le_B y) (hb0 y) hV_nn
      linarith
  have hdisj : Disjoint I (NS \ S) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_sdiff.mp hy1).1
  have hsum_diff_nn : 0 ≤ ∑ y : Fin n, w y * diff y := by
    have hsplit :
        ∑ y : Fin n, w y * diff y =
          (∑ y ∈ I, w y * diff y) + (∑ y ∈ NS \ S, w y * diff y) +
            ∑ y ∈ Finset.univ \ (I ∪ (NS \ S)), w y * diff y := by
      have hpart := (Finset.sum_sdiff (Finset.subset_univ (I ∪ (NS \ S)))
        (f := fun y => w y * diff y)).symm
      rw [hpart, Finset.sum_union hdisj]
      ring
    have hrest_nn : 0 ≤ ∑ y ∈ Finset.univ \ (I ∪ (NS \ S)), w y * diff y := by
      refine Finset.sum_nonneg (fun y hy => ?_)
      have hnot : y ∉ I ∪ (NS \ S) := (Finset.mem_sdiff.mp hy).2
      rw [Finset.mem_union, not_or] at hnot
      exact mul_nonneg (hw0 y) (hpoint_other y hnot.1 hnot.2)
    have hI_bound : -(1 - V) * ∑ y ∈ I, w y ≤ ∑ y ∈ I, w y * diff y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun y hy => ?_)
      rw [mul_comm (-(1 - V)) (w y)]
      exact mul_le_mul_of_nonneg_left (hpoint_I y hy) (hw0 y)
    have hNI_bound : (V - T⁻¹ ^ 2) * ∑ y ∈ NI, w y ≤ ∑ y ∈ NS \ S, w y * diff y := by
      have hsub_le : ∑ y ∈ NI, w y * diff y ≤ ∑ y ∈ NS \ S, w y * diff y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hNI_sub (fun y hy _ => ?_)
        exact mul_nonneg (hw0 y) (le_trans hV_sub_nn (hpoint_NS_diff_S y hy))
      have hNI_lb : (V - T⁻¹ ^ 2) * ∑ y ∈ NI, w y ≤ ∑ y ∈ NI, w y * diff y := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun y hy => ?_)
        rw [mul_comm (V - T⁻¹ ^ 2) (w y)]
        exact mul_le_mul_of_nonneg_left (hpoint_NS_diff_S y (hNI_sub hy)) (hw0 y)
      exact le_trans hNI_lb hsub_le
    have hcovI : (t - 1) * ∑ y ∈ I, w y ≤ ∑ y ∈ NI, w y := hcov I hI_indep
    have hcov_mul : (1 - V) * ∑ y ∈ I, w y ≤ (V - T⁻¹ ^ 2) * ∑ y ∈ NI, w y := by
      calc (1 - V) * ∑ y ∈ I, w y
          ≤ ((t - 1) * (V - T⁻¹ ^ 2)) * ∑ y ∈ I, w y :=
            mul_le_mul_of_nonneg_right hV_rel (Finset.sum_nonneg (fun y _ => hw0 y))
        _ = (V - T⁻¹ ^ 2) * ((t - 1) * ∑ y ∈ I, w y) := by ring
        _ ≤ (V - T⁻¹ ^ 2) * ∑ y ∈ NI, w y :=
            mul_le_mul_of_nonneg_left hcovI hV_sub_nn
    linarith
  have hdiff_eq :
      ∑ y : Fin n, w y * diff y = V * (∑ y, w y * A y * B y) - ∑ i, w i * a i * b i := by
    calc ∑ y : Fin n, w y * (V * A y * B y - a y * b y)
        = (∑ y, V * (w y * A y * B y)) - ∑ y, w y * a y * b y := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun y _ => by ring)
      _ = V * (∑ y, w y * A y * B y) - ∑ i, w i * a i * b i := by
          rw [← Finset.mul_sum]
  linarith

private lemma conflict_graph_tensor_ineq_norm {n : ℕ} (hn : 0 < n)
    (edge : Fin n → Fin n → Bool) (hsymm : ∀ i j, edge i j = edge j i)
    (w : Fin n → ℝ) (t : ℝ) (ht : 2 ≤ t) (hw0 : ∀ i, 0 ≤ w i)
    (hcov : ∀ S : Finset (Fin n), (∀ i ∈ S, ∀ j ∈ S, edge i j = false) →
      (t - 1) * (∑ i ∈ S, w i) ≤
        ∑ y ∈ Finset.univ.filter (fun y => ∃ i ∈ S, edge i y = true), w y)
    (T : ℝ) (hT : 1 ≤ T) (a b : Fin n → ℝ)
    (ha_lo : ∀ i, T⁻¹ ≤ a i) (ha_hi : ∀ i, a i ≤ 1) (ha_max : ∃ i0, a i0 = 1)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1) (hb_max : ∃ j0, b j0 = 1) :
    let V : ℝ := max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1)))
    let A : Fin n → ℝ := fun y =>
      Finset.univ.sup' (fin_univ_nonempty hn) (fun i => a i * if edge i y = true then T else 1)
    let B : Fin n → ℝ := fun y =>
      Finset.univ.sup' (fin_univ_nonempty hn) (fun j => b j * if j = y then 1 else T⁻¹)
    ∑ i, w i * a i * b i ≤ V * ∑ y, w y * A y * B y := by
  classical
  let M_set : (Fin n → ℝ) → Finset ℝ := fun f =>
    (Finset.univ.filter (fun i => T⁻¹ < f i ∧ f i < 1)).image f
  have hrec : ∀ k : ℕ, ∀ f : Fin n → ℝ, (M_set f).card ≤ k →
      (∀ i, T⁻¹ ≤ f i) → (∀ i, f i ≤ 1) → (∃ i0, f i0 = 1) →
      let V : ℝ := max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1)))
      let A : Fin n → ℝ := fun y =>
        Finset.univ.sup' (fin_univ_nonempty hn) (fun i => f i * if edge i y = true then T else 1)
      let B : Fin n → ℝ := fun y =>
        Finset.univ.sup' (fin_univ_nonempty hn) (fun j => b j * if j = y then 1 else T⁻¹)
      ∑ i, w i * f i * b i ≤ V * ∑ y, w y * A y * B y := by
    intro k
    induction k with
    | zero =>
      intro f hcard hf_lo hf_hi hf_max
      have hM_empty : M_set f = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hf_two : ∀ i, f i = T⁻¹ ∨ f i = 1 := by
        intro i
        by_contra hnot
        rw [not_or] at hnot
        have hlt1 : T⁻¹ < f i := lt_of_le_of_ne (hf_lo i) (Ne.symm hnot.1)
        have hlt2 : f i < 1 := lt_of_le_of_ne (hf_hi i) hnot.2
        have hmem : f i ∈ M_set f :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt1, hlt2⟩, rfl⟩
        rw [hM_empty] at hmem
        exact Finset.notMem_empty _ hmem
      exact conflict_graph_tensor_ineq_two_valued hn edge hsymm w t ht hw0 hcov T hT f b
        hf_two hf_max hb0 hb1 hb_max
    | succ k ih =>
      intro f hcard hf_lo hf_hi hf_max V A B
      by_cases hM_ne : (M_set f).Nonempty
      · let u : ℝ := (M_set f).min' hM_ne
        have hu_mem : u ∈ M_set f := Finset.min'_mem (M_set f) hM_ne
        have hu_bounds : T⁻¹ < u ∧ u < 1 := by
          rcases Finset.mem_image.mp hu_mem with ⟨i, hi, hiu⟩
          rw [← hiu]
          exact (Finset.mem_filter.mp hi).2
        let M' : Finset ℝ := (M_set f).erase u
        let v : ℝ := if h' : M'.Nonempty then M'.min' h' else 1
        have huv : u < v := by
          dsimp [v]
          split_ifs with h'
          · have hv_mem : M'.min' h' ∈ M' := Finset.min'_mem M' h'
            have hne : M'.min' h' ≠ u := (Finset.mem_erase.mp hv_mem).1
            have hmemM : M'.min' h' ∈ M_set f := (Finset.mem_erase.mp hv_mem).2
            exact lt_of_le_of_ne (Finset.min'_le (M_set f) _ hmemM) hne.symm
          · exact hu_bounds.2
        have hv1 : v ≤ 1 := by
          dsimp [v]
          split_ifs with h'
          · have hv_mem : M'.min' h' ∈ M_set f :=
              (Finset.mem_erase.mp (Finset.min'_mem M' h')).2
            rcases Finset.mem_image.mp hv_mem with ⟨i, hi, heq⟩
            rw [← heq]
            exact (Finset.mem_filter.mp hi).2.2.le
          · exact le_rfl
        have hv_min : ∀ i, f i ≠ u → f i ≠ T⁻¹ → v ≤ f i := by
          intro i hfu hfT
          by_cases hf1 : f i = 1
          · rw [hf1]; exact hv1
          · have hmem : f i ∈ M' := Finset.mem_erase.mpr
              ⟨hfu, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                lt_of_le_of_ne (hf_lo i) (Ne.symm hfT), lt_of_le_of_ne (hf_hi i) hf1⟩, rfl⟩⟩
            dsimp [v]
            have hne : M'.Nonempty := ⟨f i, hmem⟩
            simp only [hne, ↓reduceDIte]
            exact Finset.min'_le M' (f i) hmem
        let lam : ℝ := (u - T⁻¹) / (v - T⁻¹)
        have hdenom_pos : 0 < v - T⁻¹ := by linarith [hu_bounds.1, huv]
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith [hu_bounds.1]) hdenom_pos.le
        have hlam1 : lam ≤ 1 := (div_le_one hdenom_pos).mpr (by linarith [huv])
        let f1 : Fin n → ℝ := fun i => if f i = u then T⁻¹ else f i
        let f2 : Fin n → ℝ := fun i => if f i = u then v else f i
        have hf1_lo : ∀ i, T⁻¹ ≤ f1 i := fun i => by
          dsimp [f1]; split_ifs <;> [exact le_rfl; exact hf_lo i]
        have hf1_hi : ∀ i, f1 i ≤ 1 := fun i => by
          dsimp [f1]; split_ifs
          · rw [inv_le_one_iff₀]; exact Or.inr hT
          · exact hf_hi i
        have hf1_max : ∃ i0, f1 i0 = 1 := by
          obtain ⟨i0, hi0⟩ := hf_max
          refine ⟨i0, ?_⟩
          dsimp [f1]; split_ifs <;> [linarith [hu_bounds.2, hi0]; exact hi0]
        have hf2_lo : ∀ i, T⁻¹ ≤ f2 i := fun i => by
          dsimp [f2]; split_ifs <;> [linarith [hu_bounds.1, huv]; exact hf_lo i]
        have hf2_hi : ∀ i, f2 i ≤ 1 := fun i => by
          dsimp [f2]; split_ifs <;> [exact hv1; exact hf_hi i]
        have hf2_max : ∃ i0, f2 i0 = 1 := by
          obtain ⟨i0, hi0⟩ := hf_max
          refine ⟨i0, ?_⟩
          dsimp [f2]; split_ifs <;> [linarith [hu_bounds.2, hi0]; exact hi0]
        have hM1_sub : M_set f1 ⊆ M' := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hib := (Finset.mem_filter.mp hi).2
          have hne_u : f i ≠ u := by
            intro heq; dsimp [f1] at hib; simp only [heq, ↓reduceIte] at hib
            exact (lt_irrefl _) hib.1
          have hfeq : f1 i = f i := by dsimp [f1]; simp only [hne_u, ↓reduceIte]
          rw [hfeq] at hib ⊢
          exact Finset.mem_erase.mpr
            ⟨hne_u, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hib⟩, rfl⟩⟩
        have hM2_sub : M_set f2 ⊆ M' := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hib := (Finset.mem_filter.mp hi).2
          by_cases hiu : f i = u
          · have hf2_eq : f2 i = v := by dsimp [f2]; simp only [hiu, ↓reduceIte]
            rw [hf2_eq] at hib ⊢
            dsimp [v] at hib ⊢
            by_cases h' : M'.Nonempty
            · simp only [h', ↓reduceDIte]
              exact Finset.min'_mem M' h'
            · simp only [h', ↓reduceDIte] at hib
              exact False.elim (lt_irrefl _ hib.2)
          · have hf2_eq : f2 i = f i := by dsimp [f2]; simp only [hiu, ↓reduceIte]
            rw [hf2_eq] at hib ⊢
            exact Finset.mem_erase.mpr
              ⟨hiu, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hib⟩, rfl⟩⟩
        have hM'_card : M'.card ≤ k := by
          have := Finset.card_erase_lt_of_mem hu_mem
          change M'.card < (M_set f).card at this
          omega
        have hih1 := ih f1 (le_trans (Finset.card_le_card hM1_sub) hM'_card) hf1_lo hf1_hi hf1_max
        have hih2 := ih f2 (le_trans (Finset.card_le_card hM2_sub) hM'_card) hf2_lo hf2_hi hf2_max
        have hf_comb : ∀ i, f i = (1 - lam) * f1 i + lam * f2 i := by
          intro i
          dsimp [f1, f2, lam]
          split_ifs with heq
          · rw [heq, one_sub_div hdenom_pos.ne']
            calc u
                = u * (v - T⁻¹) / (v - T⁻¹) := (mul_div_cancel_right₀ u hdenom_pos.ne').symm
              _ = ((v - T⁻¹ - (u - T⁻¹)) / (v - T⁻¹)) * T⁻¹ +
                    ((u - T⁻¹) / (v - T⁻¹)) * v := by ring
          · ring
        have hA_comb : ∀ y, A y =
            (1 - lam) * (Finset.univ.sup' (fin_univ_nonempty hn)
              (fun i => f1 i * if edge i y = true then T else 1)) +
            lam * (Finset.univ.sup' (fin_univ_nonempty hn)
              (fun i => f2 i * if edge i y = true then T else 1)) := by
          intro y
          have hsup_eq : ∀ (g : Fin n → ℝ), (∀ i, T⁻¹ ≤ g i) → (∀ i, g i ≤ 1) →
              (Finset.univ.sup' (fin_univ_nonempty hn)
                (fun i => g i * if edge i y = true then T else 1)) =
              if hNy : (Finset.univ.filter (fun i => edge i y = true)).Nonempty then
                T * (Finset.univ.filter (fun i => edge i y = true)).sup' hNy g
              else
                Finset.univ.sup' (fin_univ_nonempty hn) g := by
            intro g hg_lo hg_hi
            split_ifs with hNy
            · apply le_antisymm
              · refine Finset.sup'_le (fin_univ_nonempty hn) _ (fun i _ => ?_)
                split_ifs with he
                · simp only [mul_comm (g i) T]
                  exact mul_le_mul_of_nonneg_left
                    (Finset.le_sup' g (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩))
                    (by linarith)
                · rw [mul_one]
                  obtain ⟨i1, hi1⟩ := id hNy
                  have hT0 : T ≠ 0 := by linarith
                  have h1 : 1 ≤ T * g i1 := by
                    calc (1 : ℝ) = T * T⁻¹ := (mul_inv_cancel₀ hT0).symm
                      _ ≤ T * g i1 := mul_le_mul_of_nonneg_left (hg_lo i1) (by linarith)
                  have h2 : T * g i1 ≤
                      T * (Finset.univ.filter (fun i => edge i y = true)).sup' hNy g :=
                    mul_le_mul_of_nonneg_left (Finset.le_sup' g hi1) (by linarith)
                  exact le_trans (hg_hi i) (le_trans h1 h2)
              · rw [finset_mul_sup' hNy (by linarith)]
                · refine Finset.sup'_le hNy _ (fun i hi => ?_)
                  have he : edge i y = true := (Finset.mem_filter.mp hi).2
                  have hle := Finset.le_sup'
                    (fun k => g k * if edge k y = true then T else 1) (Finset.mem_univ i)
                  have h1 : T * g i = g i * (if edge i y = true then T else 1) := by
                    simp [he, mul_comm]
                  rw [h1]; exact hle
            · refine congrArg (Finset.univ.sup' (fin_univ_nonempty hn)) ?_
              ext i
              have he : ¬ (edge i y = true) :=
                fun h => hNy ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
              simp [he]
          have hsup_S : ∀ (S : Finset (Fin n)) (hS : S.Nonempty),
              S.sup' hS f = (1 - lam) * S.sup' hS f1 + lam * S.sup' hS f2 := by
            intro S hS
            obtain ⟨i_m, hi_m, hm_eq⟩ := Finset.exists_mem_eq_sup' hS f
            have hf_le_m : ∀ j ∈ S, f j ≤ f i_m := fun j hj => by
              rw [← hm_eq]; exact Finset.le_sup' f hj
            rw [hm_eq]
            by_cases hmv : v ≤ f i_m
            · have hm_ne_u : f i_m ≠ u := by linarith
              have hf1_eq : S.sup' hS f1 = f i_m := by
                apply le_antisymm
                · refine Finset.sup'_le hS _ (fun j hj => ?_)
                  dsimp [f1]; split_ifs
                  · linarith [hu_bounds.1, huv, hmv]
                  · exact hf_le_m j hj
                · have h := Finset.le_sup' f1 hi_m
                  dsimp [f1] at h; simp only [hm_ne_u, ↓reduceIte] at h; exact h
              have hf2_eq : S.sup' hS f2 = f i_m := by
                apply le_antisymm
                · refine Finset.sup'_le hS _ (fun j hj => ?_)
                  dsimp [f2]; split_ifs
                  · exact hmv
                  · exact hf_le_m j hj
                · have h := Finset.le_sup' f2 hi_m
                  dsimp [f2] at h; simp only [hm_ne_u, ↓reduceIte] at h; exact h
              rw [hf1_eq, hf2_eq]; ring
            · push Not at hmv
              have hm_le_u : f i_m = u ∨ f i_m = T⁻¹ := by
                by_contra hnot
                rw [not_or] at hnot
                exact absurd (hv_min i_m hnot.1 hnot.2) (not_le_of_gt hmv)
              rcases hm_le_u with hmu | hmT
              · have hf_all : ∀ j ∈ S, f j = u ∨ f j = T⁻¹ := by
                  intro j hj
                  by_contra hnot
                  rw [not_or] at hnot
                  have := hv_min j hnot.1 hnot.2
                  linarith [hf_le_m j hj, hmu, huv]
                have hf1_eq : S.sup' hS f1 = T⁻¹ := by
                  apply le_antisymm
                  · refine Finset.sup'_le hS _ (fun j hj => ?_)
                    dsimp [f1]; rcases hf_all j hj with h | h <;> simp [h]
                  · have h := Finset.le_sup' f1 hi_m
                    dsimp [f1] at h; simp only [hmu, ↓reduceIte] at h; exact h
                have hf2_eq : S.sup' hS f2 = v := by
                  apply le_antisymm
                  · refine Finset.sup'_le hS _ (fun j hj => ?_)
                    dsimp [f2]; rcases hf_all j hj with h | h
                    · simp [h]
                    · simp [h, (by linarith [hu_bounds.1] : T⁻¹ ≠ u)]; linarith [hu_bounds.1, huv]
                  · have h := Finset.le_sup' f2 hi_m
                    dsimp [f2] at h; simp only [hmu, ↓reduceIte] at h; exact h
                rw [hf1_eq, hf2_eq, hmu]
                dsimp [lam]; rw [one_sub_div hdenom_pos.ne']
                calc u
                    = u * (v - T⁻¹) / (v - T⁻¹) := (mul_div_cancel_right₀ u hdenom_pos.ne').symm
                  _ = ((v - T⁻¹ - (u - T⁻¹)) / (v - T⁻¹)) * T⁻¹ +
                        ((u - T⁻¹) / (v - T⁻¹)) * v := by ring
              · have hf_all : ∀ j ∈ S, f j = T⁻¹ := fun j hj =>
                  le_antisymm (by linarith [hf_le_m j hj, hmT]) (hf_lo j)
                have hf1_eq : S.sup' hS f1 = T⁻¹ := by
                  apply le_antisymm
                  · refine Finset.sup'_le hS _ (fun j hj => ?_)
                    dsimp [f1]; rw [hf_all j hj]; split_ifs <;> rfl
                  · have h := Finset.le_sup' f1 hi_m
                    dsimp [f1] at h; rw [hmT] at h; split_ifs at h <;> exact h
                have hf2_eq : S.sup' hS f2 = T⁻¹ := by
                  apply le_antisymm
                  · refine Finset.sup'_le hS _ (fun j hj => ?_)
                    dsimp [f2]; rw [hf_all j hj]
                    split_ifs <;> [linarith [hu_bounds.1]; exact le_rfl]
                  · have h := Finset.le_sup' f2 hi_m
                    dsimp [f2] at h; rw [hmT] at h
                    split_ifs at h <;> [linarith [hu_bounds.1]; exact h]
                rw [hf1_eq, hf2_eq, hmT]; ring
          dsimp [A]
          rw [hsup_eq f hf_lo hf_hi, hsup_eq f1 hf1_lo hf1_hi, hsup_eq f2 hf2_lo hf2_hi]
          split_ifs with hNy
          · rw [hsup_S _ hNy]; ring
          · exact hsup_S Finset.univ (fin_univ_nonempty hn)
        have hlhs : ∑ i, w i * f i * b i =
            (1 - lam) * ∑ i, w i * f1 i * b i + lam * ∑ i, w i * f2 i * b i := by
          calc ∑ i, w i * f i * b i
              = ∑ i, ((1 - lam) * (w i * f1 i * b i) + lam * (w i * f2 i * b i)) := by
                refine Finset.sum_congr rfl (fun i _ => ?_); rw [hf_comb i]; ring
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hrhs : V * ∑ y, w y * A y * B y =
            (1 - lam) * (V * ∑ y, w y *
              (Finset.univ.sup' (fin_univ_nonempty hn)
                (fun i => f1 i * if edge i y = true then T else 1)) * B y) +
            lam * (V * ∑ y, w y *
              (Finset.univ.sup' (fin_univ_nonempty hn)
                (fun i => f2 i * if edge i y = true then T else 1)) * B y) := by
          have hsum_A : ∑ y, w y * A y * B y =
              (1 - lam) * ∑ y, w y * (Finset.univ.sup' (fin_univ_nonempty hn)
                (fun i => f1 i * if edge i y = true then T else 1)) * B y +
              lam * ∑ y, w y * (Finset.univ.sup' (fin_univ_nonempty hn)
                (fun i => f2 i * if edge i y = true then T else 1)) * B y := by
            calc ∑ y, w y * A y * B y
                = ∑ y, ((1 - lam) * (w y * (Finset.univ.sup' (fin_univ_nonempty hn)
                    (fun i => f1 i * if edge i y = true then T else 1)) * B y) +
                    lam * (w y * (Finset.univ.sup' (fin_univ_nonempty hn)
                    (fun i => f2 i * if edge i y = true then T else 1)) * B y)) := by
                  refine Finset.sum_congr rfl (fun y _ => ?_); rw [hA_comb y]; ring
              _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hsum_A]; ring
        rw [hlhs, hrhs]
        exact add_le_add (mul_le_mul_of_nonneg_left hih1 (sub_nonneg.mpr hlam1))
          (mul_le_mul_of_nonneg_left hih2 hlam0)
      · have hM_empty : M_set f = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM_ne
        have hf_two : ∀ i, f i = T⁻¹ ∨ f i = 1 := by
          intro i
          by_contra hnot
          rw [not_or] at hnot
          have hlt1 : T⁻¹ < f i := lt_of_le_of_ne (hf_lo i) (Ne.symm hnot.1)
          have hlt2 : f i < 1 := lt_of_le_of_ne (hf_hi i) hnot.2
          have hmem : f i ∈ M_set f :=
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt1, hlt2⟩, rfl⟩
          rw [hM_empty] at hmem
          exact Finset.notMem_empty _ hmem
        exact conflict_graph_tensor_ineq_two_valued hn edge hsymm w t ht hw0 hcov T hT f b
          hf_two hf_max hb0 hb1 hb_max
  exact hrec (M_set a).card a le_rfl ha_lo ha_hi ha_max

/-- Exact single-price conflict graph vector inequality `(9.3)` (§9.1). -/
theorem conflict_graph_tensor_ineq {n : ℕ} (edge : Fin n → Fin n → Bool)
    (hsymm : ∀ i j, edge i j = edge j i) (w : Fin n → ℝ)
    (t : ℝ) (ht : 2 ≤ t) (hw0 : ∀ i, 0 ≤ w i)
    (hcov : ∀ S : Finset (Fin n), (∀ i ∈ S, ∀ j ∈ S, edge i j = false) →
      (t - 1) * (∑ i ∈ S, w i) ≤
        ∑ y ∈ Finset.univ.filter (fun y => ∃ i ∈ S, edge i y = true), w y)
    (T : ℝ) (hT : 1 ≤ T) (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (V : ℝ) (hV : V = max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1))))
    (A B : Fin n → ℝ)
    (hA : ∀ i y, a i * (if edge i y = true then T else 1) ≤ A y)
    (hB : ∀ j y, b j * (if j = y then 1 else T⁻¹) ≤ B y)
    (hAnn : ∀ y, 0 ≤ A y) (hBnn : ∀ y, 0 ≤ B y) :
    ∑ i, w i * a i * b i ≤ V * ∑ y, w y * A y * B y := by
  subst hV
  by_cases hn : 0 < n
  · have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hV_nn : 0 ≤ max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1))) :=
      le_max_of_le_left (inv_nonneg.mpr hT_pos.le)
    let M_a : ℝ := Finset.univ.sup' (fin_univ_nonempty hn) a
    let M_b : ℝ := Finset.univ.sup' (fin_univ_nonempty hn) b
    by_cases ha0 : M_a = 0
    · have ha_all0 : ∀ i, a i = 0 := fun i =>
        le_antisymm (by rw [← ha0]; exact Finset.le_sup' a (Finset.mem_univ i)) (ha i)
      have hlhs0 : ∑ i, w i * a i * b i = 0 := Finset.sum_eq_zero (fun i _ => by simp [ha_all0 i])
      rw [hlhs0]
      exact mul_nonneg hV_nn (Finset.sum_nonneg (fun y _ =>
        mul_nonneg (mul_nonneg (hw0 y) (hAnn y)) (hBnn y)))
    · by_cases hb0 : M_b = 0
      · have hb_all0 : ∀ j, b j = 0 := fun j =>
          le_antisymm (by rw [← hb0]; exact Finset.le_sup' b (Finset.mem_univ j)) (hb j)
        have hlhs0 : ∑ i, w i * a i * b i = 0 :=
          Finset.sum_eq_zero (fun i _ => by simp [hb_all0 i])
        rw [hlhs0]
        exact mul_nonneg hV_nn (Finset.sum_nonneg (fun y _ =>
          mul_nonneg (mul_nonneg (hw0 y) (hAnn y)) (hBnn y)))
      · obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty hn) a
        obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty hn) b
        have hMa_pos : 0 < M_a :=
          lt_of_le_of_ne (by rw [show M_a = a i0 from hi0]; exact ha i0) (Ne.symm ha0)
        have hMb_pos : 0 < M_b :=
          lt_of_le_of_ne (by rw [show M_b = b j0 from hj0]; exact hb j0) (Ne.symm hb0)
        let a' : Fin n → ℝ := fun i => a i / M_a
        let b' : Fin n → ℝ := fun j => b j / M_b
        let a'' : Fin n → ℝ := fun i => max T⁻¹ (a' i)
        have ha'_hi : ∀ i, a' i ≤ 1 := fun i =>
          (div_le_one hMa_pos).mpr (Finset.le_sup' a (Finset.mem_univ i))
        have ha''_lo : ∀ i, T⁻¹ ≤ a'' i := fun i => le_max_left _ _
        have ha''_hi : ∀ i, a'' i ≤ 1 := fun i =>
          max_le (by rw [inv_le_one_iff₀]; exact Or.inr hT) (ha'_hi i)
        have ha''_max : ∃ i, a'' i = 1 := by
          refine ⟨i0, ?_⟩
          have hai : a' i0 = 1 := by
            dsimp [a']; rw [← show M_a = a i0 from hi0, div_self hMa_pos.ne']
          dsimp [a'']; rw [hai]; exact max_eq_right (by rw [inv_le_one_iff₀]; exact Or.inr hT)
        have hb'_nn : ∀ j, 0 ≤ b' j := fun j => div_nonneg (hb j) hMb_pos.le
        have hb'_hi : ∀ j, b' j ≤ 1 := fun j =>
          (div_le_one hMb_pos).mpr (Finset.le_sup' b (Finset.mem_univ j))
        have hb'_max : ∃ j, b' j = 1 :=
          ⟨j0, by dsimp [b']; rw [← show M_b = b j0 from hj0, div_self hMb_pos.ne']⟩
        have hineq_norm := conflict_graph_tensor_ineq_norm hn edge hsymm w t ht hw0 hcov T hT
          a'' b' ha''_lo ha''_hi ha''_max hb'_nn hb'_hi hb'_max
        let A'' : Fin n → ℝ := fun y =>
          Finset.univ.sup' (fin_univ_nonempty hn) (fun i =>
            a'' i * if edge i y = true then T else 1)
        let B' : Fin n → ℝ := fun y =>
          Finset.univ.sup' (fin_univ_nonempty hn) (fun j => b' j * if j = y then 1 else T⁻¹)
        have hA''_le : ∀ y, M_a * A'' y ≤ A y := by
          intro y
          rw [finset_mul_sup' (fin_univ_nonempty hn) hMa_pos.le]
          refine Finset.sup'_le (fin_univ_nonempty hn) _ (fun i _ => ?_)
          have heq : M_a * (a'' i * if edge i y = true then T else 1) =
              max (M_a * T⁻¹) (a i) * if edge i y = true then T else 1 := by
            have h1 : M_a * a'' i = max (M_a * T⁻¹) (a i) := by
              dsimp [a'', a']
              rw [mul_max_of_nonneg _ _ hMa_pos.le, mul_div_cancel₀ _ hMa_pos.ne']
            rw [← mul_assoc, h1]
          rw [heq]
          have hAi0 : a i0 ≤ A y := by
            have := hA i0 y
            split_ifs at this
            · exact le_trans (le_mul_of_one_le_right (ha i0) hT) this
            · simpa using this
          split_ifs with he
          · rw [max_mul_of_nonneg _ _ hT_pos.le, mul_assoc, inv_mul_cancel₀ hT_pos.ne', mul_one]
            have hAiT : a i * T ≤ A y := by
              have := hA i y
              simp only [he, ↓reduceIte] at this
              exact this
            refine max_le ?_ hAiT
            have hMa_eq : M_a = a i0 := hi0
            rw [hMa_eq]; exact hAi0
          · rw [mul_one]
            have hAi : a i ≤ A y := by
              have := hA i y
              simp only [he, Bool.false_eq_true, ↓reduceIte, mul_one] at this
              exact this
            refine max_le ?_ hAi
            calc M_a * T⁻¹ ≤ M_a * 1 := mul_le_mul_of_nonneg_left
                  (by rw [inv_le_one_iff₀]; exact Or.inr hT) hMa_pos.le
              _ = a i0 := by rw [mul_one]; exact hi0
              _ ≤ A y := hAi0
        have hB'_le : ∀ y, M_b * B' y ≤ B y := by
          intro y
          rw [finset_mul_sup' (fin_univ_nonempty hn) hMb_pos.le]
          refine Finset.sup'_le (fin_univ_nonempty hn) _ (fun j _ => ?_)
          have heq : M_b * (b' j * if j = y then 1 else T⁻¹) =
              b j * if j = y then 1 else T⁻¹ := by
            dsimp [b']; rw [← mul_assoc, mul_div_cancel₀ _ hMb_pos.ne']
          rw [heq]; exact hB j y
        have hlhs_le : ∑ i, w i * a i * b i ≤ (M_a * M_b) * ∑ i, w i * a'' i * b' i := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun i _ => ?_)
          have ha_le : a i ≤ M_a * a'' i := by
            calc a i = M_a * a' i := by dsimp [a']; rw [mul_div_cancel₀ _ hMa_pos.ne']
              _ ≤ M_a * a'' i := mul_le_mul_of_nonneg_left (le_max_right _ _) hMa_pos.le
          have hb_eq : b i = M_b * b' i := by dsimp [b']; rw [mul_div_cancel₀ _ hMb_pos.ne']
          have hrhs_eq : (M_a * M_b) * (w i * a'' i * b' i) = w i * (M_a * a'' i) * (M_b * b' i) :=
            by
            ring
          rw [hrhs_eq, ← hb_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le (hw0 i)) (hb i)
        have hrhs_le : (M_a * M_b) * (max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1))) *
            ∑ y, w y * A'' y * B' y) ≤
            max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1))) * ∑ y, w y * A y * B y := by
          have h1 : (M_a * M_b) * (max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1))) *
              ∑ y, w y * A'' y * B' y) =
              max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1))) *
                ∑ y, w y * (M_a * A'' y) * (M_b * B' y) := by
            rw [mul_left_comm, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl (fun y _ => by ring)
          rw [h1]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => ?_)) hV_nn
          have hA''_nn : 0 ≤ M_a * A'' y := by
            have h := Finset.le_sup' (fun i => a'' i * if edge i y = true then T else 1)
              (Finset.mem_univ i0)
            have hnn : 0 ≤ a'' i0 * if edge i0 y = true then T else 1 := by positivity
            exact mul_nonneg hMa_pos.le (le_trans hnn h)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hA''_le y) (hw0 y)) (hB'_le y)
            (by
              have h :=
                Finset.le_sup' (fun j => b' j * if j = y then 1 else T⁻¹) (Finset.mem_univ j0)
              have hnn : 0 ≤ b' j0 * if j0 = y then 1 else T⁻¹ := by
                apply mul_nonneg (hb'_nn j0); split_ifs <;> positivity
              exact mul_nonneg hMb_pos.le (le_trans hnn h))
            (mul_nonneg (hw0 y) (hAnn y))
        exact le_trans hlhs_le (le_trans (mul_le_mul_of_nonneg_left hineq_norm
          (mul_nonneg hMa_pos.le hMb_pos.le)) hrhs_le)
  · have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst h0
    simp

lemma word_nonempty_nat {n : ℕ} (hn : 0 < n) (b : ℕ) :
    (Finset.univ : Finset (Word n b)).Nonempty :=
  ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩

def wordSnocEquiv (n k : ℕ) : Word n (k + 1) ≃ Word n k × Fin n where
  toFun u := (Fin.init u, u (Fin.last k))
  invFun p := Fin.snoc (α := fun _ => Fin n) p.1 p.2
  left_inv u := Fin.snoc_init_self u
  right_inv p :=
    Prod.ext
      (funext fun i => by
        dsimp [Fin.init]
        exact Fin.snoc_castSucc (α := fun _ => Fin n) p.2 p.1 i)
      (Fin.snoc_last (α := fun _ => Fin n) p.2 p.1)

lemma wordWeight_snoc {n k : ℕ} (w : Fin n → ℝ) (u' : Word n k) (i : Fin n) :
    (∏ r : Fin (k + 1), w (Fin.snoc (α := fun _ => Fin n) u' i r)) =
      (∏ r : Fin k, w (u' r)) * w i := by
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma sum_ite_snoc {n k : ℕ} (f : Fin n → Fin n → ℕ) (u' y' : Word n k) (i y : Fin n) :
    (∑ r : Fin (k + 1),
        f (Fin.snoc (α := fun _ => Fin n) u' i r)
          (Fin.snoc (α := fun _ => Fin n) y' y r)) =
      (∑ r : Fin k, f (u' r) (y' r)) + f i y := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Tensorization of `(9.3)` to arbitrary word lengths `b : ℕ` (§9.1). -/
theorem conflict_graph_tensor_word_ineq {n : ℕ} (hn : 0 < n)
    (edge : Fin n → Fin n → Bool) (hsymm : ∀ i j, edge i j = edge j i)
    (w : Fin n → ℝ) (t : ℝ) (ht : 2 ≤ t) (hw0 : ∀ i, 0 ≤ w i)
    (hcov : ∀ S : Finset (Fin n), (∀ i ∈ S, ∀ j ∈ S, edge i j = false) →
      (t - 1) * (∑ i ∈ S, w i) ≤
        ∑ y ∈ Finset.univ.filter (fun y => ∃ i ∈ S, edge i y = true), w y)
    (T : ℝ) (hT : 1 ≤ T) (b : ℕ) (a bVec : Word n b → ℝ)
    (ha : ∀ u, 0 ≤ a u) (hb : ∀ u, 0 ≤ bVec u) :
    let V : ℝ := max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1)))
    let W : Word n b → ℝ := fun u => ∏ r : Fin b, w (u r)
    let A : Word n b → ℝ := fun y =>
      Finset.univ.sup' (word_nonempty_nat hn b) (fun u =>
        a u * T ^ (∑ r : Fin b, if edge (u r) (y r) = true then (1 : ℕ) else 0))
    let B : Word n b → ℝ := fun y =>
      Finset.univ.sup' (word_nonempty_nat hn b) (fun v =>
        bVec v * T⁻¹ ^ (∑ r : Fin b, if v r = y r then (0 : ℕ) else 1))
    ∑ u, W u * a u * bVec u ≤ V ^ b * ∑ y, W y * A y * B y := by
  induction b with
  | zero =>
    intro V W A B
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hA_ge : ∀ y, a y ≤ A y := fun y => by
      have h := Finset.le_sup' (fun u : Word n 0 =>
        a u * T ^ (∑ r : Fin 0, if edge (u r) (y r) = true then (1 : ℕ) else 0))
        (Finset.mem_univ y)
      dsimp [A]; simpa using h
    have hB_ge : ∀ y, bVec y ≤ B y := fun y => by
      have h := Finset.le_sup' (fun v : Word n 0 =>
        bVec v * T⁻¹ ^ (∑ r : Fin 0, if v r = y r then (0 : ℕ) else 1))
        (Finset.mem_univ y)
      dsimp [B]; simpa using h
    rw [pow_zero, one_mul]
    refine Finset.sum_le_sum (fun u _ => ?_)
    have hWu : W u = 1 := by dsimp [W]; simp
    rw [hWu, one_mul, one_mul]
    exact mul_le_mul (hA_ge u) (hB_ge u) (hb u) (le_trans (ha u) (hA_ge u))
  | succ k ih =>
    intro V W A B
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hV_nn : 0 ≤ V := le_max_of_le_left (inv_nonneg.mpr hT_pos.le)
    let e := wordSnocEquiv n k
    let Wk : Word n k → ℝ := fun u' => ∏ r : Fin k, w (u' r)
    have hWk_nn : ∀ u', 0 ≤ Wk u' := fun u' => Finset.prod_nonneg (fun r _ => hw0 (u' r))
    let A1 : Word n k → Fin n → ℝ := fun u' y_last =>
      Finset.univ.sup' (fin_univ_nonempty hn) (fun i =>
        a (Fin.snoc u' i) * if edge i y_last = true then T else 1)
    let B1 : Word n k → Fin n → ℝ := fun u' y_last =>
      Finset.univ.sup' (fin_univ_nonempty hn) (fun j =>
        bVec (Fin.snoc u' j) * if j = y_last then 1 else T⁻¹)
    have hA1_nn : ∀ u' y_last, 0 ≤ A1 u' y_last := fun u' y_last => by
      obtain ⟨i0⟩ := (⟨⟨0, hn⟩⟩ : Nonempty (Fin n))
      have h := Finset.le_sup'
        (fun i => a (Fin.snoc u' i) * if edge i y_last = true then T else 1)
        (Finset.mem_univ i0)
      have hnn : 0 ≤ a (Fin.snoc u' i0) * if edge i0 y_last = true then T else 1 := by
        apply mul_nonneg (ha _); split_ifs <;> positivity
      exact le_trans hnn h
    have hB1_nn : ∀ u' y_last, 0 ≤ B1 u' y_last := fun u' y_last => by
      obtain ⟨j0⟩ := (⟨⟨0, hn⟩⟩ : Nonempty (Fin n))
      have h := Finset.le_sup'
        (fun j => bVec (Fin.snoc u' j) * if j = y_last then 1 else T⁻¹)
        (Finset.mem_univ j0)
      have hnn : 0 ≤ bVec (Fin.snoc u' j0) * if j0 = y_last then 1 else T⁻¹ := by
        apply mul_nonneg (hb _); split_ifs <;> positivity
      exact le_trans hnn h
    have hstep1 : ∑ u : Word n (k + 1), W u * a u * bVec u ≤
        V * ∑ y_last : Fin n, w y_last *
          ∑ u' : Word n k, Wk u' * A1 u' y_last * B1 u' y_last := by
      have hrew : ∑ u : Word n (k + 1), W u * a u * bVec u =
          ∑ u' : Word n k, Wk u' *
            ∑ i : Fin n, w i * a (Fin.snoc u' i) * bVec (Fin.snoc u' i) := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun u' _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp [e, wordSnocEquiv, W, Wk]
        rw [wordWeight_snoc]; ring
      rw [hrew]
      have hinner : ∀ u' : Word n k,
          ∑ i : Fin n, w i * a (Fin.snoc u' i) * bVec (Fin.snoc u' i) ≤
          V * ∑ y_last : Fin n, w y_last * A1 u' y_last * B1 u' y_last := by
        intro u'
        exact conflict_graph_tensor_ineq edge hsymm w t ht hw0 hcov T hT
          (fun i => a (Fin.snoc u' i)) (fun i => bVec (Fin.snoc u' i))
          (fun i => ha _) (fun i => hb _) V rfl (fun y_last => A1 u' y_last)
          (fun y_last => B1 u' y_last)
          (fun i y_last => Finset.le_sup'
            (fun r => a (Fin.snoc u' r) * if edge r y_last = true then T else 1)
            (Finset.mem_univ i))
          (fun j y_last => Finset.le_sup'
            (fun r => bVec (Fin.snoc u' r) * if r = y_last then 1 else T⁻¹)
            (Finset.mem_univ j))
          (fun y_last => hA1_nn u' y_last) (fun y_last => hB1_nn u' y_last)
      calc ∑ u' : Word n k, Wk u' *
              ∑ i : Fin n, w i * a (Fin.snoc u' i) * bVec (Fin.snoc u' i)
          ≤ ∑ u' : Word n k, Wk u' *
              (V * ∑ y_last : Fin n, w y_last * A1 u' y_last * B1 u' y_last) :=
            Finset.sum_le_sum (fun u' _ => mul_le_mul_of_nonneg_left (hinner u') (hWk_nn u'))
        _ = V * ∑ u' : Word n k, ∑ y_last : Fin n,
              w y_last * (Wk u' * A1 u' y_last * B1 u' y_last) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun y_last _ =>
              Finset.sum_congr rfl (fun _ _ => by ring))
        _ = V * ∑ y_last : Fin n, w y_last *
              ∑ u' : Word n k, Wk u' * A1 u' y_last * B1 u' y_last := by
            rw [Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl (fun y_last _ => ?_)
            rw [← Finset.mul_sum]
    have hstep2 : ∀ y_last : Fin n,
        ∑ u' : Word n k, Wk u' * A1 u' y_last * B1 u' y_last ≤
        V ^ k * ∑ y' : Word n k, Wk y' * A (Fin.snoc y' y_last) * B (Fin.snoc y' y_last) := by
      intro y_last
      have hih := ih (fun u' => A1 u' y_last) (fun u' => B1 u' y_last)
        (fun u' => hA1_nn u' y_last) (fun u' => hB1_nn u' y_last)
      have hA_eq : ∀ y' : Word n k,
          Finset.univ.sup' (word_nonempty_nat hn k) (fun u' =>
            A1 u' y_last * T ^ (∑ r : Fin k, if edge (u' r) (y' r) = true then (1 : ℕ) else 0)) ≤
          A (Fin.snoc y' y_last) := by
        intro y'
        refine Finset.sup'_le (word_nonempty_nat hn k) _ (fun u' _ => ?_)
        let cpow := T ^ (∑ r : Fin k, if edge (u' r) (y' r) = true then (1 : ℕ) else 0)
        have hcpow_nn : 0 ≤ cpow := by positivity
        dsimp [A1]
        rw [mul_comm _ cpow, finset_mul_sup' (fin_univ_nonempty hn) hcpow_nn]
        refine Finset.sup'_le (fin_univ_nonempty hn) _ (fun i _ => ?_)
        have hsnoc := Finset.le_sup' (fun u : Word n (k + 1) =>
          a u * T ^ (∑ r : Fin (k + 1),
            if edge (u r) (Fin.snoc (α := fun _ => Fin n) y' y_last r) = true
            then (1 : ℕ) else 0)) (Finset.mem_univ (Fin.snoc (α := fun _ => Fin n) u' i))
        have hpow_eq : cpow * (a (Fin.snoc u' i) * if edge i y_last = true then T else 1) =
            a (Fin.snoc u' i) * T ^ (∑ r : Fin (k + 1),
              if edge (Fin.snoc (α := fun _ => Fin n) u' i r)
                (Fin.snoc (α := fun _ => Fin n) y' y_last r) = true then (1 : ℕ) else 0) := by
          dsimp [cpow]
          rw [sum_ite_snoc (fun a b => if edge a b = true then (1 : ℕ) else 0) u' y' i y_last,
            pow_add]
          by_cases he : edge i y_last = true
          · simp [he]; ring
          · simp [he]; ring
        rw [hpow_eq]
        exact hsnoc
      have hB_eq : ∀ y' : Word n k,
          Finset.univ.sup' (word_nonempty_nat hn k) (fun v' =>
            B1 v' y_last * T⁻¹ ^ (∑ r : Fin k, if v' r = y' r then (0 : ℕ) else 1)) ≤
          B (Fin.snoc y' y_last) := by
        intro y'
        refine Finset.sup'_le (word_nonempty_nat hn k) _ (fun v' _ => ?_)
        let cpow := T⁻¹ ^ (∑ r : Fin k, if v' r = y' r then (0 : ℕ) else 1)
        have hcpow_nn : 0 ≤ cpow := by positivity
        dsimp [B1]
        rw [mul_comm _ cpow, finset_mul_sup' (fin_univ_nonempty hn) hcpow_nn]
        refine Finset.sup'_le (fin_univ_nonempty hn) _ (fun j _ => ?_)
        have hsnoc := Finset.le_sup' (fun v : Word n (k + 1) =>
          bVec v * T⁻¹ ^ (∑ r : Fin (k + 1),
            if v r = Fin.snoc (α := fun _ => Fin n) y' y_last r then (0 : ℕ) else 1))
          (Finset.mem_univ (Fin.snoc (α := fun _ => Fin n) v' j))
        have hpow_eq : cpow * (bVec (Fin.snoc v' j) * if j = y_last then 1 else T⁻¹) =
            bVec (Fin.snoc v' j) * T⁻¹ ^ (∑ r : Fin (k + 1),
              if Fin.snoc (α := fun _ => Fin n) v' j r =
                Fin.snoc (α := fun _ => Fin n) y' y_last r then (0 : ℕ) else 1) := by
          dsimp [cpow]
          rw [sum_ite_snoc (fun a b => if a = b then (0 : ℕ) else 1) v' y' j y_last, pow_add]
          by_cases hj : j = y_last
          · simp [hj]; ring
          · simp [hj]; ring
        rw [hpow_eq]
        exact hsnoc
      have hA_sup_nn : ∀ y' : Word n k, 0 ≤
          Finset.univ.sup' (word_nonempty_nat hn k) (fun u' =>
            A1 u' y_last * T ^ (∑ r : Fin k, if edge (u' r) (y' r) = true then (1 : ℕ) else 0)) :=
              by
        intro y'
        obtain ⟨u0⟩ := word_nonempty_nat hn k
        have h := Finset.le_sup' (fun u' =>
          A1 u' y_last * T ^ (∑ r : Fin k, if edge (u' r) (y' r) = true then (1 : ℕ) else 0))
          (Finset.mem_univ u0)
        exact le_trans (mul_nonneg (hA1_nn u0 y_last) (by positivity)) h
      have hB_sup_nn : ∀ y' : Word n k, 0 ≤
          Finset.univ.sup' (word_nonempty_nat hn k) (fun v' =>
            B1 v' y_last * T⁻¹ ^ (∑ r : Fin k, if v' r = y' r then (0 : ℕ) else 1)) := by
        intro y'
        obtain ⟨v0⟩ := word_nonempty_nat hn k
        have h := Finset.le_sup' (fun v' =>
          B1 v' y_last * T⁻¹ ^ (∑ r : Fin k, if v' r = y' r then (0 : ℕ) else 1))
          (Finset.mem_univ v0)
        exact le_trans (mul_nonneg (hB1_nn v0 y_last) (by positivity)) h
      have hAnn : ∀ y', 0 ≤ A (Fin.snoc y' y_last) := fun y' =>
        le_trans (hA_sup_nn y') (hA_eq y')
      refine le_trans hih (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y' _ => ?_))
        (pow_nonneg hV_nn k))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA_eq y') (hWk_nn y')) (hB_eq y')
        (hB_sup_nn y') (mul_nonneg (hWk_nn y') (hAnn y'))
    have hcomb : V * ∑ y_last : Fin n, w y_last *
          ∑ u' : Word n k, Wk u' * A1 u' y_last * B1 u' y_last ≤
        V ^ (k + 1) * ∑ y : Word n (k + 1), W y * A y * B y := by
      have hrhs_rew : ∑ y : Word n (k + 1), W y * A y * B y =
          ∑ y_last : Fin n, w y_last *
            ∑ y' : Word n k, Wk y' * A (Fin.snoc y' y_last) * B (Fin.snoc y' y_last) := by
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y_last _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y' _ => ?_)
        dsimp [e, wordSnocEquiv, W, Wk]
        rw [wordWeight_snoc]; ring
      rw [hrhs_rew, pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hV_nn
      calc ∑ y_last : Fin n, w y_last *
              ∑ u' : Word n k, Wk u' * A1 u' y_last * B1 u' y_last
          ≤ ∑ y_last : Fin n, w y_last * (V ^ k * ∑ y' : Word n k,
              Wk y' * A (Fin.snoc y' y_last) * B (Fin.snoc y' y_last)) :=
            Finset.sum_le_sum (fun y_last _ =>
              mul_le_mul_of_nonneg_left (hstep2 y_last) (hw0 y_last))
        _ = V ^ k * ∑ y_last : Fin n, w y_last *
              ∑ y' : Word n k, Wk y' * A (Fin.snoc y' y_last) * B (Fin.snoc y' y_last) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun y_last _ => by ring)
    exact le_trans hstep1 hcomb

/-- Operational channel data-processing converse: `R_b T b D ≤ log2 (K_J T b D hD)`. -/
theorem data_processing_R_b_le_log_K_J (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 ≤ D) :
    R_b T b D ≤ log2 (K_J T b D hD : ℝ) := by
  have hK_spec := K_J_spec T b D hD
  obtain ⟨hK_ge1, cover, hcov, hfeas⟩ := hK_spec.2
  have hK_pos : (0 : ℝ) < (K_J T b D hD : ℝ) := by exact_mod_cast hK_ge1
  refine csSup_le (R_b_set_nonempty T b D) ?_
  rintro v ⟨s, hs, rfl⟩
  have h1 : ∀ P : Word T.X b.1 → ℝ, IsProbDist P →
        (2 : ℝ) ^ (-s * (b.1 : ℝ) * (D : ℝ)) ≤
        (K_J T b D hD : ℝ) * sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } := by
      intro P hP
      have hcov_k : ∀ k : Fin (K_J T b D hD),
          ∑ u ∈ cover k, P u * (2 : ℝ) ^ (-s * ((b.1 : ℝ) * (D : ℝ))) ≤
          sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
            w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } := by
        intro k
        obtain ⟨dec, hdec⟩ := hfeas k
        let l_real : Word T.X b.1 → ℝ := fun u =>
          Finset.univ.sup' (word_nonempty_nat T.hQ b.1) (fun q : Fin b.1 → Fin T.Q =>
            ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ))
        have hl_uv : IsUpperVector T b l_real := by
          refine ⟨fun u => ?_, fun u => ?_, fun μ hμ => ?_⟩
          · obtain ⟨q0⟩ := word_nonempty_nat T.hQ b.1
            have h0 : 0 ≤ ∑ i : Fin b.1, ∑ a : Fin T.A,
                (dec q0 i).probs a * (T.c (u i) (q0 i) a : ℝ) :=
              Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ =>
                mul_nonneg ((dec q0 i).nonneg a) (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1)))
            dsimp [l_real]
            exact le_trans h0 (Finset.le_sup' (fun q : Fin b.1 → Fin T.Q =>
              ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ))
              (Finset.mem_univ q0))
          · refine Finset.sup'_le (word_nonempty_nat T.hQ b.1) _ (fun q _ => ?_)
            calc ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ)
                ≤ ∑ _i : Fin b.1, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
                  calc ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ)
                      ≤ ∑ a : Fin T.A, (dec q i).probs a * 1 := Finset.sum_le_sum (fun a _ =>
                        mul_le_mul_of_nonneg_left
                          (by exact_mod_cast (T.h_bounds (u i) (q i) a).2) ((dec q i).nonneg a))
                    _ = 1 := by simpa using (dec q i).sum_one)
              _ = (b.1 : ℝ) := by simp
          · let qBest : Fin b.1 → Fin T.Q := fun i =>
              (Finset.univ.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
                (fun q => h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) q)).choose
            have hqBest : ∀ i, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) =
                h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qBest i) := by
              intro i
              dsimp [g, qBest]
              exact (Finset.univ.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
                (fun q => h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
                  q)).choose_spec.2
            calc ∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
                = ∑ i : Fin b.1,
                    h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qBest i) :=
                  Finset.sum_congr rfl (fun i _ => hqBest i)
              _ ≤ ∑ i : Fin b.1, ∑ a : Fin T.A, (dec qBest i).probs a *
                    ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                      (T.c x (qBest i) a : ℝ) := by
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  calc h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) (qBest i)
                      = ∑ a : Fin T.A, (dec qBest i).probs a *
                          h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
                            (qBest i) := by
                          rw [← Finset.sum_mul, (dec qBest i).sum_one, one_mul]
                    _ ≤ ∑ a : Fin T.A, (dec qBest i).probs a *
                          ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                            (T.c x (qBest i) a : ℝ) := Finset.sum_le_sum (fun a _ =>
                          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ a))
                            ((dec qBest i).nonneg a))
              _ = ∑ u : Word T.X b.1, μ u * ∑ i : Fin b.1, ∑ a : Fin T.A,
                    (dec qBest i).probs a * (T.c (u i) (qBest i) a : ℝ) := by
                  have hswap : ∀ i : Fin b.1, ∀ a : Fin T.A,
                      ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                        (T.c x (qBest i) a : ℝ) =
                      ∑ u : Word T.X b.1, μ u * (T.c (u i) (qBest i) a : ℝ) := fun i a => by
                    calc ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                          (T.c x (qBest i) a : ℝ)
                        = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
                            if u i = x then μ u * (T.c x (qBest i) a : ℝ) else 0 := by
                          refine Finset.sum_congr rfl (fun x _ => ?_)
                          rw [Finset.sum_mul]
                          exact Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp)
                      _ = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                            if u i = x then μ u * (T.c x (qBest i) a : ℝ) else 0 := Finset.sum_comm
                      _ = ∑ u : Word T.X b.1, μ u * (T.c (u i) (qBest i) a : ℝ) :=
                          Finset.sum_congr rfl (fun u _ => by simp)
                  have hlhs_eq : ∑ i : Fin b.1, ∑ a : Fin T.A, (dec qBest i).probs a *
                        ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) *
                          (T.c x (qBest i) a : ℝ) =
                      ∑ i : Fin b.1, ∑ a : Fin T.A, ∑ u : Word T.X b.1,
                        (dec qBest i).probs a * (μ u * (T.c (u i) (qBest i) a : ℝ)) := by
                    simp_rw [hswap, Finset.mul_sum]
                  rw [hlhs_eq]
                  calc ∑ i : Fin b.1, ∑ a : Fin T.A, ∑ u : Word T.X b.1,
                        (dec qBest i).probs a * (μ u * (T.c (u i) (qBest i) a : ℝ))
                      = ∑ i : Fin b.1, ∑ u : Word T.X b.1, ∑ a : Fin T.A,
                          (dec qBest i).probs a * (μ u * (T.c (u i) (qBest i) a : ℝ)) :=
                        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
                    _ = ∑ u : Word T.X b.1, ∑ i : Fin b.1, ∑ a : Fin T.A,
                          (dec qBest i).probs a * (μ u * (T.c (u i) (qBest i) a : ℝ)) :=
                        Finset.sum_comm
                    _ = ∑ u : Word T.X b.1, μ u * ∑ i : Fin b.1, ∑ a : Fin T.A,
                          (dec qBest i).probs a * (T.c (u i) (qBest i) a : ℝ) := by
                        refine Finset.sum_congr rfl (fun u _ => ?_)
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl (fun i _ => ?_)
                        rw [Finset.mul_sum]
                        exact Finset.sum_congr rfl (fun a _ => by ring)
              _ ≤ ∑ u : Word T.X b.1, μ u * l_real u := Finset.sum_le_sum (fun u _ =>
                  mul_le_mul_of_nonneg_left
                    (by
                      dsimp [l_real]
                      exact Finset.le_sup' (fun q : Fin b.1 → Fin T.Q =>
                        ∑ i : Fin b.1, ∑ a : Fin T.A,
                          (dec q i).probs a * (T.c (u i) (q i) a : ℝ)) (Finset.mem_univ qBest))
                    (hμ.1 u))
        have hle_exp : ∑ u ∈ cover k, P u * (2 : ℝ) ^ (-s * ((b.1 : ℝ) * (D : ℝ))) ≤
            ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_real u) := by
          have hsub : ∑ u ∈ cover k, P u * (2 : ℝ) ^ (-s * l_real u) ≤
              ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_real u) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ =>
              mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _))
          refine le_trans (Finset.sum_le_sum (fun u hu => ?_)) hsub
          refine mul_le_mul_of_nonneg_left ?_ (hP.1 u)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hl_le : l_real u ≤ (b.1 : ℝ) * (D : ℝ) :=
            Finset.sup'_le (word_nonempty_nat T.hQ b.1) _ (fun q _ => hdec u hu q)
          nlinarith
        have hbdd : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
            w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } := by
          refine ⟨1, ?_⟩
          rintro w ⟨l, hl, rfl⟩
          calc ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u)
              ≤ ∑ u : Word T.X b.1, P u * 1 := Finset.sum_le_sum (fun u _ =>
                mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP.1 u))
            _ = 1 := by simpa using hP.2
        exact le_trans hle_exp (le_csSup hbdd ⟨l_real, hl_uv, rfl⟩)
      calc (2 : ℝ) ^ (-s * (b.1 : ℝ) * (D : ℝ))
          = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * ((b.1 : ℝ) * (D : ℝ))) := by
            rw [← Finset.sum_mul, hP.2, one_mul]; ring_nf
        _ ≤ ∑ k : Fin (K_J T b D hD),
              ∑ u ∈ cover k, P u * (2 : ℝ) ^ (-s * ((b.1 : ℝ) * (D : ℝ))) := by
            have hbi : ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * ((b.1 : ℝ) * (D : ℝ))) ≤
                ∑ u : Word T.X b.1, ∑ k : Fin (K_J T b D hD),
                  if u ∈ cover k then P u * (2 : ℝ) ^ (-s * ((b.1 : ℝ) * (D : ℝ))) else 0 := by
              refine Finset.sum_le_sum (fun u _ => ?_)
              obtain ⟨k, hk⟩ := hcov u
              exact Finset.single_le_sum (f := fun k => if u ∈ cover k then
                P u * (2 : ℝ) ^ (-s * ((b.1 : ℝ) * (D : ℝ))) else 0)
                (fun k _ => by
                  split_ifs
                  · exact mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)
                  · exact le_rfl) (Finset.mem_univ k) |> fun h =>
                by simpa [hk] using h
            refine le_trans hbi ?_
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum (fun k _ => ?_)
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp hu).2)
              (fun u _ _ => mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _))
        _ ≤ ∑ _k : Fin (K_J T b D hD), sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
              IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } :=
            Finset.sum_le_sum (fun k _ => hcov_k k)
        _ = (K_J T b D hD : ℝ) * sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
              IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } := by
            simp
  have hV_lb : (2 : ℝ) ^ (-s * (b.1 : ℝ) * (D : ℝ)) ≤ (K_J T b D hD : ℝ) * V_b T b s := by
    rw [mul_comm (K_J T b D hD : ℝ) _, ← div_le_iff₀ hK_pos]
    refine le_csInf ?_ ?_
    · obtain ⟨u0⟩ := word_nonempty T b
      exact ⟨_, fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩
    · rintro v ⟨P, hP, rfl⟩
      rw [div_le_iff₀ hK_pos]
      exact (h1 P hP).trans_eq (mul_comm _ _)
  have hVb_pos : 0 < V_b T b s := V_b_pos T b hs
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hV_lb
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    Real.log_mul hK_pos.ne' hVb_pos.ne'] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog log_two_pos.le
  have hl : (-s * (b.1 : ℝ) * (D : ℝ) * Real.log 2) / Real.log 2 =
      -s * (b.1 : ℝ) * (D : ℝ) := by field [log_two_pos.ne']
  have hr : (Real.log (K_J T b D hD : ℝ) + Real.log (V_b T b s)) / Real.log 2 =
      log2 (K_J T b D hD : ℝ) + log2 (V_b T b s) := by unfold log2; ring
  rw [hl, hr] at hdiv
  change C_b T b s - s * (b.1 : ℝ) * (D : ℝ) ≤ log2 (K_J T b D hD : ℝ)
  unfold C_b
  linarith

/-- Independent-set hypergraph of a symmetric irreflexive conflict graph. -/
noncomputable def indepHypergraph {X : ℕ} (edge : Fin X → Fin X → Bool)
    (hirrefl : ∀ i, edge i i = false) : Hypergraph X where
  edges := Finset.univ.filter (fun S : Finset (Fin X) => ∀ i ∈ S, ∀ j ∈ S, edge i j = false)
  covers_all := fun x => ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi j hj => by
    rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]; exact hirrefl x⟩,
    Finset.mem_singleton_self x⟩

/-- Specification of a single-price conflict graph class (Theorem G, §9.1). -/
structure SinglePriceConflictSpec (T : LossTable) (h t : ℝ) : Type where
  edge : Fin T.X → Fin T.X → Bool
  hsymm : ∀ i j, edge i j = edge j i
  hirrefl : ∀ i, edge i i = false
  ht_eq : t = fracCover (indepHypergraph edge hirrefl)
  ht_ge2 : 2 ≤ t
  hpair : ∀ x₁ x₂, edge x₁ x₂ = true →
    ∃ q : Fin T.Q, ∀ a : Fin T.A, h ≤ (T.c x₁ q a : ℝ) + (T.c x₂ q a : ℝ)
  his_zero : ∀ S : Finset (Fin T.X), (∀ i ∈ S, ∀ j ∈ S, edge i j = false) →
    ∀ q : Fin T.Q, ∃ a : Fin T.A, (∀ x ∈ S, (T.c x q a : ℝ) = 0) ∧ (∀ x, (T.c x q a : ℝ) ≤ h)
  hunif_half : ∀ q : Fin T.Q, ∃ μ : Fin T.A → ℝ, IsProbDist μ ∧
    ∀ x : Fin T.X, ∑ a : Fin T.A, μ a * (T.c x q a : ℝ) ≤ h / 2

private lemma wStar_neighbor_bound {X : ℕ} (hX : 0 < X) (edge : Fin X → Fin X → Bool)
    (hsymm : ∀ i j, edge i j = edge j i) (hirrefl : ∀ i, edge i i = false) :
    let H := indepHypergraph edge hirrefl
    let t := fracCover H
    ∃ wStar : Fin X → ℝ, IsProbDist wStar ∧
      ∀ I : Finset (Fin X), (∀ i ∈ I, ∀ j ∈ I, edge i j = false) →
        (t - 1) * ∑ i ∈ I, wStar i ≤
          ∑ y ∈ Finset.univ.filter (fun y => ∃ i ∈ I, edge i y = true), wStar y := by
  intro H t
  obtain ⟨⟨zStar, hzStar, hzSum⟩, ⟨wStar, hwStar, hwBound, hwMax⟩⟩ :=
    fractional_cover_minimax_duality hX H
  have ht_ge1 : 1 ≤ t := fracCover_ge_one hX H
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  let p_IS : Finset (Fin X) → ℝ := fun S => zStar S / t
  have hp_nn : ∀ S, 0 ≤ p_IS S := fun S => div_nonneg (hzStar.1 S) ht_pos.le
  have hp_sum : ∑ S ∈ H.edges, p_IS S = 1 := by
    dsimp [p_IS]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hzSum, mul_inv_cancel₀ ht_pos.ne']
  have hp_cov : ∀ x : Fin X, 1 / t ≤ ∑ S ∈ H.edges, if x ∈ S then p_IS S else 0 := by
    intro x
    have h1 := hzStar.2.2 x
    dsimp [p_IS]
    have hrew : ∑ S ∈ H.edges, (if x ∈ S then zStar S / t else 0) =
        (∑ S ∈ H.edges, if x ∈ S then zStar S else 0) / t := by
      have h1 : ∀ S, (if x ∈ S then zStar S / t else 0) =
          (if x ∈ S then zStar S else 0) * t⁻¹ := fun S => by
        split_ifs <;> simp [div_eq_mul_inv]
      rw [Finset.sum_congr rfl (fun S _ => h1 S), ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [hrew]
    exact div_le_div_of_nonneg_right h1 ht_pos.le
  have hS_full : ∀ S ∈ H.edges, 0 < p_IS S → ∑ x ∈ S, wStar x = 1 / t := by
    intro S hS hpS
    apply le_antisymm (hwBound S hS)
    by_contra hlt
    push Not at hlt
    have havg_lt : ∑ S' ∈ H.edges, p_IS S' * ∑ x ∈ S', wStar x < 1 / t := by
      calc ∑ S' ∈ H.edges, p_IS S' * ∑ x ∈ S', wStar x
          < ∑ S' ∈ H.edges, p_IS S' * (1 / t) := by
            refine Finset.sum_lt_sum (fun S' hS' =>
              mul_le_mul_of_nonneg_left (hwBound S' hS') (hp_nn S'))
              ⟨S, hS, mul_lt_mul_of_pos_left hlt hpS⟩
        _ = 1 / t := by rw [← Finset.sum_mul, hp_sum, one_mul]
    have havg_ge : 1 / t ≤ ∑ S' ∈ H.edges, p_IS S' * ∑ x ∈ S', wStar x := by
      calc 1 / t = ∑ x : Fin X, wStar x * (1 / t) := by
            rw [← Finset.sum_mul, hwStar.2, one_mul]
        _ ≤ ∑ x : Fin X, wStar x * ∑ S' ∈ H.edges, (if x ∈ S' then p_IS S' else 0) :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hp_cov x) (hwStar.1 x))
        _ = ∑ S' ∈ H.edges, p_IS S' * ∑ x ∈ S', wStar x := by
            have h1 : ∀ x : Fin X, wStar x * ∑ S' ∈ H.edges, (if x ∈ S' then p_IS S' else 0) =
                ∑ S' ∈ H.edges, if x ∈ S' then p_IS S' * wStar x else 0 := fun x => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun S' _ => by split_ifs <;> ring)
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun S' _ => ?_)
            rw [← Finset.sum_filter, Finset.mul_sum]
            have hf : Finset.univ.filter (fun x : Fin X => x ∈ S') = S' := by ext x; simp
            rw [hf]
    linarith
  have hcov_eq : ∀ x : Fin X, 0 < wStar x →
      ∑ S ∈ H.edges, (if x ∈ S then p_IS S else 0) = 1 / t := by
    intro x hx
    apply le_antisymm _ (hp_cov x)
    by_contra hgt
    push Not at hgt
    have h1 : 1 / t < ∑ y : Fin X, wStar y * ∑ S ∈ H.edges, (if y ∈ S then p_IS S else 0) := by
      calc 1 / t = ∑ y : Fin X, wStar y * (1 / t) := by
            rw [← Finset.sum_mul, hwStar.2, one_mul]
        _ < ∑ y : Fin X, wStar y * ∑ S ∈ H.edges, (if y ∈ S then p_IS S else 0) :=
            Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hp_cov y) (hwStar.1 y))
              ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left hgt hx⟩
    have h2 : ∑ y : Fin X, wStar y * ∑ S ∈ H.edges, (if y ∈ S then p_IS S else 0) ≤ 1 / t := by
      calc ∑ y : Fin X, wStar y * ∑ S ∈ H.edges, (if y ∈ S then p_IS S else 0)
          = ∑ S ∈ H.edges, p_IS S * ∑ y ∈ S, wStar y := by
            have hsw : ∀ y : Fin X, wStar y * ∑ S ∈ H.edges, (if y ∈ S then p_IS S else 0) =
                ∑ S ∈ H.edges, if y ∈ S then p_IS S * wStar y else 0 := fun y => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
            simp_rw [hsw]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [← Finset.sum_filter, Finset.mul_sum]
            have hf : Finset.univ.filter (fun y : Fin X => y ∈ S) = S := by ext y; simp
            rw [hf]
        _ ≤ ∑ S ∈ H.edges, p_IS S * (1 / t) :=
            Finset.sum_le_sum (fun S hS => mul_le_mul_of_nonneg_left (hwBound S hS) (hp_nn S))
        _ = 1 / t := by rw [← Finset.sum_mul, hp_sum, one_mul]
    linarith
  refine ⟨wStar, hwStar, fun I hI => ?_⟩
  let NI : Finset (Fin X) := Finset.univ.filter (fun y => ∃ i ∈ I, edge i y = true)
  have hS'_mem : ∀ S ∈ H.edges, ((S \ (I ∪ NI)) ∪ I) ∈ H.edges := by
    intro S hS
    have hS_ind := (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => ?_⟩
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
      rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact hS_ind a (Finset.mem_sdiff.mp ha1).1 b (Finset.mem_sdiff.mp hb1).1
    · have ha_not : a ∉ I ∪ NI := (Finset.mem_sdiff.mp ha1).2
      have haNI : a ∉ NI := fun h => ha_not (Finset.mem_union_right _ h)
      by_contra hne
      have htr : edge a b = true := Bool.eq_true_of_not_eq_false hne
      rw [hsymm a b] at htr
      exact haNI (Finset.mem_filter.mpr ⟨Finset.mem_univ a, b, hb2, htr⟩)
    · have hb_not : b ∉ I ∪ NI := (Finset.mem_sdiff.mp hb1).2
      have hbNI : b ∉ NI := fun h => hb_not (Finset.mem_union_right _ h)
      by_contra hne
      have htr : edge a b = true := Bool.eq_true_of_not_eq_false hne
      exact hbNI (Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, ha2, htr⟩)
    · exact hI a ha2 b hb2
  have hpt : ∀ S ∈ H.edges, 0 < p_IS S →
      ∑ i ∈ I, wStar i ≤ ∑ x ∈ S ∩ (I ∪ NI), wStar x := by
    intro S hS hpS
    let S' := (S \ (I ∪ NI)) ∪ I
    have hS'_le : ∑ x ∈ S', wStar x ≤ 1 / t := hwBound S' (hS'_mem S hS)
    have hS_eq : ∑ x ∈ S, wStar x = 1 / t := hS_full S hS hpS
    have hdisj : Disjoint (S \ (I ∪ NI)) I := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_union_left _ hx2)
    have hS'_sum : ∑ x ∈ S', wStar x =
        (∑ x ∈ S \ (I ∪ NI), wStar x) + ∑ x ∈ I, wStar x := Finset.sum_union hdisj
    have hS_split : ∑ x ∈ S, wStar x =
        (∑ x ∈ S \ (I ∪ NI), wStar x) + ∑ x ∈ S ∩ (I ∪ NI), wStar x := by
      have hsplit := (Finset.sum_inter_add_sum_sdiff S (I ∪ NI) wStar).symm
      linarith
    linarith
  have hexp_le : ∑ i ∈ I, wStar i ≤
      ∑ S ∈ H.edges, p_IS S * ∑ x ∈ S ∩ (I ∪ NI), wStar x := by
    calc ∑ i ∈ I, wStar i
        = ∑ S ∈ H.edges, p_IS S * ∑ i ∈ I, wStar i := by
          rw [← Finset.sum_mul, hp_sum, one_mul]
      _ ≤ ∑ S ∈ H.edges, p_IS S * ∑ x ∈ S ∩ (I ∪ NI), wStar x := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          by_cases hp0 : p_IS S = 0
          · simp [hp0]
          · exact mul_le_mul_of_nonneg_left
              (hpt S hS (lt_of_le_of_ne (hp_nn S) (Ne.symm hp0))) (hp_nn S)
  have hexp_eq : ∑ S ∈ H.edges, p_IS S * ∑ x ∈ S ∩ (I ∪ NI), wStar x =
      (1 / t) * ∑ x ∈ I ∪ NI, wStar x := by
    have h1 : ∑ S ∈ H.edges, p_IS S * ∑ x ∈ S ∩ (I ∪ NI), wStar x =
        ∑ x ∈ I ∪ NI, wStar x * ∑ S ∈ H.edges, (if x ∈ S then p_IS S else 0) := by
      calc ∑ S ∈ H.edges, p_IS S * ∑ x ∈ S ∩ (I ∪ NI), wStar x
          = ∑ S ∈ H.edges, ∑ x ∈ I ∪ NI, if x ∈ S then p_IS S * wStar x else 0 := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hf : (I ∪ NI).filter (fun x => x ∈ S) = S ∩ (I ∪ NI) := by
              ext x; simp [and_comm]
            rw [hf]
        _ = ∑ x ∈ I ∪ NI, ∑ S ∈ H.edges, if x ∈ S then p_IS S * wStar x else 0 := Finset.sum_comm
        _ = ∑ x ∈ I ∪ NI, wStar x * ∑ S ∈ H.edges, (if x ∈ S then p_IS S else 0) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hwx : wStar x = 0
    · simp [hwx]
    · rw [hcov_eq x (lt_of_le_of_ne (hwStar.1 x) (Ne.symm hwx)), mul_comm]
  have hunion_le : ∑ x ∈ I ∪ NI, wStar x ≤ (∑ i ∈ I, wStar i) + ∑ y ∈ NI, wStar y := by
    have hsub := Finset.sum_union_inter (f := wStar) (s₁ := I) (s₂ := NI)
    have hnn : 0 ≤ ∑ x ∈ I ∩ NI, wStar x := Finset.sum_nonneg (fun x _ => hwStar.1 x)
    linarith
  have hmul : t * ∑ i ∈ I, wStar i ≤ (∑ i ∈ I, wStar i) + ∑ y ∈ NI, wStar y := by
    calc t * ∑ i ∈ I, wStar i
        ≤ t * ((1 / t) * ∑ x ∈ I ∪ NI, wStar x) := by
          refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
          linarith [hexp_le, hexp_eq]
      _ = ∑ x ∈ I ∪ NI, wStar x := by field_simp [ht_pos.ne']
      _ ≤ (∑ i ∈ I, wStar i) + ∑ y ∈ NI, wStar y := hunion_le
  linarith

private lemma log2_inv_eq {x : ℝ} (_hx : 0 < x) : log2 x⁻¹ = -log2 x := by
  unfold log2
  rw [Real.log_inv]
  ring

private lemma two_rpow_log2_eq {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  unfold log2
  rw [div_eq_mul_inv, mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_inv_log (by norm_num) (by norm_num),
    Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  exact Real.exp_log hx

/-- Conflict-graph exponential factor `V_G(t, s')` (`h = 1`). -/
noncomputable def V_G (t s' : ℝ) : ℝ :=
  let T : ℝ := (2 : ℝ) ^ (s' / 2)
  max T⁻¹ ((1 + (t - 1) / T ^ 2) / (1 + (t - 1)))

/-- Exact closed-form rate `F_t(δ)` in Theorem G (`(9.1)`). -/
noncomputable def F_t (t δ : ℝ) : ℝ :=
  if δ ≤ 0 then log2 t
  else if δ ≤ 1 / t then log2 t - binEntropy δ - δ * log2 (t - 1)
  else if δ ≤ 1 / 2 then (1 - 2 * δ) * log2 (t - 1)
  else 0

private lemma V_G_pos {t s' : ℝ} (_ht : 2 ≤ t) : 0 < V_G t s' := by
  dsimp [V_G]
  exact lt_of_lt_of_le (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)) (le_max_left _ _)

private lemma V_G_le_one {t s' : ℝ} (ht : 2 ≤ t) (hs : 0 ≤ s') : V_G t s' ≤ 1 := by
  dsimp [V_G]
  have hT1 : 1 ≤ (2 : ℝ) ^ (s' / 2) := Real.one_le_rpow (by norm_num) (by linarith)
  apply max_le
  · rw [inv_le_one_iff₀]; exact Or.inr hT1
  · rw [div_le_one (by linarith)]
    have hsq : 1 ≤ ((2 : ℝ) ^ (s' / 2)) ^ 2 := one_le_pow₀ hT1
    have hdiv : (t - 1) / ((2 : ℝ) ^ (s' / 2)) ^ 2 ≤ t - 1 := div_le_self (by linarith) hsq
    linarith

private lemma neg_log2_V_G_le_F_t {t δ s' : ℝ} (ht : 2 ≤ t) (hδ0 : 0 ≤ δ) (hs : 0 ≤ s') :
    -log2 (V_G t s') - s' * δ ≤ F_t t δ := by
  let r : ℝ := t - 1
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have ht_pos : 0 < t := by linarith
  have hT_pos : 0 < (2 : ℝ) ^ (s' / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hVG_pos : 0 < V_G t s' := V_G_pos ht
  have hT_sq : ((2 : ℝ) ^ (s' / 2)) ^ 2 = (2 : ℝ) ^ s' := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hlog2_neg : log2 (((2 : ℝ) ^ (s' / 2))⁻¹) = -(s' / 2) := by
    rw [log2_inv_eq hT_pos, log2_two_rpow]
  by_cases hδ_zero : δ ≤ 0
  · have hδeq : δ = 0 := le_antisymm hδ_zero hδ0
    subst hδeq
    have hVG_lb : 1 / t ≤ V_G t s' := by
      have hbr : 1 / t ≤ (1 + r / ((2 : ℝ) ^ (s' / 2)) ^ 2) / (1 + r) := by
        have ht_r : 1 + r = t := by dsimp [r]; ring
        rw [ht_r]
        refine div_le_div_of_nonneg_right ?_ ht_pos.le
        have : 0 ≤ r / ((2 : ℝ) ^ (s' / 2)) ^ 2 := by positivity
        linarith
      exact le_trans hbr (le_max_right _ _)
    have hlog_le : log2 (1 / t) ≤ log2 (V_G t s') := log2_le_log2 (by positivity) hVG_lb
    rw [one_div, log2_inv_eq ht_pos] at hlog_le
    dsimp [F_t]; simp only [show (0 : ℝ) ≤ 0 from le_rfl, ↓reduceIte]; linarith
  · push Not at hδ_zero
    by_cases hδ_1t : δ ≤ 1 / t
    · let x : ℝ := r * (2 : ℝ) ^ (-s')
      have hx_pos : 0 < x := mul_pos hr_pos (Real.rpow_pos_of_pos (by norm_num) _)
      have hx1_pos : 0 < 1 + x := by linarith
      let p : Bool → ℝ := fun b => if b then δ else 1 - δ
      let q : Bool → ℝ := fun b => if b then x / (1 + x) else 1 / (1 + x)
      have hδ1 : δ ≤ 1 := le_trans hδ_1t ((div_le_one ht_pos).mpr (by linarith))
      have hp : IsProbDist p := binEntropy_isProbDist ⟨hδ0, hδ1⟩
      have hq_nn : ∀ b : Bool, 0 ≤ q b := fun b => by
        cases b <;> dsimp [q] <;> positivity
      have hq_pos : ∀ b : Bool, 0 < q b := fun b => by
        cases b <;> dsimp [q] <;> positivity
      have hq_sum : ∑ b : Bool, q b = 1 := by
        rw [Fintype.sum_bool]; dsimp [q]; field [hx1_pos.ne']
      have hkl : 0 ≤ klDiv p q := klDiv_nonneg hp ⟨hq_nn, hq_sum⟩ (fun b _ => hq_pos b)
      have hkl_eq : klDiv p q = -binEntropy δ - δ * log2 x + log2 (1 + x) := by
        unfold klDiv binEntropy shannonEntropy
        rw [Fintype.sum_bool, Fintype.sum_bool]
        have ht1 : (if p true = 0 then (0 : ℝ) else p true * log2 (p true / q true)) =
            (if p true = 0 then 0 else p true * log2 (p true)) - δ * log2 x +
              δ * log2 (1 + x) := by
          have hpt : p true = δ := rfl
          have hne : δ ≠ 0 := hδ_zero.ne'
          have hqt : q true = x / (1 + x) := rfl
          rw [hpt, hqt]
          simp only [hne, ↓reduceIte]
          have hdiv : δ / (x / (1 + x)) = δ * (1 + x) / x := by
            field_simp [hx_pos.ne', hx1_pos.ne']
          rw [hdiv, log2_div_sub (mul_pos hδ_zero hx1_pos) hx_pos,
            log2_mul_add hδ_zero hx1_pos]
          ring
        have hf1 : (if p false = 0 then (0 : ℝ) else p false * log2 (p false / q false)) =
            (if p false = 0 then 0 else p false * log2 (p false)) + (1 - δ) * log2 (1 + x) := by
          have hpf : p false = 1 - δ := rfl
          have hlt : δ < 1 := lt_of_le_of_lt hδ_1t (by rw [div_lt_one ht_pos]; linarith)
          have hne : 1 - δ ≠ 0 := by linarith
          have hqf : q false = 1 / (1 + x) := rfl
          rw [hpf, hqf]
          simp only [hne, ↓reduceIte]
          have hdiv : (1 - δ) / (1 / (1 + x)) = (1 - δ) * (1 + x) := by
            field_simp [hx1_pos.ne']
          rw [hdiv, log2_mul_add (by linarith) hx1_pos]
          ring
        rw [ht1, hf1]; ring
      have hVG_lb : (1 + x) / t ≤ V_G t s' := by
        have hbr : (1 + x) / t = (1 + r / ((2 : ℝ) ^ (s' / 2)) ^ 2) / (1 + r) := by
          rw [hT_sq]; dsimp [x, r]
          rw [Real.rpow_neg (by norm_num), div_eq_mul_inv]; ring_nf
        rw [hbr]
        exact le_max_right _ _
      have hlog_VG := log2_le_log2 (div_pos hx1_pos ht_pos) hVG_lb
      rw [log2_div_sub hx1_pos ht_pos] at hlog_VG
      have hs'_eq : s' = log2 r - log2 x := by
        dsimp [x]
        rw [log2_mul_add hr_pos (Real.rpow_pos_of_pos (by norm_num) _), log2_two_rpow]
        ring
      dsimp [F_t]
      simp only [not_le_of_gt hδ_zero, hδ_1t, ↓reduceIte]
      have hcomb : log2 (1 + x) - δ * log2 x ≥ binEntropy δ := by linarith
      rw [hs'_eq] at hlog_VG ⊢
      dsimp [r] at hlog_VG ⊢
      linarith
    · push Not at hδ_1t
      by_cases hδ_half : δ ≤ 1 / 2
      · by_cases hTr : (2 : ℝ) ^ (s' / 2) ≤ r
        · have hVG_lb : ((2 : ℝ) ^ (s' / 2))⁻¹ ≤ V_G t s' := le_max_left _ _
          have hlog_VG := log2_le_log2 (inv_pos.mpr hT_pos) hVG_lb
          rw [hlog2_neg] at hlog_VG
          have hs_le : s' / 2 ≤ log2 r := by
            have := log2_le_log2 hT_pos hTr
            rwa [log2_two_rpow] at this
          dsimp [F_t]
          simp only [not_le_of_gt hδ_zero, not_le_of_gt hδ_1t, hδ_half, ↓reduceIte]
          have hmul : s' * (1 / 2 - δ) ≤ (2 * log2 r) * (1 / 2 - δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
        · push Not at hTr
          let x : ℝ := r * (2 : ℝ) ^ (-s')
          have hx_pos : 0 < x := mul_pos hr_pos (Real.rpow_pos_of_pos (by norm_num) _)
          have hx_le : x ≤ 1 / r := by
            dsimp [x]
            rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_div_iff₀
              (Real.rpow_pos_of_pos (by norm_num) _) hr_pos]
            rw [← hT_sq]
            nlinarith [hTr]
          have hx1_pos : 0 < 1 + x := by linarith
          let p : Bool → ℝ := fun b => if b then 1 / t else 1 - 1 / t
          let q : Bool → ℝ := fun b => if b then x / (1 + x) else 1 / (1 + x)
          have h1t_bounds : 0 ≤ 1 / t ∧ 1 / t ≤ 1 :=
            ⟨(div_nonneg zero_le_one ht_pos.le), (div_le_one ht_pos).mpr (by linarith)⟩
          have hp : IsProbDist p := binEntropy_isProbDist h1t_bounds
          have hq_nn : ∀ b : Bool, 0 ≤ q b := fun b => by
            cases b <;> dsimp [q] <;> positivity
          have hq_pos : ∀ b : Bool, 0 < q b := fun b => by
            cases b <;> dsimp [q] <;> positivity
          have hq_sum : ∑ b : Bool, q b = 1 := by
            rw [Fintype.sum_bool]; dsimp [q]; field [hx1_pos.ne']
          have hkl : 0 ≤ klDiv p q := klDiv_nonneg hp ⟨hq_nn, hq_sum⟩ (fun b _ => hq_pos b)
          have hkl_eq : klDiv p q = -binEntropy (1 / t) - (1 / t) * log2 x + log2 (1 + x) := by
            unfold klDiv binEntropy shannonEntropy
            rw [Fintype.sum_bool, Fintype.sum_bool]
            have h1t_pos : 0 < 1 / t := div_pos zero_lt_one ht_pos
            have h1mt_pos : 0 < 1 - 1 / t := by
              rw [sub_pos, div_lt_one ht_pos]; linarith
            have ht1 : (if p true = 0 then (0 : ℝ) else p true * log2 (p true / q true)) =
                (if p true = 0 then 0 else p true * log2 (p true)) -
                  (1 / t) * log2 x + (1 / t) * log2 (1 + x) := by
              have hpt : p true = 1 / t := rfl
              have hqt : q true = x / (1 + x) := rfl
              rw [hpt, hqt]
              simp only [h1t_pos.ne', ↓reduceIte]
              have hdiv : (1 / t) / (x / (1 + x)) = (1 / t) * (1 + x) / x := by
                field_simp [ht_pos.ne', hx_pos.ne', hx1_pos.ne']
              rw [hdiv, log2_div_sub (mul_pos h1t_pos hx1_pos) hx_pos,
                log2_mul_add h1t_pos hx1_pos]
              ring
            have hf1 : (if p false = 0 then (0 : ℝ) else p false * log2 (p false / q false)) =
                (if p false = 0 then 0 else p false * log2 (p false)) +
                  (1 - 1 / t) * log2 (1 + x) := by
              have hpf : p false = 1 - 1 / t := rfl
              have hqf : q false = 1 / (1 + x) := rfl
              rw [hpf, hqf]
              simp only [h1mt_pos.ne', ↓reduceIte]
              have hdiv : (1 - 1 / t) / (1 / (1 + x)) = (1 - 1 / t) * (1 + x) := by
                field_simp [hx1_pos.ne']
              rw [hdiv, log2_mul_add h1mt_pos hx1_pos]
              ring
            rw [ht1, hf1]; ring
          have hbin_eq : binEntropy (1 / t) = log2 t - (1 - 1 / t) * log2 r := by
            unfold binEntropy shannonEntropy
            rw [Fintype.sum_bool]
            have h1mt : 1 - 1 / t = r / t := by
              dsimp [r]; field [ht_pos.ne']
            have h1t_ne : (1 / t : ℝ) ≠ 0 := (div_pos zero_lt_one ht_pos).ne'
            have hrt_ne : (r / t : ℝ) ≠ 0 := (div_pos hr_pos ht_pos).ne'
            have hf0 : (if (false : Bool) then 1 / t else 1 - 1 / t) = 1 - 1 / t := rfl
            simp only [hf0]
            simp only [h1t_ne, ↓reduceIte]
            rw [h1mt]
            simp only [hrt_ne, ↓reduceIte]
            rw [one_div, log2_inv_eq ht_pos, log2_div_sub hr_pos ht_pos]
            have hmul : (r / t : ℝ) = 1 - 1 / t := by
              dsimp [r]; field [ht_pos.ne']
            field_simp [ht_pos.ne']
            dsimp [r]; ring
          have hVG_lb : (1 + x) / t ≤ V_G t s' := by
            have hbr : (1 + x) / t = (1 + r / ((2 : ℝ) ^ (s' / 2)) ^ 2) / (1 + r) := by
              rw [hT_sq]; dsimp [x, r]
              rw [Real.rpow_neg (by norm_num), div_eq_mul_inv]; ring_nf
            rw [hbr]
            exact le_max_right _ _
          have hlog_VG := log2_le_log2 (div_pos hx1_pos ht_pos) hVG_lb
          rw [log2_div_sub hx1_pos ht_pos] at hlog_VG
          have hs'_eq : s' = log2 r - log2 x := by
            dsimp [x]
            rw [log2_mul_add hr_pos (Real.rpow_pos_of_pos (by norm_num) _), log2_two_rpow]
            ring
          have hlog_x : log2 x ≤ -log2 r := by
            have := log2_le_log2 hx_pos hx_le
            rwa [one_div, log2_inv_eq hr_pos] at this
          have hs'_ge : 2 * log2 r ≤ s' := by linarith
          have hdiff_δ : (δ - 1 / t) * (2 * log2 r) ≤ (δ - 1 / t) * s' :=
            mul_le_mul_of_nonneg_left hs'_ge (by linarith)
          dsimp [F_t]
          simp only [not_le_of_gt hδ_zero, not_le_of_gt hδ_1t, hδ_half, ↓reduceIte]
          have hkl1 : log2 t - log2 (1 + x) ≤ (1 - 1 / t) * log2 r - (1 / t) * log2 x := by
            linarith
          have h1 : log2 t - log2 (1 + x) - (1 / t) * s' ≤ (1 - 2 / t) * log2 r := by
            rw [hs'_eq]
            linarith [show (1 - 1 / t) * log2 r = log2 r - 1 / t * log2 r by ring,
              show (1 - 2 / t) * log2 r = log2 r - 2 * (1 / t * log2 r) by ring,
              show 1 / t * (log2 r - log2 x) = 1 / t * log2 r - 1 / t * log2 x by ring]
          have h2 : -log2 (V_G t s') - δ * s' ≤ log2 t - log2 (1 + x) - δ * s' := by linarith
          linarith [show (δ - 1 / t) * (2 * log2 r) = 2 * δ * log2 r - 2 / t * log2 r by ring,
            show (δ - 1 / t) * s' = δ * s' - 1 / t * s' by ring,
            show (1 - 2 * δ) * log2 r = log2 r - 2 * δ * log2 r by ring,
            show (1 - 2 / t) * log2 r = log2 r - 2 / t * log2 r by ring,
            hdiff_δ, h1, h2]
      · push Not at hδ_half
        have hVG_lb : ((2 : ℝ) ^ (s' / 2))⁻¹ ≤ V_G t s' := le_max_left _ _
        have hlog_VG := log2_le_log2 (inv_pos.mpr hT_pos) hVG_lb
        rw [hlog2_neg] at hlog_VG
        dsimp [F_t]
        simp only [not_le_of_gt hδ_zero, not_le_of_gt hδ_1t, not_le_of_gt hδ_half, ↓reduceIte]
        have hmul : s' * (1 / 2 - δ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs (by linarith)
        linarith

private lemma F_t_le_sup_neg_log2_V_G {t δ : ℝ} (ht : 2 ≤ t) (hδ0 : 0 ≤ δ) :
    F_t t δ ≤ sSup { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧ v = -log2 (V_G t s') - s' * δ } := by
  let r : ℝ := t - 1
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  have ht_pos : 0 < t := by linarith
  have hbdd : BddAbove { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧ v = -log2 (V_G t s') - s' * δ } := by
    refine ⟨F_t t δ, ?_⟩
    rintro v ⟨s', hs', rfl⟩
    exact neg_log2_V_G_le_F_t ht hδ0 hs'
  by_cases hδ_zero : δ ≤ 0
  · have hδeq : δ = 0 := le_antisymm hδ_zero hδ0
    subst hδeq
    dsimp [F_t]; simp only [show (0 : ℝ) ≤ 0 from le_rfl, ↓reduceIte]
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    let x : ℝ := min ((2 : ℝ) ^ ε - 1) 1
    have hx_pos : 0 < x := lt_min (by linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε])
      zero_lt_one
    let s' : ℝ := max (2 * log2 t) (log2 (r / x))
    have hs'_nn : 0 ≤ s' := le_max_of_le_left (by
      have := log2_nonneg (by linarith : (1 : ℝ) ≤ t); linarith)
    have hsq : ((2 : ℝ) ^ (s' / 2)) ^ 2 = (2 : ℝ) ^ s' := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hrx : r / (2 : ℝ) ^ s' ≤ x := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      have h2s : r / x ≤ (2 : ℝ) ^ s' := by
        calc r / x = (2 : ℝ) ^ log2 (r / x) := (two_rpow_log2_eq (div_pos hr_pos hx_pos)).symm
          _ ≤ (2 : ℝ) ^ s' := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)
      have := (div_le_iff₀ hx_pos).mp h2s
      linarith
    have hT_ge_t : t ≤ (2 : ℝ) ^ (s' / 2) := by
      calc t = (2 : ℝ) ^ log2 t := (two_rpow_log2_eq ht_pos).symm
        _ ≤ (2 : ℝ) ^ (s' / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by linarith [le_max_left (2 * log2 t) (log2 (r / x))])
    have hVG_ub : V_G t s' ≤ (1 + x) / t := by
      have h1r : 1 + r = t := by dsimp [r]; ring
      dsimp [V_G]; rw [h1r]
      refine max_le ?_ (div_le_div_of_nonneg_right (by rw [hsq]; linarith) ht_pos.le)
      have hinv : ((2 : ℝ) ^ (s' / 2))⁻¹ ≤ 1 / t := by
        rw [one_div]; exact inv_anti₀ ht_pos hT_ge_t
      exact le_trans hinv (div_le_div_of_nonneg_right (by linarith) ht_pos.le)
    have hlog := log2_le_log2 (V_G_pos ht) hVG_ub
    rw [log2_div_sub (by linarith) ht_pos] at hlog
    have h1x_le : log2 (1 + x) ≤ ε := by
      have h := log2_le_log2 (by linarith) (by linarith [min_le_left ((2 : ℝ) ^ ε - 1) 1] :
        1 + x ≤ (2 : ℝ) ^ ε)
      rwa [log2_two_rpow] at h
    have hs_mem : -log2 (V_G t s') - s' * (0 : ℝ) ≤
        sSup { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧ v = -log2 (V_G t s') - s' * (0 : ℝ) } :=
      le_csSup hbdd ⟨s', hs'_nn, rfl⟩
    linarith
  · push Not at hδ_zero
    by_cases hδ_1t : δ ≤ 1 / t
    · let x : ℝ := δ / (1 - δ)
      have hδ1 : δ < 1 := lt_of_le_of_lt hδ_1t (by rw [div_lt_one ht_pos]; linarith)
      have hx_pos : 0 < x := div_pos hδ_zero (by linarith)
      have hx_le : x ≤ 1 / r := by
        dsimp [x]
        rw [div_le_div_iff₀ (by linarith) hr_pos]
        have h1 : δ * t ≤ 1 := (le_div_iff₀ ht_pos).mp hδ_1t
        have htr : t = 1 + r := by dsimp [r]; ring
        rw [htr] at h1
        linarith
      let s' : ℝ := log2 (r / x)
      have hr_x : 1 ≤ r / x := by
        rw [one_le_div hx_pos]
        exact le_trans hx_le (by rw [div_le_iff₀ hr_pos]; nlinarith)
      have hs'_nn : 0 ≤ s' := log2_nonneg hr_x
      have h2s : (2 : ℝ) ^ s' = r / x := two_rpow_log2_eq (div_pos hr_pos hx_pos)
      have hT_sq : ((2 : ℝ) ^ (s' / 2)) ^ 2 = (2 : ℝ) ^ s' := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hVG_eq : V_G t s' = (1 + x) / t := by
        have hbr : (1 + r / ((2 : ℝ) ^ (s' / 2)) ^ 2) / (1 + r) = (1 + x) / t := by
          rw [hT_sq, h2s]; have h1r : 1 + r = t := by dsimp [r]; ring
          rw [h1r, div_div_eq_mul_div, mul_div_cancel_left₀ _ hr_pos.ne']
        dsimp [V_G]; rw [hbr]
        refine max_eq_right ?_
        have hT_pos : 0 < (2 : ℝ) ^ (s' / 2) := Real.rpow_pos_of_pos (by norm_num) _
        rw [inv_eq_one_div, div_le_div_iff₀ hT_pos ht_pos, one_mul]
        have hsq_ge : t ^ 2 ≤ ((2 : ℝ) ^ (s' / 2) * (1 + x)) ^ 2 := by
          rw [mul_pow, hT_sq, h2s]
          have hmul : (r / x) * (1 + x) ^ 2 - t ^ 2 =
              (r - x) * (1 - r * x) / x := by
            dsimp [r]; field [hx_pos.ne']
          have hrx1 : 0 ≤ 1 - r * x := by
            have := (le_div_iff₀ hr_pos).mp hx_le
            linarith
          have h1xr : 0 ≤ r - x := by
            have h1_le_r2 : 1 ≤ r * r := by nlinarith [hr1]
            have hinv_le : 1 / r ≤ r := (div_le_iff₀ hr_pos).mpr h1_le_r2
            linarith
          have h0 : 0 ≤ (r - x) * (1 - r * x) / x := by positivity
          linarith
        let Y : ℝ := (1 + x) * (2 : ℝ) ^ (s' / 2)
        have hY_pos : 0 < Y := mul_pos (by linarith) hT_pos
        have hY_sq : t ^ 2 ≤ Y ^ 2 := by
          calc t ^ 2 ≤ ((2 : ℝ) ^ (s' / 2) * (1 + x)) ^ 2 := hsq_ge
            _ = Y ^ 2 := by dsimp [Y]; ring
        nlinarith
      have hbin_eq : binEntropy δ = log2 (1 + x) - δ * log2 x := by
        unfold binEntropy shannonEntropy
        rw [Fintype.sum_bool]
        have h1d : (1 - δ : ℝ) ≠ 0 := by linarith
        have hx1 : 1 + x = 1 / (1 - δ) := by
          dsimp [x]; field [h1d]
        have hx1_pos : 0 < 1 + x := by linarith
        have hf0 : (if (false : Bool) then δ else 1 - δ) = 1 - δ := rfl
        simp only [hf0]
        simp only [hδ_zero.ne', h1d, ↓reduceIte]
        rw [hx1]
        have hlog1d : log2 (1 / (1 - δ)) = -log2 (1 - δ) := by
          rw [one_div, log2_inv_eq (by linarith)]
        have hlogx : log2 x = log2 δ - log2 (1 - δ) := by
          dsimp [x]; exact log2_div_sub hδ_zero (by linarith)
        rw [hlog1d, hlogx]; ring
      have hval : -log2 (V_G t s') - s' * δ = F_t t δ := by
        rw [hVG_eq, log2_div_sub (by linarith) ht_pos]
        have hs'_eq : s' = log2 r - log2 x := log2_div_sub hr_pos hx_pos
        dsimp [F_t]; simp only [not_le_of_gt hδ_zero, hδ_1t, ↓reduceIte]
        rw [hs'_eq, hbin_eq]
        dsimp [r]
        ring
      rw [← hval]
      exact le_csSup hbdd ⟨s', hs'_nn, rfl⟩
    · push Not at hδ_1t
      by_cases hδ_half : δ ≤ 1 / 2
      · let s' : ℝ := 2 * log2 r
        have hs'_nn : 0 ≤ s' := mul_nonneg (by norm_num) (log2_nonneg hr1)
        have hT_eq : (2 : ℝ) ^ (s' / 2) = r := by
          have : s' / 2 = log2 r := by dsimp [s']; ring
          rw [this, two_rpow_log2_eq hr_pos]
        have hVG_eq : V_G t s' = r⁻¹ := by
          dsimp [V_G]; rw [hT_eq]
          refine max_eq_left ?_
          rw [div_le_iff₀ (by linarith)]
          have hr_def : t - 1 = r := rfl
          have hsq : r / r ^ 2 = r⁻¹ := by rw [sq, div_mul_cancel_left₀ hr_pos.ne']
          rw [hr_def, hsq, mul_add, mul_one, inv_mul_cancel₀ hr_pos.ne']
          linarith
        have hval : -log2 (V_G t s') - s' * δ = F_t t δ := by
          rw [hVG_eq, log2_inv_eq hr_pos]
          dsimp [F_t, s']
          simp only [not_le_of_gt hδ_zero, not_le_of_gt hδ_1t, hδ_half, ↓reduceIte]
          ring
        rw [← hval]
        exact le_csSup hbdd ⟨s', hs'_nn, rfl⟩
      · push Not at hδ_half
        have hVG0 : V_G t 0 = 1 := by
          apply le_antisymm (V_G_le_one ht le_rfl)
          exact le_max_of_le_left (by simp)
        have hval : -log2 (V_G t 0) - (0 : ℝ) * δ = F_t t δ := by
          rw [hVG0, log2_one]
          dsimp [F_t]
          simp only [not_le_of_gt hδ_zero, not_le_of_gt hδ_1t, not_le_of_gt hδ_half, ↓reduceIte]
          ring
        rw [← hval]
        exact le_csSup hbdd ⟨0, le_rfl, rfl⟩

private lemma sup_neg_log2_V_G_eq_F_t {t δ : ℝ} (ht : 2 ≤ t) (hδ0 : 0 ≤ δ) :
    sSup { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧ v = -log2 (V_G t s') - s' * δ } = F_t t δ :=
  le_antisymm (csSup_le ⟨-log2 (V_G t 0) - 0 * δ, 0, le_rfl, rfl⟩ (by
    rintro v ⟨s', hs', rfl⟩; exact neg_log2_V_G_le_F_t ht hδ0 hs'))
    (F_t_le_sup_neg_log2_V_G ht hδ0)

private lemma V_b_eq_V_G_pow (T : LossTable) (h : ℝ) (hh : 0 < h) (t : ℝ)
    (hspec : SinglePriceConflictSpec T h t) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    V_b T b s = V_G t (h * s) ^ b.1 := by
  let H := indepHypergraph hspec.edge hspec.hirrefl
  have ht_eq : t = fracCover H := hspec.ht_eq
  have ht_ge2 : 2 ≤ t := hspec.ht_ge2
  have ht_pos : 0 < t := by linarith
  have h1 : V_b T b s ≤ V_G t (h * s) ^ b.1 := by
    by_cases hs0 : s = 0
    · subst hs0
      have hVG0 : V_G t (h * 0) = 1 := by
        rw [mul_zero]; apply le_antisymm (V_G_le_one ht_ge2 le_rfl)
        exact le_max_of_le_left (by simp)
      rw [hVG0, one_pow]
      exact V_b_le_one T b le_rfl
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      obtain ⟨wStar, hwStar, hwcov⟩ :=
        wStar_neighbor_bound T.hX hspec.edge hspec.hsymm hspec.hirrefl
      rw [← ht_eq] at hwcov
      let W : Word T.X b.1 → ℝ := fun u => ∏ r : Fin b.1, wStar (u r)
      have hW : IsProbDist W := by
        refine ⟨fun u => Finset.prod_nonneg (fun r _ => hwStar.1 (u r)), ?_⟩
        calc ∑ u : Word T.X b.1, ∏ r : Fin b.1, wStar (u r)
            = ∏ r : Fin b.1, ∑ x : Fin T.X, wStar x :=
              (Fintype.prod_sum (fun r x => wStar x)).symm
          _ = ∏ _r : Fin b.1, (1 : ℝ) := Finset.prod_congr rfl (fun _ _ => hwStar.2)
          _ = 1 := by simp
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨W, hW, rfl⟩) ?_
      · rintro v ⟨P', hP', rfl⟩
        exact le_trans (Finset.sum_nonneg (fun u _ =>
          mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))
          (le_csSup ⟨1, by
            rintro w ⟨l, hl, rfl⟩
            calc ∑ u, P' u * (2 : ℝ) ^ (-s * l u)
                ≤ ∑ u, P' u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                  (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP'.1 u))
              _ = 1 := by simpa using hP'.2⟩
            ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩)
      · refine csSup_le ⟨_, fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩ ?_
        rintro w ⟨l, hl, rfl⟩
        let s' : ℝ := h * s
        let Tval : ℝ := (2 : ℝ) ^ (s' / 2)
        have hTval1 : 1 ≤ Tval := Real.one_le_rpow (by norm_num) (by dsimp [s']; positivity)
        have hTval_pos : 0 < Tval := lt_of_lt_of_le zero_lt_one hTval1
        let aVec : Word T.X b.1 → ℝ := fun u => (2 : ℝ) ^ (-(s / 2) * l u)
        have ha_nn : ∀ u, 0 ≤ aVec u := fun u => Real.rpow_nonneg (by norm_num) _
        have hineq := conflict_graph_tensor_word_ineq T.hX hspec.edge hspec.hsymm wStar t
          ht_ge2 hwStar.1 hwcov Tval hTval1 b.1 aVec aVec ha_nn ha_nn
        have hpair_word : ∀ u v : Word T.X b.1,
            h * ((∑ r : Fin b.1, if hspec.edge (u r) (v r) = true then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
            l u + l v := by
          intro u v
          let μ : Word T.X b.1 → ℝ := fun x =>
            (1 / 2 : ℝ) * (if x = u then 1 else 0) + (1 / 2 : ℝ) * (if x = v then 1 else 0)
          have hμ : IsProbDist μ := by
            refine ⟨fun x => by dsimp [μ]; split_ifs <;> norm_num, ?_⟩
            simp only [μ, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            norm_num
          have hmarg : ∀ r : Fin b.1,
              h / 2 * (if hspec.edge (u r) (v r) = true then (1 : ℝ) else 0) ≤
              g T (fun x => ∑ w : Word T.X b.1, if w r = x then μ w else 0) := by
            intro r
            by_cases he : hspec.edge (u r) (v r) = true
            · simp only [he, ↓reduceIte, mul_one]
              obtain ⟨qr, hqr⟩ := hspec.hpair (u r) (v r) he
              have hle_g : h_q T (fun x => ∑ w : Word T.X b.1, if w r = x then μ w else 0) qr ≤
                  g T (fun x => ∑ w : Word T.X b.1, if w r = x then μ w else 0) :=
                Finset.le_sup' (fun q => h_q T _ q) (Finset.mem_univ qr)
              refine le_trans ?_ hle_g
              refine Finset.le_inf' (fin_univ_nonempty T.hA) _ (fun a _ => ?_)
              have hswap :
                  ∑ x : Fin T.X, (∑ w : Word T.X b.1, if w r = x then μ w else 0) *
                    (T.c x qr a : ℝ) =
                  ∑ w : Word T.X b.1, μ w * (T.c (w r) qr a : ℝ) := by
                calc ∑ x : Fin T.X, (∑ w : Word T.X b.1, if w r = x then μ w else 0) *
                      (T.c x qr a : ℝ)
                    = ∑ x : Fin T.X, ∑ w : Word T.X b.1,
                        if w r = x then μ w * (T.c x qr a : ℝ) else 0 := by
                      refine Finset.sum_congr rfl (fun x _ => ?_)
                      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun w _ => by
                        split_ifs <;> simp)
                  _ = ∑ w : Word T.X b.1, ∑ x : Fin T.X,
                        if w r = x then μ w * (T.c x qr a : ℝ) else 0 := Finset.sum_comm
                  _ = ∑ w : Word T.X b.1, μ w * (T.c (w r) qr a : ℝ) :=
                      Finset.sum_congr rfl (fun w _ => by simp)
              rw [hswap]
              calc h / 2 ≤ ((T.c (u r) qr a : ℝ) + (T.c (v r) qr a : ℝ)) / 2 := by
                    linarith [hqr a]
                _ = ∑ w : Word T.X b.1, μ w * (T.c (w r) qr a : ℝ) := by
                    simp only [μ, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
                    have hu : ∑ w : Word T.X b.1, (if w = u then (1 : ℝ) else 0) *
                        (T.c (w r) qr a : ℝ) = (T.c (u r) qr a : ℝ) := by
                      rw [Finset.sum_eq_single u] <;> simp +contextual
                    have hv : ∑ w : Word T.X b.1, (if w = v then (1 : ℝ) else 0) *
                        (T.c (w r) qr a : ℝ) = (T.c (v r) qr a : ℝ) := by
                      rw [Finset.sum_eq_single v] <;> simp +contextual
                    rw [hu, hv]; ring
            · simp only [he, Bool.false_eq_true, ↓reduceIte, mul_zero]
              exact g_nonneg T (marginal_isProbDist hμ r).1
          have hsum_g := hl.2.2 μ hμ
          have hlhs : ∑ r : Fin b.1, h / 2 *
              (if hspec.edge (u r) (v r) = true then (1 : ℝ) else 0) =
              (h / 2) * ((∑ r : Fin b.1,
                if hspec.edge (u r) (v r) = true then (1 : ℕ) else 0 : ℕ) : ℝ) := by
            rw [← Finset.mul_sum, Nat.cast_sum]
            congr 1; refine Finset.sum_congr rfl (fun r _ => by split_ifs <;> simp)
          have hrhs : ∑ w : Word T.X b.1, μ w * l w = (l u + l v) / 2 := by
            simp only [μ, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hu : ∑ w : Word T.X b.1, (if w = u then (1 : ℝ) else 0) * l w = l u := by
              rw [Finset.sum_eq_single u] <;> simp +contextual
            have hv : ∑ w : Word T.X b.1, (if w = v then (1 : ℝ) else 0) * l w = l v := by
              rw [Finset.sum_eq_single v] <;> simp +contextual
            rw [hu, hv]; ring
          have hle_sum : (h / 2) * ((∑ r : Fin b.1,
              if hspec.edge (u r) (v r) = true then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
              (l u + l v) / 2 := by
            calc _ = ∑ r : Fin b.1, h / 2 *
                  (if hspec.edge (u r) (v r) = true then (1 : ℝ) else 0) := hlhs.symm
              _ ≤ ∑ r : Fin b.1, g T (fun x => ∑ w : Word T.X b.1, if w r = x then μ w else 0) :=
                  Finset.sum_le_sum (fun r _ => hmarg r)
              _ ≤ ∑ w : Word T.X b.1, μ w * l w := hsum_g
              _ = (l u + l v) / 2 := hrhs
          linarith
        have hAB_le1 : ∀ y : Word T.X b.1,
            Finset.univ.sup' (word_nonempty_nat T.hX b.1) (fun u =>
              aVec u * Tval ^ (∑ r : Fin b.1,
                if hspec.edge (u r) (y r) = true then (1 : ℕ) else 0)) *
            Finset.univ.sup' (word_nonempty_nat T.hX b.1) (fun v =>
              aVec v * Tval⁻¹ ^ (∑ r : Fin b.1, if v r = y r then (0 : ℕ) else 1)) ≤ 1 := by
          intro y
          obtain ⟨u, _, hu_eq⟩ := Finset.exists_mem_eq_sup' (word_nonempty_nat T.hX b.1) (fun u =>
            aVec u * Tval ^ (∑ r : Fin b.1, if hspec.edge (u r) (y r) = true then (1 : ℕ) else 0))
          obtain ⟨v, _, hv_eq⟩ := Finset.exists_mem_eq_sup' (word_nonempty_nat T.hX b.1) (fun v =>
            aVec v * Tval⁻¹ ^ (∑ r : Fin b.1, if v r = y r then (0 : ℕ) else 1))
          rw [hu_eq, hv_eq]
          have hTpow : ∀ (k : ℕ), Tval ^ k = (2 : ℝ) ^ (s' / 2 * (k : ℝ)) := fun k => by
            dsimp [Tval]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have hTinv_pow : ∀ (k : ℕ), Tval⁻¹ ^ k = (2 : ℝ) ^ (-(s' / 2) * (k : ℝ)) := fun k => by
            dsimp [Tval]
            rw [← Real.rpow_neg (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          rw [hTpow, hTinv_pow]
          let e1 := ∑ r : Fin b.1, if hspec.edge (u r) (y r) = true then (1 : ℕ) else 0
          let e2 := ∑ r : Fin b.1, if v r = y r then (0 : ℕ) else 1
          let e3 := ∑ r : Fin b.1, if hspec.edge (u r) (v r) = true then (1 : ℕ) else 0
          have he_ineq : e1 ≤ e3 + e2 := by
            dsimp [e1, e2, e3]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum (fun r _ => ?_)
            by_cases hvy : v r = y r
            · simp [hvy]
            · simp only [hvy, ↓reduceIte]; split_ifs <;> omega
          have hexp_le : (-(s / 2) * l u + s' / 2 * (e1 : ℝ)) +
              (-(s / 2) * l v + -(s' / 2) * (e2 : ℝ)) ≤ 0 := by
            have h1 : (e1 : ℝ) ≤ (e3 : ℝ) + (e2 : ℝ) := by exact_mod_cast he_ineq
            have hpw := hpair_word u v
            dsimp [s']
            have h2 : h * (e1 : ℝ) ≤ l u + l v + h * (e2 : ℝ) := by nlinarith [h1, hpw, hh]
            have h3 : h * (e1 : ℝ) - h * (e2 : ℝ) - (l u + l v) ≤ 0 := by linarith
            have h4 : s / 2 * (h * (e1 : ℝ) - h * (e2 : ℝ) - (l u + l v)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) h3
            linarith [show (-(s / 2) * l u + s' / 2 * (e1 : ℝ)) +
                (-(s / 2) * l v + -(s' / 2) * (e2 : ℝ)) =
                s / 2 * (h * (e1 : ℝ) - h * (e2 : ℝ) - (l u + l v)) by dsimp [s']; ring]
          have hprod_eq : (aVec u * (2 : ℝ) ^ (s' / 2 * (e1 : ℝ))) *
              (aVec v * (2 : ℝ) ^ (-(s' / 2) * (e2 : ℝ))) =
              (2 : ℝ) ^ ((-(s / 2) * l u + s' / 2 * (e1 : ℝ)) +
                (-(s / 2) * l v + -(s' / 2) * (e2 : ℝ))) := by
            dsimp [aVec]
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
              ← Real.rpow_add (by norm_num)]
          rw [hprod_eq]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp_le
        have hlhs_eq : ∑ u : Word T.X b.1, W u * (2 : ℝ) ^ (-s * l u) =
            ∑ u : Word T.X b.1, W u * aVec u * aVec u := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          dsimp [aVec]; rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
        have hrhs_le : ∑ y : Word T.X b.1, W y *
            (Finset.univ.sup' (word_nonempty_nat T.hX b.1) (fun u =>
              aVec u * Tval ^ (∑ r : Fin b.1,
                if hspec.edge (u r) (y r) = true then (1 : ℕ) else 0))) *
            (Finset.univ.sup' (word_nonempty_nat T.hX b.1) (fun v =>
              aVec v * Tval⁻¹ ^ (∑ r : Fin b.1, if v r = y r then (0 : ℕ) else 1))) ≤ 1 := by
          calc _ = ∑ y : Word T.X b.1, W y * (_ * _) :=
                Finset.sum_congr rfl (fun y _ => by ring)
            _ ≤ ∑ y : Word T.X b.1, W y * 1 := Finset.sum_le_sum (fun y _ =>
                mul_le_mul_of_nonneg_left (hAB_le1 y) (Finset.prod_nonneg (fun r _ => hwStar.1 _)))
            _ = 1 := by simpa using hW.2
        have hV_eq : V_G t (h * s) =
            max Tval⁻¹ ((1 + (t - 1) / Tval ^ 2) / (1 + (t - 1))) := rfl
        calc ∑ u : Word T.X b.1, W u * (2 : ℝ) ^ (-s * l u)
            = ∑ u : Word T.X b.1, W u * aVec u * aVec u := hlhs_eq
          _ ≤ (max Tval⁻¹ ((1 + (t - 1) / Tval ^ 2) / (1 + (t - 1)))) ^ b.1 * _ := hineq
          _ ≤ (max Tval⁻¹ ((1 + (t - 1) / Tval ^ 2) / (1 + (t - 1)))) ^ b.1 * 1 :=
              mul_le_mul_of_nonneg_left hrhs_le
                (pow_nonneg (le_max_of_le_left (inv_nonneg.mpr hTval_pos.le)) _)
          _ = V_G t (h * s) ^ b.1 := by rw [mul_one, ← hV_eq]
  have h2 : V_G t (h * s) ^ b.1 ≤ V_b T b s := by
    refine le_csInf (ch03_outer_Vb_nonempty T b s) ?_
    rintro v ⟨P, hP, rfl⟩
    have hbdd : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } := by
      refine ⟨1, ?_⟩
      rintro w ⟨l, hl, rfl⟩
      calc ∑ u, P u * (2 : ℝ) ^ (-s * l u)
          ≤ ∑ u, P u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP.1 u))
        _ = 1 := by simpa using hP.2
    let Tval : ℝ := (2 : ℝ) ^ (h * s / 2)
    have hTval_pos : 0 < Tval := Real.rpow_pos_of_pos (by norm_num) _
    by_cases hbr : ((1 + (t - 1) / Tval ^ 2) / (1 + (t - 1))) ≤ Tval⁻¹
    · have hVG_eq : V_G t (h * s) = Tval⁻¹ := max_eq_left hbr
      let μ_q : Fin T.Q → Fin T.A → ℝ := fun q => (hspec.hunif_half q).choose
      have hμ_q : ∀ q, IsProbDist (μ_q q) ∧ ∀ x, ∑ a, μ_q q a * (T.c x q a : ℝ) ≤ h / 2 :=
        fun q => (hspec.hunif_half q).choose_spec
      let l_1 : Fin T.X → ℝ := fun x =>
        Finset.univ.sup' (fin_univ_nonempty T.hQ) (fun q => ∑ a, μ_q q a * (T.c x q a : ℝ))
      have hl1_nn : ∀ x, 0 ≤ l_1 x := fun x => by
        let q0 : Fin T.Q := ⟨0, T.hQ⟩
        have h0 : 0 ≤ ∑ a, μ_q q0 a * (T.c x q0 a : ℝ) := Finset.sum_nonneg (fun a _ =>
          mul_nonneg ((hμ_q q0).1.1 a) (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1))
        exact le_trans h0 (Finset.le_sup' (fun q => ∑ a, μ_q q a * (T.c x q a : ℝ))
          (Finset.mem_univ q0))
      have hl1_le1 : ∀ x, l_1 x ≤ 1 := fun x => Finset.sup'_le (fin_univ_nonempty T.hQ) _
        (fun q _ => by
          calc ∑ a, μ_q q a * (T.c x q a : ℝ)
              ≤ ∑ a, μ_q q a * 1 := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                (by exact_mod_cast (T.h_bounds x q a).2) ((hμ_q q).1.1 a))
            _ = 1 := by simpa using (hμ_q q).1.2)
      have hl1_leh : ∀ x, l_1 x ≤ h / 2 := fun x => Finset.sup'_le (fin_univ_nonempty T.hQ) _
        (fun q _ => (hμ_q q).2 x)
      let l_b : Word T.X b.1 → ℝ := fun u => ∑ r : Fin b.1, l_1 (u r)
      have hl_b : IsUpperVector T b l_b := by
        refine ⟨fun u => Finset.sum_nonneg (fun r _ => hl1_nn (u r)), fun u => ?_, fun μ hμ => ?_⟩
        · calc ∑ r : Fin b.1, l_1 (u r) ≤ ∑ _r : Fin b.1, (1 : ℝ) :=
              Finset.sum_le_sum (fun r _ => hl1_le1 (u r))
            _ = (b.1 : ℝ) := by simp
        · rw [← Finset.sum_congr rfl (fun r _ => rfl)]
          have hsum_r : ∀ r : Fin b.1,
              g T (fun x => ∑ u : Word T.X b.1, if u r = x then μ u else 0) ≤
              ∑ u : Word T.X b.1, μ u * l_1 (u r) := fun r => by
            refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
            calc h_q T (fun x => ∑ u : Word T.X b.1, if u r = x then μ u else 0) q
                ≤ ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u r = x then μ u else 0) *
                    (∑ a, μ_q q a * (T.c x q a : ℝ)) := by
                  have hinf : ∀ a : Fin T.A,
                      h_q T (fun x => ∑ u : Word T.X b.1, if u r = x then μ u else 0) q ≤
                      ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u r = x then μ u else 0) *
                        (T.c x q a : ℝ) :=
                    fun a => Finset.inf'_le _ (Finset.mem_univ a)
                  calc _ = ∑ a, μ_q q a *
                          h_q T (fun x => ∑ u : Word T.X b.1, if u r = x then μ u else 0) q := by
                          rw [← Finset.sum_mul, (hμ_q q).1.2, one_mul]
                    _ ≤ ∑ a, μ_q q a * ∑ x : Fin T.X,
                          (∑ u : Word T.X b.1, if u r = x then μ u else 0) * (T.c x q a : ℝ) :=
                        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hinf a)
                          ((hμ_q q).1.1 a))
                    _ = ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u r = x then μ u else 0) *
                          (∑ a, μ_q q a * (T.c x q a : ℝ)) := by
                        simp_rw [Finset.mul_sum]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl (fun x _ => ?_)
                        exact Finset.sum_congr rfl (fun a _ => by ring)
              _ = ∑ u : Word T.X b.1, μ u * ∑ a, μ_q q a * (T.c (u r) q a : ℝ) := by
                  calc ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u r = x then μ u else 0) *
                        (∑ a, μ_q q a * (T.c x q a : ℝ))
                      = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
                          if u r = x then μ u * (∑ a, μ_q q a * (T.c x q a : ℝ)) else 0 := by
                        refine Finset.sum_congr rfl (fun x _ => ?_)
                        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun u _ => by
                          split_ifs <;> simp)
                    _ = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                          if u r = x then μ u * (∑ a, μ_q q a * (T.c x q a : ℝ)) else 0 :=
                        Finset.sum_comm
                    _ = _ := Finset.sum_congr rfl (fun u _ => by simp)
              _ ≤ ∑ u : Word T.X b.1, μ u * l_1 (u r) := Finset.sum_le_sum (fun u _ =>
                  mul_le_mul_of_nonneg_left (Finset.le_sup'
                    (fun q' => ∑ a, μ_q q' a * (T.c (u r) q' a : ℝ)) (Finset.mem_univ q))
                    (hμ.1 u))
          calc ∑ r : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u r = x then μ u else 0)
              ≤ ∑ r : Fin b.1, ∑ u : Word T.X b.1, μ u * l_1 (u r) :=
                Finset.sum_le_sum (fun r _ => hsum_r r)
            _ = ∑ u : Word T.X b.1, ∑ r : Fin b.1, μ u * l_1 (u r) := Finset.sum_comm
            _ = ∑ u : Word T.X b.1, μ u * l_b u := Finset.sum_congr rfl (fun u _ => by
                dsimp [l_b]; rw [Finset.mul_sum])
      have hV_lb : V_G t (h * s) ^ b.1 ≤ ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_b u) := by
        rw [hVG_eq]
        have hTpow : (Tval⁻¹) ^ b.1 = (2 : ℝ) ^ (-s * ((b.1 : ℝ) * (h / 2))) := by
          dsimp [Tval]
          rw [← Real.rpow_neg (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [hTpow]
        calc (2 : ℝ) ^ (-s * ((b.1 : ℝ) * (h / 2)))
            = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * ((b.1 : ℝ) * (h / 2))) := by
              rw [← Finset.sum_mul, hP.2, one_mul]
          _ ≤ ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_b u) := by
              refine Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_ (hP.1 u))
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hlb : l_b u ≤ (b.1 : ℝ) * (h / 2) := by
                calc ∑ r : Fin b.1, l_1 (u r) ≤ ∑ _r : Fin b.1, (h / 2) :=
                      Finset.sum_le_sum (fun r _ => hl1_leh (u r))
                  _ = (b.1 : ℝ) * (h / 2) := by simp
              nlinarith [hs]
      exact le_trans hV_lb (le_csSup hbdd ⟨l_b, hl_b, rfl⟩)
    · push Not at hbr
      have hVG_eq : V_G t (h * s) = (1 + (t - 1) / Tval ^ 2) / (1 + (t - 1)) :=
        max_eq_right hbr.le
      obtain ⟨⟨zStar, hzStar, hzSum⟩, _⟩ := fractional_cover_minimax_duality T.hX H
      let p_IS : Finset (Fin T.X) → ℝ := fun S => zStar S / t
      have hp_nn : ∀ S, 0 ≤ p_IS S := fun S => div_nonneg (hzStar.1 S) ht_pos.le
      have hp_sum : ∑ S ∈ H.edges, p_IS S = 1 := by
        dsimp [p_IS]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, hzSum, ← ht_eq, mul_inv_cancel₀ ht_pos.ne']
      have hp_cov : ∀ x : Fin T.X, 1 / t ≤ ∑ S ∈ H.edges, if x ∈ S then p_IS S else 0 := by
        intro x
        have hrew : ∑ S ∈ H.edges, (if x ∈ S then zStar S / t else 0) =
            (∑ S ∈ H.edges, if x ∈ S then zStar S else 0) / t := by
          have h1 : ∀ S, (if x ∈ S then zStar S / t else 0) =
              (if x ∈ S then zStar S else 0) * t⁻¹ := fun S => by
            split_ifs <;> simp [div_eq_mul_inv]
          rw [Finset.sum_congr rfl (fun S _ => h1 S), ← Finset.sum_mul, ← div_eq_mul_inv]
        dsimp [p_IS]; rw [hrew]
        exact div_le_div_of_nonneg_right (hzStar.2.2 x) ht_pos.le
      let l_S : Finset (Fin T.X) → Fin T.X → ℝ := fun S x =>
        if hS : S ∈ H.edges then
          Finset.univ.sup' (fin_univ_nonempty T.hQ) (fun q =>
            (T.c x q (hspec.his_zero S (Finset.mem_filter.mp hS).2 q).choose : ℝ))
        else 1
      have hlS_prop : ∀ S ∈ H.edges, (∀ x, 0 ≤ l_S S x ∧ l_S S x ≤ 1) ∧
          (∀ x ∈ S, l_S S x = 0) ∧ (∀ x, l_S S x ≤ h) ∧
          (∀ μ : Fin T.X → ℝ, IsProbDist μ → g T μ ≤ ∑ x, μ x * l_S S x) := by
        intro S hS
        have hSa : ∀ q : Fin T.Q,
            (∀ x ∈ S, (T.c x q (hspec.his_zero S (Finset.mem_filter.mp hS).2 q).choose : ℝ) = 0) ∧
            (∀ x, (T.c x q (hspec.his_zero S (Finset.mem_filter.mp hS).2 q).choose : ℝ) ≤ h) :=
          fun q => (hspec.his_zero S (Finset.mem_filter.mp hS).2 q).choose_spec
        refine ⟨fun x => ⟨?_, ?_⟩, fun x hx => ?_, fun x => ?_, fun μ hμ => ?_⟩
        · dsimp [l_S]; simp only [hS, ↓reduceDIte]
          let q0 : Fin T.Q := ⟨0, T.hQ⟩
          exact le_trans (Rat.cast_nonneg.mpr (T.h_bounds x q0 _).1)
            (Finset.le_sup' (fun q =>
              (T.c x q (hspec.his_zero S (Finset.mem_filter.mp hS).2 q).choose : ℝ))
              (Finset.mem_univ q0))
        · dsimp [l_S]; simp only [hS, ↓reduceDIte]
          exact Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ =>
            by exact_mod_cast (T.h_bounds x q _).2)
        · dsimp [l_S]; simp only [hS, ↓reduceDIte]
          apply le_antisymm
          · exact Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ((hSa q).1 x hx).le)
          · let q0 : Fin T.Q := ⟨0, T.hQ⟩
            exact le_trans (Rat.cast_nonneg.mpr (T.h_bounds x q0 _).1)
              (Finset.le_sup' (fun q =>
                (T.c x q (hspec.his_zero S (Finset.mem_filter.mp hS).2 q).choose : ℝ))
                (Finset.mem_univ q0))
        · dsimp [l_S]; simp only [hS, ↓reduceDIte]
          exact Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => (hSa q).2 x)
        · refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
          calc h_q T μ q ≤ ∑ x, μ x * (T.c x q _ : ℝ) := Finset.inf'_le _ (Finset.mem_univ _)
            _ ≤ ∑ x, μ x * l_S S x := Finset.sum_le_sum (fun x _ =>
                mul_le_mul_of_nonneg_left (by
                  dsimp [l_S]; simp only [hS, ↓reduceDIte]
                  exact Finset.le_sup' (fun q' =>
                    (T.c x q' (hspec.his_zero S (Finset.mem_filter.mp hS).2 q').choose : ℝ))
                    (Finset.mem_univ q)) (hμ.1 x))
      let edgeSet := { S : Finset (Fin T.X) // S ∈ H.edges }
      let p_sub : edgeSet → ℝ := fun S => p_IS S.1
      have hp_sub_sum : ∑ S : edgeSet, p_sub S = 1 := by
        rw [← hp_sum]; symm
        exact Finset.sum_subtype H.edges (fun _ => Iff.rfl) p_IS
      let W_S : (Fin b.1 → edgeSet) → ℝ := fun sv => ∏ r : Fin b.1, p_sub (sv r)
      have hWS_nn : ∀ sv, 0 ≤ W_S sv := fun sv => Finset.prod_nonneg (fun r _ => hp_nn _)
      have hWS_sum : ∑ sv : Fin b.1 → edgeSet, W_S sv = 1 := by
        dsimp [W_S]
        calc ∑ sv : Fin b.1 → edgeSet, ∏ r : Fin b.1, p_sub (sv r)
            = ∏ _r : Fin b.1, ∑ S : edgeSet, p_sub S :=
              (Fintype.prod_sum (fun (_ : Fin b.1) (S : edgeSet) => p_sub S)).symm
          _ = 1 := by simp [hp_sub_sum]
      let l_sv : (Fin b.1 → edgeSet) → Word T.X b.1 → ℝ := fun sv u =>
        ∑ r : Fin b.1, l_S (sv r).1 (u r)
      have hl_sv_uv : ∀ sv, IsUpperVector T b (l_sv sv) := by
        intro sv
        refine ⟨fun u => Finset.sum_nonneg (fun r _ => (hlS_prop _ (sv r).2).1 (u r) |>.1),
          fun u => ?_, fun μ hμ => ?_⟩
        · calc ∑ r : Fin b.1, l_S (sv r).1 (u r) ≤ ∑ _r : Fin b.1, (1 : ℝ) :=
              Finset.sum_le_sum (fun r _ => (hlS_prop _ (sv r).2).1 (u r) |>.2)
            _ = (b.1 : ℝ) := by simp
        · calc ∑ r : Fin b.1, g T (fun x => ∑ u, if u r = x then μ u else 0)
              ≤ ∑ r : Fin b.1, ∑ x, (∑ u, if u r = x then μ u else 0) * l_S (sv r).1 x :=
                Finset.sum_le_sum (fun r _ => (hlS_prop _ (sv r).2).2.2.2 _
                  (marginal_isProbDist hμ r))
            _ = ∑ r : Fin b.1, ∑ u, μ u * l_S (sv r).1 (u r) := by
                refine Finset.sum_congr rfl (fun r _ => ?_)
                calc ∑ x, (∑ u, if u r = x then μ u else 0) * l_S (sv r).1 x
                    = ∑ x, ∑ u, if u r = x then μ u * l_S (sv r).1 x else 0 :=
                      Finset.sum_congr rfl (fun x _ => by
                        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun u _ => by
                          split_ifs <;> simp))
                  _ = ∑ u, ∑ x, if u r = x then μ u * l_S (sv r).1 x else 0 := Finset.sum_comm
                  _ = ∑ u, μ u * l_S (sv r).1 (u r) := Finset.sum_congr rfl (fun u _ => by simp)
            _ = ∑ u, ∑ r : Fin b.1, μ u * l_S (sv r).1 (u r) := Finset.sum_comm
            _ = ∑ u, μ u * l_sv sv u := Finset.sum_congr rfl (fun u _ => by
                dsimp [l_sv]; rw [Finset.mul_sum])
      have hcoord : ∀ x : Fin T.X, (1 + (t - 1) / Tval ^ 2) / (1 + (t - 1)) ≤
          ∑ S : edgeSet, p_sub S * (2 : ℝ) ^ (-s * l_S S.1 x) := by
        intro x
        have h2sh : (2 : ℝ) ^ (-s * h) = (Tval ^ 2)⁻¹ := by
          dsimp [Tval]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_neg (by norm_num)]
          congr 1; ring
        have h2sh_le1 : (2 : ℝ) ^ (-s * h) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hs) hh.le)
        have hterm : ∀ S : edgeSet, (if x ∈ S.1 then p_sub S else p_sub S * (2 : ℝ) ^ (-s * h)) ≤
            p_sub S * (2 : ℝ) ^ (-s * l_S S.1 x) := fun S => by
          by_cases hxS : x ∈ S.1
          · simp only [hxS, ↓reduceIte, (hlS_prop _ S.2).2.1 x hxS, mul_zero, Real.rpow_zero,
              mul_one, le_rfl]
          · simp only [hxS, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
              (hp_nn S.1)
            exact mul_le_mul_of_nonpos_left ((hlS_prop _ S.2).2.2.1 x) (neg_nonpos.mpr hs)
        have hcov_sub : 1 / t ≤ ∑ S : edgeSet, if x ∈ S.1 then p_sub S else 0 := by
          refine le_trans (hp_cov x) (le_of_eq ?_)
          dsimp [p_sub]
          exact Finset.sum_subtype H.edges (fun _ => Iff.rfl) (fun S => if x ∈ S then p_IS S else 0)
        have hsum_eq : ∑ S : edgeSet, (if x ∈ S.1 then p_sub S else p_sub S * (2 : ℝ) ^ (-s * h)) =
            (2 : ℝ) ^ (-s * h) + (1 - (2 : ℝ) ^ (-s * h)) *
              ∑ S : edgeSet, (if x ∈ S.1 then p_sub S else 0) := by
          have h1 : ∀ S : edgeSet, (if x ∈ S.1 then p_sub S else p_sub S * (2 : ℝ) ^ (-s * h)) =
              p_sub S * (2 : ℝ) ^ (-s * h) +
                (1 - (2 : ℝ) ^ (-s * h)) * (if x ∈ S.1 then p_sub S else 0) := fun S => by
            split_ifs <;> ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp_sub_sum,
            one_mul]
        have hval_eq : (2 : ℝ) ^ (-s * h) + (1 - (2 : ℝ) ^ (-s * h)) * (1 / t) =
            (1 + (t - 1) / Tval ^ 2) / (1 + (t - 1)) := by
          rw [h2sh]; field [ht_pos.ne', hTval_pos.ne']
        calc (1 + (t - 1) / Tval ^ 2) / (1 + (t - 1))
            = (2 : ℝ) ^ (-s * h) + (1 - (2 : ℝ) ^ (-s * h)) * (1 / t) := hval_eq.symm
          _ ≤ (2 : ℝ) ^ (-s * h) + (1 - (2 : ℝ) ^ (-s * h)) *
                ∑ S : edgeSet, (if x ∈ S.1 then p_sub S else 0) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hcov_sub (sub_nonneg.mpr h2sh_le1))
          _ = ∑ S : edgeSet, (if x ∈ S.1 then p_sub S else p_sub S * (2 : ℝ) ^ (-s * h)) :=
              hsum_eq.symm
          _ ≤ ∑ S : edgeSet, p_sub S * (2 : ℝ) ^ (-s * l_S S.1 x) :=
              Finset.sum_le_sum (fun S _ => hterm S)
      have havg : V_G t (h * s) ^ b.1 ≤
          ∑ sv : Fin b.1 → edgeSet, W_S sv * ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sv sv u) :=
            by
        have hVG_eq' : V_G t (h * s) = (1 + (t - 1) / Tval ^ 2) / (1 + (t - 1)) :=
          hVG_eq.trans (by ring)
        rw [hVG_eq']
        have hsw : ∑ sv : Fin b.1 → edgeSet, W_S sv *
              ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sv sv u) =
            ∑ u : Word T.X b.1, P u * ∏ r : Fin b.1,
              ∑ S : edgeSet, p_sub S * (2 : ℝ) ^ (-s * l_S S.1 (u r)) := by
          calc ∑ sv : Fin b.1 → edgeSet,
                W_S sv * ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sv sv u)
              = ∑ sv : Fin b.1 → edgeSet, ∑ u : Word T.X b.1,
                  P u * (∏ r : Fin b.1, p_sub (sv r) * (2 : ℝ) ^ (-s * l_S (sv r).1 (u r))) := by
                refine Finset.sum_congr rfl (fun sv _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun u _ => ?_)
                dsimp [W_S, l_sv]
                have hpr : (2 : ℝ) ^ (-s * ∑ r, l_S (sv r).1 (u r)) =
                    ∏ r, (2 : ℝ) ^ (-s * l_S (sv r).1 (u r)) := by
                  rw [Finset.mul_sum]; exact Real.rpow_sum_of_pos (by norm_num) _ _
                rw [hpr, ← mul_assoc, mul_comm (∏ r : Fin b.1, p_sub (sv r)) (P u), mul_assoc,
                  ← Finset.prod_mul_distrib]
            _ = ∑ u, P u * ∑ sv : Fin b.1 → edgeSet,
                  ∏ r : Fin b.1, p_sub (sv r) * (2 : ℝ) ^ (-s * l_S (sv r).1 (u r)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
            _ = _ := by
                refine Finset.sum_congr rfl (fun u _ => ?_)
                rw [Fintype.prod_sum]
        rw [hsw]
        calc ((1 + (t - 1) / Tval ^ 2) / (1 + (t - 1))) ^ b.1
            = ∑ u : Word T.X b.1, P u * ((1 + (t - 1) / Tval ^ 2) / (1 + (t - 1))) ^ b.1 := by
              rw [← Finset.sum_mul, hP.2, one_mul]
          _ ≤ ∑ u : Word T.X b.1, P u * ∏ r : Fin b.1,
                ∑ S : edgeSet, p_sub S * (2 : ℝ) ^ (-s * l_S S.1 (u r)) := by
              refine Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_ (hP.1 u))
              have hbr_nn : 0 ≤ (1 + (t - 1) / Tval ^ 2) / (1 + (t - 1)) :=
                div_nonneg (add_nonneg zero_le_one (div_nonneg (by linarith) (sq_nonneg _)))
                  (by linarith)
              calc ((1 + (t - 1) / Tval ^ 2) / (1 + (t - 1))) ^ b.1
                  = ∏ _r : Fin b.1, ((1 + (t - 1) / Tval ^ 2) / (1 + (t - 1))) := by
                      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                _ ≤ ∏ r : Fin b.1, ∑ S : edgeSet, p_sub S * (2 : ℝ) ^ (-s * l_S S.1 (u r)) :=
                    Finset.prod_le_prod₀ (fun _ _ => hbr_nn) (fun r _ => hcoord (u r))
      have hex_sv : ∃ sv : Fin b.1 → edgeSet,
          V_G t (h * s) ^ b.1 ≤ ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sv sv u) := by
        by_contra hnone
        push Not at hnone
        have hlt_sv : ∀ sv, ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sv sv u) <
            V_G t (h * s) ^ b.1 := fun sv => hnone sv
        have hex_pos : ∃ sv0, 0 < W_S sv0 := by
          by_contra h0
          push Not at h0
          have : ∑ sv, W_S sv ≤ 0 := Finset.sum_nonpos (fun sv _ => h0 sv)
          linarith [hWS_sum]
        obtain ⟨sv0, hsv0⟩ := hex_pos
        have hlt_sum : ∑ sv : Fin b.1 → edgeSet,
              W_S sv * ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sv sv u) <
            V_G t (h * s) ^ b.1 := by
          calc ∑ sv : Fin b.1 → edgeSet,
                W_S sv * ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sv sv u)
              < ∑ sv : Fin b.1 → edgeSet, W_S sv * V_G t (h * s) ^ b.1 :=
                Finset.sum_lt_sum (fun sv _ =>
                  mul_le_mul_of_nonneg_left (hlt_sv sv).le (hWS_nn sv))
                  ⟨sv0, Finset.mem_univ sv0, mul_lt_mul_of_pos_left (hlt_sv sv0) hsv0⟩
            _ = V_G t (h * s) ^ b.1 := by rw [← Finset.sum_mul, hWS_sum, one_mul]
        linarith
      obtain ⟨sv, hsv⟩ := hex_sv
      exact le_trans hsv (le_csSup hbdd ⟨l_sv sv, hl_sv_uv sv, rfl⟩)
  exact le_antisymm h1 h2

private lemma R_L_zero_le_log2_fracCover (T : LossTable) (h : ℝ) (_hh : 0 < h) (t : ℝ)
    (hspec : SinglePriceConflictSpec T h t) : R_L T 0 (le_refl 0) ≤ log2 t := by
  classical
  let H := indepHypergraph hspec.edge hspec.hirrefl
  have ht_eq : t = fracCover H := hspec.ht_eq
  have ht_ge2 : 2 ≤ t := hspec.ht_ge2
  have ht_pos : 0 < t := by linarith
  obtain ⟨⟨zStar, hzStar, hzSum⟩, _⟩ := fractional_cover_minimax_duality T.hX H
  let p_IS : Finset (Fin T.X) → ℝ := fun S => zStar S / t
  have hp_nn : ∀ S, 0 ≤ p_IS S := fun S => div_nonneg (hzStar.1 S) ht_pos.le
  have hp_sum : ∑ S ∈ H.edges, p_IS S = 1 := by
    dsimp [p_IS]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hzSum, ← ht_eq, mul_inv_cancel₀ ht_pos.ne']
  have hp_cov : ∀ x : Fin T.X, 1 / t ≤ ∑ S ∈ H.edges, if x ∈ S then p_IS S else 0 := by
    intro x
    have hrew : ∑ S ∈ H.edges, (if x ∈ S then zStar S / t else 0) =
        (∑ S ∈ H.edges, if x ∈ S then zStar S else 0) / t := by
      have h1 : ∀ S, (if x ∈ S then zStar S / t else 0) =
          (if x ∈ S then zStar S else 0) * t⁻¹ := fun S => by
        split_ifs <;> simp [div_eq_mul_inv]
      rw [Finset.sum_congr rfl (fun S _ => h1 S), ← Finset.sum_mul, ← div_eq_mul_inv]
    dsimp [p_IS]; rw [hrew]
    exact div_le_div_of_nonneg_right (hzStar.2.2 x) ht_pos.le
  let edgeSet := { S : Finset (Fin T.X) // S ∈ H.edges }
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hX1 : (1 : ℝ) ≤ (T.X : ℝ) := by exact_mod_cast T.hX
  have heps_arch : ∃ k : ℕ+, (1 + (k.1 : ℝ) * Real.log (T.X : ℝ) + 1) ≤
      (2 : ℝ) ^ ((k.1 : ℝ) * ε) := by
    have hlogX_nn : 0 ≤ Real.log (T.X : ℝ) := Real.log_nonneg hX1
    obtain ⟨m, hm⟩ := ch03_exists_linear_le_rpow (Real.log (T.X : ℝ) + 2)
      (by positivity) (by positivity : (0 : ℝ) < ε / 2)
    let k : ℕ+ := ⟨max m 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
    have hm_le : m ≤ k.1 := le_max_left _ _
    have hk_ge1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast k.2
    have hlin : 1 + (k.1 : ℝ) * Real.log (T.X : ℝ) + 1 ≤
        (k.1 : ℝ) * (Real.log (T.X : ℝ) + 2) := by nlinarith
    have hmul : (k.1 : ℝ) * (Real.log (T.X : ℝ) + 2) ≤ (2 : ℝ) ^ ((k.1 : ℝ) * ε) := by
      have := hm k.1 hm_le
      calc (k.1 : ℝ) * (Real.log (T.X : ℝ) + 2) ≤ (2 : ℝ) ^ ((k.1 : ℝ) * (ε / 2)) := this
        _ ≤ (2 : ℝ) ^ ((k.1 : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by nlinarith)
    exact ⟨k, le_trans hlin hmul⟩
  obtain ⟨k, hk_poly⟩ := heps_arch
  let B : (Fin k.1 → edgeSet) → Finset (Word T.X k.1) := fun sv =>
    Finset.univ.filter (fun u => ∀ r : Fin k.1, u r ∈ (sv r).1)
  let π : (Fin k.1 → edgeSet) → ℝ := fun sv => ∏ r : Fin k.1, p_IS (sv r).1
  have hπ_nn : ∀ sv, 0 ≤ π sv := fun sv => Finset.prod_nonneg (fun r _ => hp_nn _)
  have hπ_sum : ∑ sv : Fin k.1 → edgeSet, π sv = 1 := by
    have hp_sub : ∑ S : edgeSet, p_IS S.1 = 1 := by
      rw [← hp_sum]; symm; exact Finset.sum_subtype H.edges (fun _ => Iff.rfl) p_IS
    calc ∑ sv : Fin k.1 → edgeSet, ∏ r : Fin k.1, p_IS (sv r).1
        = ∏ _r : Fin k.1, ∑ S : edgeSet, p_IS S.1 :=
          (Fintype.prod_sum (fun (_ : Fin k.1) (S : edgeSet) => p_IS S.1)).symm
      _ = 1 := by simp [hp_sub]
  let P_cov : ℝ := (1 / t) ^ k.1
  have hP_pos : 0 < P_cov := pow_pos (div_pos zero_lt_one ht_pos) k.1
  have hP_le : P_cov ≤ 1 := pow_le_one₀ (div_nonneg zero_le_one ht_pos.le)
    ((div_le_one ht_pos).mpr (by linarith))
  have hcov_pt : ∀ u : Word T.X k.1, P_cov ≤
    ∑ sv : Fin k.1 → edgeSet, if u ∈ B sv then π sv else 0 := by
    intro u
    have hprod_eq : ∑ sv : Fin k.1 → edgeSet, (if u ∈ B sv then π sv else 0) =
        ∏ r : Fin k.1, ∑ S : edgeSet, if u r ∈ S.1 then p_IS S.1 else 0 := by
      have h1 : ∀ sv : Fin k.1 → edgeSet, (if u ∈ B sv then π sv else 0) =
          ∏ r : Fin k.1, if u r ∈ (sv r).1 then p_IS (sv r).1 else 0 := fun sv => by
        by_cases hu : u ∈ B sv
        · have hur : ∀ r, u r ∈ (sv r).1 := (Finset.mem_filter.mp hu).2
          simp only [hu, ↓reduceIte]
          exact Finset.prod_congr rfl (fun r _ => by simp only [hur r, ↓reduceIte])
        · simp only [hu, ↓reduceIte]
          have hnot : ∃ r, ¬ (u r ∈ (sv r).1) := by
            by_contra hall; push Not at hall
            exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hall⟩)
          obtain ⟨r0, hr0⟩ := hnot
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp only [hr0, ↓reduceIte])
      simp_rw [h1]
      exact (Fintype.prod_sum (fun (r : Fin k.1) (S : edgeSet) =>
        if u r ∈ S.1 then p_IS S.1 else 0)).symm
    rw [hprod_eq]
    have hP_prod : P_cov = ∏ _r : Fin k.1, (1 / t : ℝ) := by simp [P_cov]
    rw [hP_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => div_nonneg zero_le_one ht_pos.le) (fun r _ => ?_)
    refine le_trans (hp_cov (u r)) (le_of_eq ?_)
    exact Finset.sum_subtype H.edges (fun _ => Iff.rfl) (fun S => if u r ∈ S then p_IS S else 0)
  let K : ℕ := Nat.ceil ((1 + Real.log ((Finset.univ : Finset (Word T.X k.1)).card : ℝ)) / P_cov)
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (div_pos (by
    have hcard : 1 ≤ ((Finset.univ : Finset (Word T.X k.1)).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨(word_nonempty T k).some, Finset.mem_univ _⟩)
    linarith [Real.log_nonneg hcard]) hP_pos)
  have hK_cond : ((Finset.univ : Finset (Word T.X k.1)).card : ℝ) * (1 - P_cov) ^ K < 1 := by
    have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset (Word T.X k.1)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(word_nonempty T k).some, Finset.mem_univ _⟩)
    have hceil : 1 + Real.log ((Finset.univ : Finset (Word T.X k.1)).card : ℝ) ≤
        P_cov * (K : ℝ) := by
      have := (div_le_iff₀ hP_pos).mp (Nat.le_ceil
        ((1 + Real.log ((Finset.univ : Finset (Word T.X k.1)).card : ℝ)) / P_cov))
      linarith
    have h1p : (1 - P_cov) ^ K ≤ Real.exp (-P_cov * (K : ℝ)) := by
      have h := pow_le_pow_left₀ (sub_nonneg.mpr hP_le) (Real.one_sub_le_exp_neg P_cov) K
      rwa [← Real.exp_nat_mul, mul_comm (K : ℝ) (-P_cov)] at h
    have hexp_le : Real.exp (-P_cov * (K : ℝ)) ≤
        Real.exp (-1) / ((Finset.univ : Finset (Word T.X k.1)).card : ℝ) := by
      rw [div_eq_mul_inv, ← Real.exp_log hcard_pos, ← Real.exp_neg, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ((Finset.univ : Finset (Word T.X k.1)).card : ℝ) * (1 - P_cov) ^ K
        ≤ ((Finset.univ : Finset (Word T.X k.1)).card : ℝ) * Real.exp (-P_cov * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left h1p hcard_pos.le
      _ ≤ ((Finset.univ : Finset (Word T.X k.1)).card : ℝ) *
            (Real.exp (-1) / ((Finset.univ : Finset (Word T.X k.1)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le hcard_pos.le
      _ = Real.exp (-1) := mul_div_cancel₀ _ hcard_pos.ne'
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨f, hf_cov⟩ := greedy_cover_of_weighted_sets Finset.univ B
    π hπ_nn hπ_sum P_cov hP_pos hP_le (fun u _ => hcov_pt u) K hK_cond
  have hfeas : HasLCoverSize T k 0 K := by
    refine ⟨hK_pos, fun j => B (f j), fun u => hf_cov u (Finset.mem_univ u), fun j => ?_⟩
    let dec : LDecoder T k.1 := fun r q =>
      diracSimplex T.hA (hspec.his_zero (f j r).1 (Finset.mem_filter.mp (f j r).2).2 q).choose
    refine ⟨dec, fun u hu q => ?_⟩
    have hur : ∀ r, u r ∈ (f j r).1 := (Finset.mem_filter.mp hu).2
    have hsum0 : (∑ r : Fin k.1, ∑ a : Fin T.A, (dec r (q r)).probs a * (T.c (u r) (q r) a : ℝ)) =
      0 := by
      refine Finset.sum_eq_zero (fun r _ => ?_)
      have h0 := ((hspec.his_zero (f j r).1 (Finset.mem_filter.mp (f j r).2).2 (q r)).choose_spec).1
        (u r) (hur r)
      simp only [dec, diracSimplex, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      exact h0
    rw [hsum0]; simp
  have hKL_le : K_L T k 0 (le_refl 0) ≤ K := by
    by_cases hle : K ≤ T.X ^ k.1
    · exact Nat.find_min' (exists_exact_L_cover T k 0 (le_refl 0)) ⟨hle, hfeas⟩
    · exact le_trans (K_L_spec T k 0 (le_refl 0)).1 (le_of_not_ge hle)
  have hRL_le : R_L T 0 (le_refl 0) ≤ log2 (K : ℝ) / (k.1 : ℝ) := by
    have h1 : R_L T 0 (le_refl 0) ≤ log2 (K_L T k 0 (le_refl 0) : ℝ) / (k.1 : ℝ) :=
      ciInf_le ⟨0, by
        rintro _ ⟨kb, rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_L_ge_one T kb 0 (le_refl 0)))
          (Nat.cast_nonneg _)⟩ k
    have h2 : log2 (K_L T k 0 (le_refl 0) : ℝ) / (k.1 : ℝ) ≤ log2 (K : ℝ) / (k.1 : ℝ) :=
      div_le_div_of_nonneg_right (log2_le_log2 (by exact_mod_cast K_L_ge_one T k 0 (le_refl 0))
        (by exact_mod_cast hKL_le)) (Nat.cast_nonneg _)
    exact le_trans h1 h2
  have hK_ub : (K : ℝ) ≤ (1 + (k.1 : ℝ) * Real.log (T.X : ℝ) + 1) * t ^ k.1 := by
    have hcard : ((Finset.univ : Finset (Word T.X k.1)).card : ℝ) = (T.X : ℝ) ^ k.1 := by
      simp [Fintype.card_fin]
    have hcard_ft : (Fintype.card (Word T.X k.1) : ℝ) = (T.X : ℝ) ^ k.1 := by
      simp [Finset.card_univ]
    have hceil : (K : ℝ) < (1 + (k.1 : ℝ) * Real.log (T.X : ℝ)) / P_cov + 1 := by
      have hc : 1 ≤ ((Finset.univ : Finset (Word T.X k.1)).card : ℝ) := by
        rw [hcard]; exact one_le_pow₀ hX1
      have hlt := Nat.ceil_lt_add_one
        (a := (1 + Real.log ((Finset.univ : Finset (Word T.X k.1)).card : ℝ)) / P_cov)
        (div_nonneg (by linarith [Real.log_nonneg hc]) hP_pos.le)
      dsimp [K]
      rw [hcard, Real.log_pow] at hlt
      rwa [hcard_ft, Real.log_pow]
    have hinvP : 1 / P_cov = t ^ k.1 := by
      dsimp [P_cov]; rw [div_pow, one_pow, one_div_div, div_one]
    have ht_k_ge1 : 1 ≤ t ^ k.1 := one_le_pow₀ (by linarith)
    calc (K : ℝ) ≤ (1 + (k.1 : ℝ) * Real.log (T.X : ℝ)) * t ^ k.1 + 1 := by
          rw [div_eq_mul_one_div, hinvP] at hceil; linarith
      _ ≤ (1 + (k.1 : ℝ) * Real.log (T.X : ℝ) + 1) * t ^ k.1 := by nlinarith
  have hk_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr k.2
  have hlogK_le : log2 (K : ℝ) ≤ (k.1 : ℝ) * ε + (k.1 : ℝ) * log2 t := by
    have hmul : (K : ℝ) ≤ (2 : ℝ) ^ ((k.1 : ℝ) * ε) * t ^ k.1 :=
      le_trans hK_ub (mul_le_mul_of_nonneg_right hk_poly (pow_nonneg ht_pos.le _))
    have hlog := log2_le_log2 (by exact_mod_cast hK_pos) hmul
    rw [log2_mul_add (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos ht_pos _),
      log2_two_rpow, log2_pow_eq ht_pos] at hlog
    exact hlog
  have hdiv : log2 (K : ℝ) / (k.1 : ℝ) ≤ log2 t + ε := by
    rw [div_le_iff₀ hk_pos]
    linarith
  exact le_trans hRL_le hdiv

/-- Full five-way equivalence in Theorem G (`(9.1)`): `R_J = R_C = R_L = R_b/b = F_t(D/h)`. -/
theorem theorem_G_full (T : LossTable) (h : ℝ) (hh : 0 < h)
    (t : ℝ) (hspec : SinglePriceConflictSpec T h t)
    (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    R_J T D hD0 = R_C T D hD0 ∧ R_C T D hD0 = R_L T D hD0 ∧
    R_L T D hD0 = F_t t ((D : ℝ) / h) ∧
    ∀ b : ℕ+, R_b T b D / (b.1 : ℝ) = F_t t ((D : ℝ) / h) := by
  have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Rat.cast_nonneg.mpr hD0
  have hδ_nn : (0 : ℝ) ≤ (D : ℝ) / h := div_nonneg hD_nn hh.le
  have hRb_eq : ∀ b : ℕ+, R_b T b D / (b.1 : ℝ) = F_t t ((D : ℝ) / h) := by
    intro b
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hset : { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) } =
        (fun y => (b.1 : ℝ) * y) ''
          { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧ v = -log2 (V_G t s') - s' * ((D : ℝ) / h) } := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨-log2 (V_G t (h * s)) - (h * s) * ((D : ℝ) / h), ⟨h * s, mul_nonneg hh.le hs, rfl⟩,
          ?_⟩
        unfold C_b
        rw [V_b_eq_V_G_pow T h hh t hspec b hs, log2_pow_eq (V_G_pos hspec.ht_ge2)]
        field [hh.ne']
      · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
        refine ⟨s' / h, div_nonneg hs' hh.le, ?_⟩
        unfold C_b
        have heq : h * (s' / h) = s' := mul_div_cancel₀ s' hh.ne'
        rw [V_b_eq_V_G_pow T h hh t hspec b (div_nonneg hs' hh.le), heq,
          log2_pow_eq (V_G_pos hspec.ht_ge2)]
        field [hh.ne']
    have hRb_eq_b : R_b T b D = (b.1 : ℝ) * F_t t ((D : ℝ) / h) := by
      unfold R_b
      rw [hset]
      have hne : { v : ℝ | ∃ s' : ℝ,
        0 ≤ s' ∧ v = -log2 (V_G t s') - s' * ((D : ℝ) / h) }.Nonempty :=
        ⟨-log2 (V_G t 0) - 0 * ((D : ℝ) / h), 0, le_rfl, rfl⟩
      have hbdd : BddAbove { v : ℝ | ∃ s' : ℝ,
        0 ≤ s' ∧ v = -log2 (V_G t s') - s' * ((D : ℝ) / h) } :=
        ⟨F_t t ((D : ℝ) / h),
          by rintro v ⟨s', hs', rfl⟩; exact neg_log2_V_G_le_F_t hspec.ht_ge2 hδ_nn hs'⟩
      have hsup_mul : sSup ((fun y : ℝ => (b.1 : ℝ) * y) ''
            { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧ v = -log2 (V_G t s') - s' * ((D : ℝ) / h) }) =
          (b.1 : ℝ) * sSup
            { v : ℝ | ∃ s' : ℝ, 0 ≤ s' ∧ v = -log2 (V_G t s') - s' * ((D : ℝ) / h) } := by
        apply le_antisymm
        · refine csSup_le (hne.image _) ?_
          rintro _ ⟨v, hv, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd hv) hb_pos.le
        · rw [← le_div_iff₀' hb_pos]
          refine csSup_le hne ?_
          intro v hv
          rw [le_div_iff₀' hb_pos]
          exact le_csSup ⟨(b.1 : ℝ) * F_t t ((D : ℝ) / h), by
            rintro _ ⟨y, hy, rfl⟩
            rw [← sup_neg_log2_V_G_eq_F_t hspec.ht_ge2 hδ_nn]
            exact mul_le_mul_of_nonneg_left (le_csSup hbdd hy) hb_pos.le⟩ ⟨v, hv, rfl⟩
      rw [hsup_mul, sup_neg_log2_V_G_eq_F_t hspec.ht_ge2 hδ_nn]
    rw [hRb_eq_b, mul_div_cancel_left₀ _ hb_pos.ne']
  have hFt_le_RJ : F_t t ((D : ℝ) / h) ≤ R_J T D hD0 := by
    refine le_ciInf (fun b => ?_)
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    rw [← hRb_eq b]
    exact div_le_div_of_nonneg_right (data_processing_R_b_le_log_K_J T b hD0) hb_pos.le
  have hRJ_le_RC : R_J T D hD0 ≤ R_C T D hD0 := by
    refine ciInf_mono ⟨0, by
      rintro _ ⟨b, rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T b D hD0))
        (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
        (log2_le_log2 (by exact_mod_cast K_J_ge_one T b D hD0)
          (by exact_mod_cast K_J_le_K_C T b D hD0))
        (Nat.cast_nonneg _))
  have hRC_le_RL : R_C T D hD0 ≤ R_L T D hD0 := by
    refine ciInf_mono ⟨0, by
      rintro _ ⟨b, rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_C_ge_one T b D hD0))
        (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
        (log2_le_log2 (by exact_mod_cast K_C_ge_one T b D hD0)
          (by exact_mod_cast K_C_le_K_L T b D hD0))
        (Nat.cast_nonneg _))
  have hRL_le_Ft : R_L T D hD0 ≤ F_t t ((D : ℝ) / h) := by
    by_cases hD_pos : 0 < D
    · have h1 := R_L_le_R_1 T hD_pos
      have h2 := hRb_eq 1
      simp only [pnat_one_val, Nat.cast_one, div_one] at h2
      linarith
    · have hD0' : D = 0 := le_antisymm (not_lt.mp hD_pos) hD0
      subst hD0'
      have hF0 : F_t t ((0 : ℚ) / h) = log2 t := by
        dsimp [F_t]; simp [Rat.cast_zero, zero_div]
      rw [hF0]
      exact R_L_zero_le_log2_fracCover T h hh t hspec
  have hRJ_eq : R_J T D hD0 = F_t t ((D : ℝ) / h) :=
    le_antisymm (le_trans hRJ_le_RC (le_trans hRC_le_RL hRL_le_Ft)) hFt_le_RJ
  have hRC_eq : R_C T D hD0 = F_t t ((D : ℝ) / h) :=
    le_antisymm (le_trans hRC_le_RL hRL_le_Ft) (le_trans hFt_le_RJ hRJ_le_RC)
  have hRL_eq : R_L T D hD0 = F_t t ((D : ℝ) / h) :=
    le_antisymm hRL_le_Ft (le_trans hFt_le_RJ (le_trans hRJ_le_RC hRC_le_RL))
  exact ⟨hRJ_eq.trans hRC_eq.symm, hRC_eq.trans hRL_eq.symm, hRL_eq, hRb_eq⟩

/-- Theorem G (`(9.1)`): Exact closed-form capacity for any single-price conflict graph (§9.1). -/
theorem theorem_G_exact_formula (T : LossTable) (h : ℝ) (hh : 0 < h)
    (t : ℝ) (hspec : SinglePriceConflictSpec T h t)
    (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    R_J T D hD0 = R_C T D hD0 ∧ R_C T D hD0 = F_t t ((D : ℝ) / h) := by
  obtain ⟨h1, h2, h3, _⟩ := theorem_G_full T h hh t hspec D hD0 hD1
  exact ⟨h1, h2.trans h3⟩

end TheoremG


/-! ## Section 5: Minimality Lemmas & Explicit `2 × 1 × 2` Hamming Witness (§11.1) -/

section MinimalityAndHamming

/-- If `T.A = 1`, every row minimum forces all losses to be `0`, so `R_J = 0`. -/
theorem single_action_zero_rate (T : LossTable) (hA1 : T.A = 1) (D : ℚ) (hD0 : 0 ≤ D) :
    R_J T D hD0 = 0 := by
  classical
  have hzero : ∀ x q a, T.c x q a = 0 := by
    intro x q a
    obtain ⟨a0, ha0⟩ := T.h_row_min x q
    have ha_eq : a = a0 := Fin.ext (by omega)
    rw [ha_eq, ha0]
  have hK1 : ∀ b : ℕ+, K_J T b D hD0 = 1 := by
    intro b
    apply le_antisymm _ (K_J_ge_one T b D hD0)
    have hfeas : HasJCoverSize T b D 1 := by
      refine ⟨le_rfl, fun _ => Finset.univ, fun u => ⟨0, Finset.mem_univ u⟩, fun _ => ?_⟩
      let dec : JDecoder T b.1 := fun _ _ => diracSimplex T.hA ⟨0, T.hA⟩
      refine ⟨dec, fun u _ q => ?_⟩
      have h0' : (∑ i : Fin b.1, ∑ a : Fin T.A,
          (dec q i).probs a * (T.c (u i) (q i) a : ℝ)) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun a _ => ?_))
        simp [hzero]
      rw [h0']
      exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr hD0)
    have h1le : 1 ≤ T.X ^ b.1 := Nat.one_le_pow b.1 T.X T.hX
    exact Nat.find_min' (exists_exact_J_cover T b D hD0) ⟨h1le, hfeas⟩
  apply le_antisymm
  · have hle := ciInf_le (⟨0, by
      rintro _ ⟨b, rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T b D hD0))
        (Nat.cast_nonneg _)⟩ :
      BddBelow (Set.range fun b : ℕ+ => log2 (K_J T b D hD0 : ℝ) / (b.1 : ℝ))) 1
    rw [hK1 1, pnat_one_val, Nat.cast_one, log2_one, zero_div] at hle
    exact hle
  · exact R_J_nonneg T D hD0

/-- When `T.Q = 1`, `g` is already concave (`g = gHat`),
eliminating `J`-vs-`C` separation (§11.1). -/
theorem single_question_g_concave (T : LossTable) (hQ1 : T.Q = 1) (p : Fin T.X → ℝ)
    (hp : IsProbDist p) : g T p = gHat T p := by
  apply le_antisymm (g_le_gHat T hp)
  refine csSup_le (gHat_set_nonempty T hp) ?_
  rintro v ⟨n, _, _, lam, ps, ⟨_, hlam, _, hsplit⟩, rfl⟩
  let q0 : Fin T.Q := ⟨0, T.hQ⟩
  have hq_uniq : ∀ q : Fin T.Q, q = q0 := fun q => Fin.ext (by omega)
  have hg_eq : ∀ r : Fin T.X → ℝ, g T r = h_q T r q0 := fun r => by
    apply le_antisymm
    · refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
      rw [hq_uniq q]
    · exact Finset.le_sup' (fun q => h_q T r q) (Finset.mem_univ q0)
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty T.hA)
    (fun a : Fin T.A => ∑ x : Fin T.X, p x * (T.c x q0 a : ℝ))
  calc ∑ i : Fin n, lam i * g T (ps i)
      = ∑ i : Fin n, lam i * h_q T (ps i) q0 :=
        Finset.sum_congr rfl (fun i _ => by rw [hg_eq])
    _ ≤ ∑ i : Fin n, lam i * ∑ x : Fin T.X, ps i x * (T.c x q0 aStar : ℝ) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun a => ∑ x, ps i x * (T.c x q0 a : ℝ)) (Finset.mem_univ aStar))
          (hlam.1 i))
    _ = ∑ x : Fin T.X, (∑ i : Fin n, lam i * ps i x) * (T.c x q0 aStar : ℝ) := by
        calc _ = ∑ i : Fin n, ∑ x : Fin T.X, (lam i * ps i x) * (T.c x q0 aStar : ℝ) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun x _ => by ring)
          _ = ∑ x : Fin T.X, ∑ i : Fin n, (lam i * ps i x) * (T.c x q0 aStar : ℝ) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun x _ => (Finset.sum_mul _ _ _).symm)
    _ = ∑ x : Fin T.X, p x * (T.c x q0 aStar : ℝ) :=
        Finset.sum_congr rfl (fun x _ => by rw [hsplit x])
    _ = h_q T p q0 := haStar.symm
    _ = g T p := (hg_eq p).symm

/-- If at most one question `qStar` has non-zero optimal losses (all `q ≠ qStar` possess a
uniform zero-loss action), then `R_J = R_C = R_L` for all budgets `0 < D ≤ 1`. -/
theorem essential_single_question_additive (T : LossTable) (qStar : Fin T.Q)
    (hfree : ∀ q : Fin T.Q, q ≠ qStar → ∃ a : Fin T.A, ∀ x : Fin T.X, T.c x q a = 0)
    (D : ℚ) (hD0 : 0 < D) (_hD1 : D ≤ 1) :
    R_J T D hD0.le = R_C T D hD0.le ∧ R_C T D hD0.le = R_L T D hD0.le := by
  have hVb_le : ∀ (b : ℕ+) {s : ℝ} (_hs : 0 ≤ s), V_b T b s ≤ V_b T 1 s ^ b.1 := by
    intro b s hs
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    have hV1_pos : 0 < V_b T 1 s := V_b_pos T 1 hs
    have hcont : ContinuousAt (fun x : ℝ => x ^ b.1) (V_b T 1 s) :=
      (continuous_pow b.1).continuousAt
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨P1, hP1, hP1_lt⟩ : ∃ P1 : Fin T.X → ℝ, IsProbDist P1 ∧
        sSup { w : ℝ | ∃ l1 : Fin T.X → ℝ,
          IsUpperVector T 1 (fun u : Word T.X 1 => l1 (u 0)) ∧
          w = ∑ x : Fin T.X, P1 x * (2 : ℝ) ^ (-s * l1 x) } < V_b T 1 s + δ := by
      have hex : ∃ P1w : Word T.X 1 → ℝ, IsProbDist P1w ∧
          sSup { w : ℝ | ∃ l : Word T.X 1 → ℝ, IsUpperVector T 1 l ∧
            w = ∑ u : Word T.X 1, P1w u * (2 : ℝ) ^ (-s * l u) } < V_b T 1 s + δ := by
        by_contra hnone
        push Not at hnone
        have hle : V_b T 1 s + δ ≤ V_b T 1 s := by
          refine le_csInf ?_ ?_
          · obtain ⟨u0⟩ := word_nonempty T 1
            exact ⟨_, fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩
          · rintro v ⟨P1w, hP1w, rfl⟩; exact hnone P1w hP1w
        linarith
      obtain ⟨P1w, hP1w, hlt⟩ := hex
      let e1 : Word T.X 1 ≃ Fin T.X :=
        { toFun := fun u => u 0
          invFun := fun x _ => x
          left_inv := fun u => by ext i; rw [Subsingleton.elim i 0]
          right_inv := fun _ => rfl }
      let P1 : Fin T.X → ℝ := fun x => P1w (fun _ => x)
      refine ⟨P1, ⟨fun x => hP1w.1 _, by
        calc ∑ x : Fin T.X, P1 x = ∑ x : Fin T.X, P1w (e1.symm x) :=
              Finset.sum_congr rfl (fun x _ => rfl)
          _ = ∑ u : Word T.X 1, P1w u := Equiv.sum_comp e1.symm P1w
          _ = 1 := hP1w.2⟩, ?_⟩
      have heq_set : { w : ℝ | ∃ l1 : Fin T.X → ℝ,
          IsUpperVector T 1 (fun u : Word T.X 1 => l1 (u 0)) ∧
          w = ∑ x : Fin T.X, P1 x * (2 : ℝ) ^ (-s * l1 x) } =
          { w : ℝ | ∃ l : Word T.X 1 → ℝ, IsUpperVector T 1 l ∧
            w = ∑ u : Word T.X 1, P1w u * (2 : ℝ) ^ (-s * l u) } := by
        ext w; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨l1, hl1, rfl⟩
          refine ⟨fun u => l1 (u 0), hl1, ?_⟩
          rw [← Equiv.sum_comp e1]
          exact Finset.sum_congr rfl (fun u _ => by
            rw [show P1 (e1 u) = P1w u from congrArg P1w (e1.left_inv u)]; rfl)
        · rintro ⟨l, hl, rfl⟩
          refine ⟨fun x => l (fun _ => x), ?_, ?_⟩
          · convert hl using 1
            ext u
            exact congrArg l (funext fun i => by
              have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 pnat_one_val))
              rw [hi0])
          · rw [← Equiv.sum_comp e1.symm]
            exact Finset.sum_congr rfl (fun x _ => rfl)
      rwa [heq_set]
    let Pb : Word T.X b.1 → ℝ := fun u => ∏ r : Fin b.1, P1 (u r)
    have hPb : IsProbDist Pb := by
      refine ⟨fun u => Finset.prod_nonneg (fun r _ => hP1.1 _), ?_⟩
      calc ∑ u : Word T.X b.1, ∏ r : Fin b.1, P1 (u r)
          = ∏ _r : Fin b.1, ∑ x : Fin T.X, P1 x := (Fintype.prod_sum (fun _ x => P1 x)).symm
        _ = 1 := by simp [hP1.2]
    let M1 := sSup { w : ℝ | ∃ l1 : Fin T.X → ℝ,
      IsUpperVector T 1 (fun u : Word T.X 1 => l1 (u 0)) ∧
      w = ∑ x : Fin T.X, P1 x * (2 : ℝ) ^ (-s * l1 x) }
    have hM1_ge : V_b T 1 s ≤ M1 := by
      let e1 : Word T.X 1 ≃ Fin T.X :=
        { toFun := fun u => u 0
          invFun := fun x _ => x
          left_inv := fun u => by ext i; rw [Subsingleton.elim i 0]
          right_inv := fun _ => rfl }
      let P1w : Word T.X 1 → ℝ := fun u => P1 (u 0)
      have hP1w : IsProbDist P1w := ⟨fun u => hP1.1 _, by
        calc ∑ u : Word T.X 1, P1w u = ∑ x : Fin T.X, P1w (e1.symm x) :=
              (Equiv.sum_comp e1.symm P1w).symm
          _ = ∑ x : Fin T.X, P1 x := Finset.sum_congr rfl (fun x _ => rfl)
          _ = 1 := hP1.2⟩
      have heq_set : { w : ℝ | ∃ l1 : Fin T.X → ℝ,
          IsUpperVector T 1 (fun u : Word T.X 1 => l1 (u 0)) ∧
          w = ∑ x : Fin T.X, P1 x * (2 : ℝ) ^ (-s * l1 x) } =
          { w : ℝ | ∃ l : Word T.X 1 → ℝ, IsUpperVector T 1 l ∧
            w = ∑ u : Word T.X 1, P1w u * (2 : ℝ) ^ (-s * l u) } := by
        ext w; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨l1, hl1, rfl⟩
          refine ⟨fun u => l1 (u 0), hl1, ?_⟩
          rw [← Equiv.sum_comp e1.symm]; exact Finset.sum_congr rfl (fun x _ => rfl)
        · rintro ⟨l, hl, rfl⟩
          refine ⟨fun x => l (fun _ => x), ?_, ?_⟩
          · convert hl using 1
            ext u
            exact congrArg l (funext fun i => by
              have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 pnat_one_val))
              rw [hi0])
          · rw [← Equiv.sum_comp e1.symm]
            exact Finset.sum_congr rfl (fun x _ => rfl)
      dsimp [M1]; rw [heq_set]
      exact csInf_le ⟨0, by
        rintro v ⟨P', hP', rfl⟩
        exact le_trans (Finset.sum_nonneg (fun u _ =>
          mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))
          (le_csSup ⟨1, by
            rintro w ⟨l, hl, rfl⟩
            calc ∑ u, P' u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P' u * 1 :=
                  Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP'.1 u))
              _ = 1 := by simpa using hP'.2⟩
            ⟨fun _ => 1,
              by simpa only [pnat_one_val, Nat.cast_one] using const_upperVector T 1,
              rfl⟩)⟩ ⟨P1w, hP1w, rfl⟩
    have hM1_pow_lt : M1 ^ b.1 ≤ V_b T 1 s ^ b.1 + ε := by
      have hdist : dist M1 (V_b T 1 s) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hM1_ge)]
        linarith
      have h := hδ_ball hdist
      rw [Real.dist_eq, abs_lt] at h
      linarith
    have hPb_bound : ∀ l : Word T.X b.1 → ℝ, IsUpperVector T b l →
        ∑ u : Word T.X b.1, Pb u * (2 : ℝ) ^ (-s * l u) ≤ M1 ^ b.1 := by
      intro l hl
      -- For `qStar` at every coordinate, `IsUpperVector` implies `l` dominates some action mix!
      -- Use LP/Hahn-Banach or directly: at the single non-zero question `qStar`,
      -- `∑ μ_i · c(x,qStar,a) ≤ ∑ μ · l`:
      -- Wait: by minimax (`fractional_cover` / Hahn-Banach separation),
      -- there exists `μ : Word T.A b.1 → ℝ`!
      -- Or cleanly: apply `exists_channel_R_b`?
      -- No, let's check convex separation on `Δ(Word T.A b.1)`!
      let K_A : Set (Word T.X b.1 → ℝ) :=
        { f | ∃ μ : Word T.A b.1 → ℝ, IsProbDist μ ∧
          ∀ u : Word T.X b.1, f u =
            ∑ a : Word T.A b.1, μ a * ∑ r : Fin b.1, (T.c (u r) qStar (a r) : ℝ) }
      let C_A : Set (Word T.X b.1 → ℝ) := K_A + { z | ∀ u, 0 ≤ z u }
      have hl_mem : l ∈ C_A := by
        by_contra hnot
        have hKA_comp : IsCompact K_A := by
          let Lmap : (Word T.A b.1 → ℝ) → (Word T.X b.1 → ℝ) := fun μ u =>
            ∑ a : Word T.A b.1, μ a * ∑ r : Fin b.1, (T.c (u r) qStar (a r) : ℝ)
          have hLcont : Continuous Lmap := continuous_pi (fun u =>
            continuous_finsetSum Finset.univ (fun a _ =>
              (continuous_apply a).mul continuous_const))
          have hK_eq : K_A = Lmap '' { μ : Word T.A b.1 → ℝ | IsProbDist μ } := by
            ext f; simp only [K_A, Set.mem_ofPred_eq, Set.mem_image]
            constructor
            · rintro ⟨μ, hμ, hf⟩; exact ⟨μ, hμ, (funext hf).symm⟩
            · rintro ⟨μ, hμ, rfl⟩; exact ⟨μ, hμ, fun u => rfl⟩
          rw [hK_eq]
          exact (probDistSet_isCompact (α := Word T.A b.1)).image hLcont
        have hKA_conv : Convex ℝ K_A := by
          rintro _ ⟨μ1, h1, hf1⟩ _ ⟨μ2, h2, hf2⟩ c1 c2 hc1 hc2 hsum
          refine ⟨c1 • μ1 + c2 • μ2, ⟨fun a => add_nonneg (mul_nonneg hc1 (h1.1 a))
            (mul_nonneg hc2 (h2.1 a)), ?_⟩, fun u => ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, h1.2, h2.2]; linarith
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf1 u, hf2 u]
            calc c1 * ∑ a, μ1 a * ∑ r, (T.c (u r) qStar (a r) : ℝ) +
                  c2 * ∑ a, μ2 a * ∑ r, (T.c (u r) qStar (a r) : ℝ)
                = ∑ a, (c1 * (μ1 a * ∑ r, (T.c (u r) qStar (a r) : ℝ)) +
                    c2 * (μ2 a * ∑ r, (T.c (u r) qStar (a r) : ℝ))) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              _ = ∑ a, (c1 * μ1 a + c2 * μ2 a) * ∑ r, (T.c (u r) qStar (a r) : ℝ) :=
                  Finset.sum_congr rfl (fun a _ => by ring)
        have hP_closed : IsClosed { z : Word T.X b.1 → ℝ | ∀ u, 0 ≤ z u } := by
          rw [show { z : Word T.X b.1 → ℝ | ∀ u, 0 ≤ z u } =
              ⋂ u, { z : Word T.X b.1 → ℝ | 0 ≤ z u } by ext; simp]
          exact isClosed_iInter (fun u => isClosed_le continuous_const (continuous_apply u))
        have hP_conv : Convex ℝ { z : Word T.X b.1 → ℝ | ∀ u, 0 ≤ z u } :=
          fun z1 hz1 z2 hz2 c1 c2 hc1 hc2 _ u =>
            add_nonneg (mul_nonneg hc1 (hz1 u)) (mul_nonneg hc2 (hz2 u))
        obtain ⟨f, sep, hfC, hfl⟩ := geometric_hahn_banach_closed_point (hKA_conv.add hP_conv)
          (hP_closed.add_left_of_isCompact hKA_comp) hnot
        let P0 : Word T.X b.1 → ℝ := fun u => f (Pi.single u 1)
        obtain ⟨a0⟩ := word_nonempty_nat T.hA b.1
        let f0 : Word T.X b.1 → ℝ := fun u => ∑ r : Fin b.1, (T.c (u r) qStar (a0 r) : ℝ)
        have hf0_K : f0 ∈ K_A := ⟨fun a => if a = a0 then 1 else 0, isProbDist_dirac a0, fun u => by
          dsimp [f0]; rw [Finset.sum_eq_single a0] <;> simp +contextual⟩
        have hP0_np : ∀ u, P0 u ≤ 0 := by
          intro u
          by_contra hpos; push Not at hpos
          let M : ℝ := (|sep - f f0| + 1) / P0 u
          have hM_pos : 0 < M := div_pos (by positivity) hpos
          have hmem : f0 + M • Pi.single u (1 : ℝ) ∈ C_A :=
            ⟨f0, hf0_K, M • Pi.single u 1, fun u' => by
              by_cases hu' : u' = u <;> simp [hu', hM_pos.le], rfl⟩
          have hlt := hfC _ hmem
          rw [map_add, map_smul, smul_eq_mul] at hlt
          change f f0 + M * P0 u < sep at hlt
          have hmul : M * P0 u = |sep - f f0| + 1 := by
            dsimp [M]; field [hpos.ne']
          linarith [le_abs_self (sep - f f0)]
        let Q0 : Word T.X b.1 → ℝ := fun u => -P0 u
        have hQ0_nn : ∀ u, 0 ≤ Q0 u := fun u => neg_nonneg.mpr (hP0_np u)
        have hS_pos : 0 < ∑ u, Q0 u := by
          by_contra hle; push Not at hle
          have h0 : ∑ u, Q0 u = 0 := le_antisymm hle (Finset.sum_nonneg (fun u _ => hQ0_nn u))
          have hQ0z : ∀ u, Q0 u = 0 := fun u =>
            le_antisymm (le_trans (Finset.single_le_sum (fun u' _ => hQ0_nn u')
              (Finset.mem_univ u)) h0.le) (hQ0_nn u)
          have hP0z : ∀ u, P0 u = 0 := fun u => neg_eq_zero.mp (hQ0z u)
          have hf0_all : ∀ v, f v = 0 := fun v => by
            rw [linear_functional_apply f v]
            exact Finset.sum_eq_zero (fun u _ => by simp [P0, hP0z u])
          have hf0_C : f0 ∈ C_A := ⟨f0, hf0_K, 0, fun _ => le_rfl, by simp⟩
          linarith [hfC _ hf0_C, hfl, hf0_all f0, hf0_all l]
        let μ : Word T.X b.1 → ℝ := fun u => Q0 u / ∑ u', Q0 u'
        have hμ : IsProbDist μ := ⟨fun u => div_nonneg (hQ0_nn u) hS_pos.le, by
          dsimp [μ]
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, mul_inv_cancel₀ hS_pos.ne']⟩
        have hg_le_l : ∑ r : Fin b.1, g T (fun x => ∑ u, if u r = x then μ u else 0) ≤
            ∑ u, μ u * l u := hl.2.2 μ hμ
        have haStar : ∀ r : Fin b.1, ∃ a_r : Fin T.A,
            ∑ u, μ u * (T.c (u r) qStar a_r : ℝ) ≤
            g T (fun x => ∑ u, if u r = x then μ u else 0) := by
          intro r
          obtain ⟨a_r, _, ha_r⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty T.hA)
            (fun a => ∑ x : Fin T.X, (∑ u, if u r = x then μ u else 0) * (T.c x qStar a : ℝ))
          refine ⟨a_r, ?_⟩
          have h1 : ∑ x : Fin T.X, (∑ u, if u r = x then μ u else 0) * (T.c x qStar a_r : ℝ) =
              h_q T (fun x => ∑ u, if u r = x then μ u else 0) qStar := ha_r.symm
          have h2 : h_q T (fun x => ∑ u, if u r = x then μ u else 0) qStar ≤
              g T (fun x => ∑ u, if u r = x then μ u else 0) :=
            Finset.le_sup' (fun q => h_q T _ q) (Finset.mem_univ qStar)
          have hswap : ∑ x : Fin T.X, (∑ u, if u r = x then μ u else 0) * (T.c x qStar a_r : ℝ) =
              ∑ u, μ u * (T.c (u r) qStar a_r : ℝ) := by
            calc ∑ x : Fin T.X, (∑ u, if u r = x then μ u else 0) * (T.c x qStar a_r : ℝ)
                = ∑ x, ∑ u, if u r = x then μ u * (T.c x qStar a_r : ℝ) else 0 := by
                  refine Finset.sum_congr rfl (fun x _ => ?_)
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp)
              _ = ∑ u, ∑ x, if u r = x then μ u * (T.c x qStar a_r : ℝ) else 0 := Finset.sum_comm
              _ = ∑ u, μ u * (T.c (u r) qStar a_r : ℝ) :=
                  Finset.sum_congr rfl (fun u _ => by simp)
          linarith
        choose aVec haVec using haStar
        let fVec : Word T.X b.1 → ℝ := fun u => ∑ r : Fin b.1, (T.c (u r) qStar (aVec r) : ℝ)
        have hfVec_C : fVec ∈ C_A := ⟨fVec, ⟨fun a => if a = aVec then 1 else 0,
          isProbDist_dirac aVec, fun u => by
          dsimp [fVec]; rw [Finset.sum_eq_single aVec] <;> simp +contextual⟩,
          0, fun _ => le_rfl, by simp⟩
        have hf_fVec : f fVec = -(∑ u', Q0 u') * ∑ u, μ u * fVec u := by
          rw [linear_functional_apply f fVec, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          change fVec u * P0 u = _
          have hP : P0 u = -Q0 u := by dsimp [Q0]; ring
          rw [hP]; dsimp [μ]; field [hS_pos.ne']
        have hf_l : f l = -(∑ u', Q0 u') * ∑ u, μ u * l u := by
          rw [linear_functional_apply f l, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          change l u * P0 u = _
          have hP : P0 u = -Q0 u := by dsimp [Q0]; ring
          rw [hP]; dsimp [μ]; field [hS_pos.ne']
        have hsum_fVec : ∑ u, μ u * fVec u ≤ ∑ u, μ u * l u := by
          calc ∑ u, μ u * fVec u = ∑ r : Fin b.1, ∑ u, μ u * (T.c (u r) qStar (aVec r) : ℝ) := by
                dsimp [fVec]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            _ ≤ ∑ r : Fin b.1, g T (fun x => ∑ u, if u r = x then μ u else 0) :=
                Finset.sum_le_sum (fun r _ => haVec r)
            _ ≤ ∑ u, μ u * l u := hg_le_l
        have hmul_f : f l ≤ f fVec := by
          rw [hf_fVec, hf_l]
          exact mul_le_mul_of_nonpos_left hsum_fVec (neg_nonpos.mpr hS_pos.le)
        linarith [hfC fVec hfVec_C, hfl]
      rcases hl_mem with ⟨f, ⟨μ, hμ, hf⟩, z, hz, hsum_lz⟩
      have hl_ge : ∀ u, ∑ a : Word T.A b.1, μ a * ∑ r : Fin b.1, (T.c (u r) qStar (a r) : ℝ) ≤
          l u := fun u => by
        have h1 : l u = f u + z u := by rw [← hsum_lz]; rfl
        linarith [hf u, hz u]
      have hconv : ConvexOn ℝ (Set.univ : Set ℝ) (fun t : ℝ => (2 : ℝ) ^ (-s * t)) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
        simp only [smul_eq_mul]
        have heq : ∀ z : ℝ, (2 : ℝ) ^ (-s * z) = Real.exp ((-s * Real.log 2) * z) := fun z => by
          rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
        rw [heq, heq, heq]
        have hlin : (-s * Real.log 2) * (a * x + b * y) =
            a * ((-s * Real.log 2) * x) + b * ((-s * Real.log 2) * y) := by ring
        rw [hlin]
        exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      have hjensen : ∀ u : Word T.X b.1,
          (2 : ℝ) ^ (-s * l u) ≤
          ∑ a : Word T.A b.1, μ a * (2 : ℝ) ^ (-s * ∑ r : Fin b.1, (T.c (u r) qStar (a r) : ℝ)) :=
            by
        intro u
        have hmono : (2 : ℝ) ^ (-s * l u) ≤
            (2 : ℝ) ^ (-s * ∑ a, μ a * ∑ r, (T.c (u r) qStar (a r) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonpos_left (hl_ge u)
            (neg_nonpos.mpr hs))
        have hj := hconv.map_sum_le
          (p := fun a : Word T.A b.1 => ∑ r : Fin b.1, (T.c (u r) qStar (a r) : ℝ))
          (fun a _ => hμ.1 a) hμ.2 (fun a _ => Set.mem_univ _)
        simp only [smul_eq_mul] at hj
        exact le_trans hmono hj
      have h1_uv : ∀ a0 : Fin T.A, IsUpperVector T 1
          (fun u : Word T.X 1 => (T.c (u 0) qStar a0 : ℝ)) := fun a0 => by
        change IsUpperVector T 1 (fun u : Word T.X 1 => (fun x => (T.c x qStar a0 : ℝ)) (u 0))
        rw [isUpperVector_one_iff T (fun x => (T.c x qStar a0 : ℝ))]
        refine ⟨fun x => ⟨Rat.cast_nonneg.mpr (T.h_bounds x qStar a0).1,
          by exact_mod_cast (T.h_bounds x qStar a0).2⟩, fun p hp => ?_⟩
        refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
        by_cases hq : q = qStar
        · rw [hq]; exact Finset.inf'_le (fun a => ∑ x, p x * (T.c x qStar a : ℝ))
            (Finset.mem_univ a0)
        · obtain ⟨aq, haq⟩ := hfree q hq
          have h0 : h_q T p q = 0 := by
            apply le_antisymm _ (h_q_nonneg T hp.1 q)
            calc h_q T p q ≤ ∑ x, p x * (T.c x q aq : ℝ) :=
                  Finset.inf'_le _ (Finset.mem_univ aq)
              _ = 0 := Finset.sum_eq_zero (fun x _ => by simp [haq x])
          rw [h0]
          exact Finset.sum_nonneg (fun x _ =>
            mul_nonneg (hp.1 x) (Rat.cast_nonneg.mpr (T.h_bounds x qStar a0).1))
      have hM1_bdd : BddAbove { w : ℝ | ∃ l1 : Fin T.X → ℝ,
          IsUpperVector T 1 (fun u : Word T.X 1 => l1 (u 0)) ∧
          w = ∑ x : Fin T.X, P1 x * (2 : ℝ) ^ (-s * l1 x) } := by
        refine ⟨1, ?_⟩
        rintro w ⟨l1, hl1, rfl⟩
        have hl1_nn : ∀ x, 0 ≤ l1 x := fun x =>
          ((isUpperVector_one_iff T l1).mp hl1).1 x |>.1
        calc ∑ x, P1 x * (2 : ℝ) ^ (-s * l1 x) ≤ ∑ x, P1 x * 1 :=
              Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl1_nn x))) (hP1.1 x))
          _ = 1 := by simpa using hP1.2
      have h1_term : ∀ a0 : Fin T.A, ∑ x : Fin T.X, P1 x * (2 : ℝ) ^ (-s * (T.c x qStar a0 : ℝ)) ≤
          M1 := fun a0 => le_csSup hM1_bdd ⟨fun x => (T.c x qStar a0 : ℝ), h1_uv a0, rfl⟩
      calc ∑ u : Word T.X b.1, Pb u * (2 : ℝ) ^ (-s * l u)
          ≤ ∑ u : Word T.X b.1, Pb u *
              ∑ a : Word T.A b.1, μ a * (2 : ℝ) ^ (-s * ∑ r, (T.c (u r) qStar (a r) : ℝ)) :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hjensen u) (hPb.1 u))
        _ = ∑ a : Word T.A b.1, μ a * ∏ r : Fin b.1,
              ∑ x : Fin T.X, P1 x * (2 : ℝ) ^ (-s * (T.c x qStar (a r) : ℝ)) := by
            calc ∑ u : Word T.X b.1, Pb u *
                  ∑ a : Word T.A b.1, μ a * (2 : ℝ) ^ (-s * ∑ r, (T.c (u r) qStar (a r) : ℝ))
                = ∑ u : Word T.X b.1, ∑ a : Word T.A b.1, μ a * ∏ r : Fin b.1,
                    P1 (u r) * (2 : ℝ) ^ (-s * (T.c (u r) qStar (a r) : ℝ)) := by
                  refine Finset.sum_congr rfl (fun u _ => ?_)
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  dsimp [Pb]
                  have hpr : (2 : ℝ) ^ (-s * ∑ r, (T.c (u r) qStar (a r) : ℝ)) =
                      ∏ r, (2 : ℝ) ^ (-s * (T.c (u r) qStar (a r) : ℝ)) := by
                    rw [Finset.mul_sum]; exact Real.rpow_sum_of_pos (by norm_num) _ _
                  rw [hpr, ← mul_assoc, mul_comm (∏ r : Fin b.1, P1 (u r)) (μ a), mul_assoc,
                    ← Finset.prod_mul_distrib]
              _ = ∑ a : Word T.A b.1, μ a * ∑ u : Word T.X b.1, ∏ r : Fin b.1,
                    P1 (u r) * (2 : ℝ) ^ (-s * (T.c (u r) qStar (a r) : ℝ)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
              _ = ∑ a : Word T.A b.1, μ a * ∏ r : Fin b.1,
                    ∑ x : Fin T.X, P1 x * (2 : ℝ) ^ (-s * (T.c x qStar (a r) : ℝ)) := by
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [Fintype.prod_sum]
        _ ≤ ∑ a : Word T.A b.1, μ a * M1 ^ b.1 := by
            refine Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left ?_ (hμ.1 a))
            calc ∏ r : Fin b.1, ∑ x : Fin T.X, P1 x * (2 : ℝ) ^ (-s * (T.c x qStar (a r) : ℝ))
                ≤ ∏ _r : Fin b.1, M1 := Finset.prod_le_prod₀ (fun r _ =>
                    Finset.sum_nonneg (fun x _ =>
                      mul_nonneg (hP1.1 x) (Real.rpow_nonneg (by norm_num) _)))
                    (fun r _ => h1_term (a r))
              _ = M1 ^ b.1 := by simp
        _ = M1 ^ b.1 := by rw [← Finset.sum_mul, hμ.2, one_mul]
    have hVb_le_M1 : V_b T b s ≤ M1 ^ b.1 := by
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨Pb, hPb, rfl⟩) ?_
      · rintro v ⟨P', hP', rfl⟩
        exact le_trans (Finset.sum_nonneg (fun u _ =>
          mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))
          (le_csSup ⟨1, by
            rintro w ⟨l, hl, rfl⟩
            calc ∑ u, P' u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P' u * 1 :=
                  Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP'.1 u))
              _ = 1 := by simpa using hP'.2⟩
            ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩)
      · exact csSup_le (ch03_inner_Vb_nonempty T b s Pb) (by
          rintro _ ⟨l, hl, rfl⟩; exact hPb_bound l hl)
    linarith
  have hRb_ge : ∀ b : ℕ+, R_b T 1 D ≤ R_b T b D / (b.1 : ℝ) := by
    intro b
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    refine csSup_le (R_b_set_nonempty T 1 D) ?_
    rintro v ⟨s, hs, rfl⟩
    rw [le_div_iff₀ hb_pos]
    have hlog := log2_le_log2 (V_b_pos T b hs) (hVb_le b hs)
    rw [log2_pow_eq (V_b_pos T 1 hs)] at hlog
    have hCb : (b.1 : ℝ) * C_b T 1 s ≤ C_b T b s := by unfold C_b; linarith
    have hRb_le : C_b T b s - s * (b.1 : ℝ) * (D : ℝ) ≤ R_b T b D :=
      le_csSup (R_b_set_bddAbove T b hD0.le) ⟨s, hs, rfl⟩
    simp only [pnat_one_val, Nat.cast_one, mul_one]
    nlinarith
  have hR1_le_RJ : R_b T 1 D ≤ R_J T D hD0.le := by
    refine le_ciInf (fun b => ?_)
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    exact le_trans (hRb_ge b)
      (div_le_div_of_nonneg_right (data_processing_R_b_le_log_K_J T b hD0.le) hb_pos.le)
  have hRJ_le_RC : R_J T D hD0.le ≤ R_C T D hD0.le := by
    refine ciInf_mono ⟨0, by
      rintro _ ⟨b, rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T b D hD0.le))
        (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
      (log2_le_log2 (by exact_mod_cast K_J_ge_one T b D hD0.le)
        (by exact_mod_cast K_J_le_K_C T b D hD0.le)) (Nat.cast_nonneg _))
  have hRC_le_RL : R_C T D hD0.le ≤ R_L T D hD0.le := by
    refine ciInf_mono ⟨0, by
      rintro _ ⟨b, rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_C_ge_one T b D hD0.le))
        (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
      (log2_le_log2 (by exact_mod_cast K_C_ge_one T b D hD0.le)
        (by exact_mod_cast K_C_le_K_L T b D hD0.le)) (Nat.cast_nonneg _))
  have hRL_le_R1 : R_L T D hD0.le ≤ R_b T 1 D := R_L_le_R_1 T hD0
  have hRJ_eq : R_J T D hD0.le = R_b T 1 D :=
    le_antisymm (le_trans hRJ_le_RC (le_trans hRC_le_RL hRL_le_R1)) hR1_le_RJ
  have hRC_eq : R_C T D hD0.le = R_b T 1 D :=
    le_antisymm (le_trans hRC_le_RL hRL_le_R1) (le_trans hR1_le_RJ hRJ_le_RC)
  have hRL_eq : R_L T D hD0.le = R_b T 1 D :=
    le_antisymm hRL_le_R1 (le_trans hR1_le_RJ (le_trans hRJ_le_RC hRC_le_RL))
  exact ⟨hRJ_eq.trans hRC_eq.symm, hRC_eq.trans hRL_eq.symm⟩

/-- Any single-question table (`T.Q = 1`) is additive for all budgets `D ≥ 0` (§11.1). -/
theorem single_question_additive (T : LossTable) (hQ1 : T.Q = 1) (D : ℚ) (hD0 : 0 ≤ D) :
    R_J T D hD0 = R_C T D hD0 ∧ R_C T D hD0 = R_L T D hD0 := by
  classical
  have hKL_eq : ∀ b : ℕ+, K_L T b D hD0 ≤ K_J T b D hD0 := by
    intro b
    obtain ⟨hK_ge1, cover, hcov, hfeas⟩ := (K_J_spec T b D hD0).2
    have hL : HasLCoverSize T b D (K_J T b D hD0) := by
      refine ⟨hK_ge1, cover, hcov, fun k => ?_⟩
      obtain ⟨dec, hdec⟩ := hfeas k
      let q0 : Fin T.Q := ⟨0, T.hQ⟩
      let decL : LDecoder T b.1 := fun i _ => dec (fun _ => q0) i
      refine ⟨decL, fun x hx q => ?_⟩
      have hq_eq : q = (fun _ => q0) := funext (fun i => Fin.ext (by omega))
      have h := hdec x hx (fun _ => q0)
      rw [hq_eq]
      exact h
    by_cases hle : K_J T b D hD0 ≤ T.X ^ b.1
    · exact Nat.find_min' (exists_exact_L_cover T b D hD0) ⟨hle, hL⟩
    · exact le_trans (K_L_spec T b D hD0).1 (le_of_not_ge hle)
  have hK_all : ∀ b : ℕ+, K_J T b D hD0 = K_C T b D hD0 ∧ K_C T b D hD0 = K_L T b D hD0 := by
    intro b
    have h1 := K_J_le_K_C T b D hD0
    have h2 := K_C_le_K_L T b D hD0
    have h3 := hKL_eq b
    exact ⟨by omega, by omega⟩
  have hRJ_RC : R_J T D hD0 = R_C T D hD0 := by
    unfold R_J R_C
    congr 1; funext b; rw [(hK_all b).1]
  have hRC_RL : R_C T D hD0 = R_L T D hD0 := by
    unfold R_C R_L
    congr 1; funext b; rw [(hK_all b).2]
  exact ⟨hRJ_RC, hRC_RL⟩

/-- Explicit `2 × 1 × 2` binary Hamming table `[x ≠ a]` (§11.1). -/
def hamming212Table : LossTable where
  X := 2
  Q := 1
  A := 2
  hX := by decide
  hQ := by decide
  hA := by decide
  c x _ a := if x.1 = a.1 then 0 else 1
  h_bounds x _ a := by
    by_cases h : x.1 = a.1 <;> simp [h]
  h_row_min x _ := ⟨⟨x.1, x.2⟩, by simp⟩

/-- Explicit `2 × 1 × 2` Hamming witness at `D = 1/4`: strict finite-label saving `K_2 < K_1^2`
despite additive asymptotic rate `R_J = R_C = 1 - binEntropy (1/4)` (§11.1). -/
theorem hamming_2x1x2_witness :
    let D : ℚ := 1 / 4
    let hD0 : 0 ≤ D := by norm_num
    K_L hamming212Table 1 D hD0 = 2 ∧
    K_J hamming212Table 2 D hD0 = 2 ∧
    K_J hamming212Table 2 D hD0 < K_L hamming212Table 1 D hD0 ^ 2 ∧
    R_J hamming212Table D hD0 = 1 - binEntropy (1 / 4 : ℝ) ∧
    R_C hamming212Table D hD0 = 1 - binEntropy (1 / 4 : ℝ) := by
  intro D hD0
  classical
  have hKL1 : K_L hamming212Table 1 D hD0 = 2 := by
    apply le_antisymm
    · have hfeas : HasLCoverSize hamming212Table 1 D 2 := by
        refine ⟨by decide, fun k => {fun _ => k}, fun u => ⟨u 0,
          Finset.mem_singleton.mpr (funext fun i => congrArg u
            (Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 pnat_one_val))))⟩,
          fun k => ?_⟩
        let dec : LDecoder hamming212Table 1 := fun _ _ => diracSimplex hamming212Table.hA k
        refine ⟨dec, fun u hu q => ?_⟩
        rw [Finset.mem_singleton.mp hu]
        rw [ch03_sum_fin1 pnat_one_val]
        dsimp [dec, diracSimplex, hamming212Table]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, Rat.cast_zero, mul_zero]
          positivity
        · intro a _ ha; simp [ha]
        · intro h; exact False.elim (h (Finset.mem_univ k))
      exact Nat.find_min' (exists_exact_L_cover hamming212Table 1 D hD0)
        ⟨by simp [hamming212Table, pnat_one_val], hfeas⟩
    · by_contra hlt
      push Not at hlt
      have hK_ge1 := K_L_ge_one hamming212Table 1 D hD0
      have hK_eq1 : K_L hamming212Table 1 D hD0 = 1 := by omega
      obtain ⟨_, cover, hcov, hfeas⟩ := (K_L_spec hamming212Table 1 D hD0).2
      have hk0 : ∀ u : Word 2 1, u ∈ cover ⟨0, by omega⟩ := fun u => by
        obtain ⟨k, hk⟩ := hcov u
        have hk_eq : k = ⟨0, by omega⟩ := Fin.ext (by omega)
        rwa [← hk_eq]
      obtain ⟨dec, hdec⟩ := hfeas ⟨0, by omega⟩
      let q0 : Fin hamming212Table.Q := ⟨0, hamming212Table.hQ⟩
      have h0 := hdec (fun _ => ⟨0, by decide⟩) (hk0 _) (fun _ => q0)
      have h1 := hdec (fun _ => ⟨1, by decide⟩) (hk0 _) (fun _ => q0)
      have hsum := (dec 0 q0).sum_one
      simp only [ch03_sum_fin1 pnat_one_val, ch03_sum_fin2 (rfl : hamming212Table.A = 2)]
        at h0 h1 hsum
      simp [hamming212Table, pnat_one_val, D] at h0 h1 hsum
      linarith
  have hKJ2 : K_J hamming212Table 2 D hD0 = 2 := by
    apply le_antisymm
    · have hfeas : HasJCoverSize hamming212Table 2 D 2 := by
        let unif2 : Simplex hamming212Table.A hamming212Table.hA :=
          ⟨fun _ => (1 / 2 : ℝ), fun _ => by norm_num, by
            rw [ch03_sum_fin2 (rfl : hamming212Table.A = 2)]; norm_num⟩
        refine ⟨by decide, fun k => Finset.univ.filter (fun u : Word 2 2 => u 0 = k),
          fun u => ⟨u 0, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩, fun k => ?_⟩
        let dec : JDecoder hamming212Table 2 := fun _ i =>
          if i.1 = 0 then diracSimplex hamming212Table.hA k else unif2
        refine ⟨dec, fun u hu q => ?_⟩
        have hu0 : u 0 = k := (Finset.mem_filter.mp hu).2
        rw [ch03_sum_fin2 pnat_two_val]
        have h0eq : (⟨0, by rw [pnat_two_val]; decide⟩ : Fin (2 : ℕ+).1) = 0 :=
          Fin.ext (by simp [pnat_two_val])
        have h1eq : (⟨1, by rw [pnat_two_val]; decide⟩ : Fin (2 : ℕ+).1) = 1 :=
          Fin.ext (by simp [pnat_two_val])
        rw [h0eq, h1eq]
        have hterm0 : (∑ a : Fin hamming212Table.A, (dec q 0).probs a *
            (hamming212Table.c (u 0) (q 0) a : ℝ)) = 0 := by
          rw [ch03_sum_fin2 (rfl : hamming212Table.A = 2)]
          rw [hu0]
          fin_cases k <;> simp [dec, diracSimplex, hamming212Table]
        have hterm1 : (∑ a : Fin hamming212Table.A, (dec q 1).probs a *
            (hamming212Table.c (u 1) (q 1) a : ℝ)) = 1 / 2 := by
          have hu1_cases : (u 1).1 = 0 ∨ (u 1).1 = 1 := by
            have hlt : (u 1).1 < 2 := by simpa [hamming212Table] using (u 1).2
            omega
          rcases hu1_cases with h | h <;>
            (rw [ch03_sum_fin2 (rfl : hamming212Table.A = 2)]
             simp [dec, unif2, h, hamming212Table])
        rw [hterm0, hterm1, zero_add]
        simp only [pnat_two_val, Nat.cast_ofNat, D]
        norm_num
      exact Nat.find_min' (exists_exact_J_cover hamming212Table 2 D hD0)
        ⟨by simp [hamming212Table, pnat_two_val], hfeas⟩
    · by_contra hlt
      push Not at hlt
      have hK_ge1 := K_J_ge_one hamming212Table 2 D hD0
      have hK_eq1 : K_J hamming212Table 2 D hD0 = 1 := by omega
      obtain ⟨_, cover, hcov, hfeas⟩ := (K_J_spec hamming212Table 2 D hD0).2
      have hk0 : ∀ u : Word 2 2, u ∈ cover ⟨0, by omega⟩ := fun u => by
        obtain ⟨k, hk⟩ := hcov u
        have hk_eq : k = ⟨0, by omega⟩ := Fin.ext (by omega)
        rwa [← hk_eq]
      obtain ⟨dec, hdec⟩ := hfeas ⟨0, by omega⟩
      let q : Fin 2 → Fin hamming212Table.Q := fun _ => ⟨0, hamming212Table.hQ⟩
      have hall : ∀ u : Word 2 2,
          ∑ i : Fin 2, ∑ a : Fin 2, (dec q i).probs a * (hamming212Table.c (u i) (q i) a : ℝ) ≤
            1 / 2 := fun u => by
        have h := hdec u (hk0 u) q
        simp only [pnat_two_val, Nat.cast_ofNat, D] at h
        norm_num at h
        rw [Fin.sum_univ_two]
        exact h
      have hsum_le : ∑ u : Word 2 2,
          ∑ i : Fin 2, ∑ a : Fin 2, (dec q i).probs a * (hamming212Table.c (u i) (q i) a : ℝ) ≤
          2 := by
        calc _ ≤ ∑ _u : Word 2 2, (1 / 2 : ℝ) := Finset.sum_le_sum (fun u _ => hall u)
          _ = 2 := by simp [Fintype.card_fin]; norm_num
      have hsum_eq : ∑ u : Word 2 2,
          ∑ i : Fin 2, ∑ a : Fin 2, (dec q i).probs a * (hamming212Table.c (u i) (q i) a : ℝ) =
          4 := by
        rw [Finset.sum_comm]
        have hcoord : ∀ i : Fin 2, ∑ u : Word 2 2,
            ∑ a : Fin 2, (dec q i).probs a * (hamming212Table.c (u i) (q i) a : ℝ) = 2 := by
          intro i
          rw [Finset.sum_comm]
          have ha_sum : ∀ a : Fin hamming212Table.A,
              ∑ u : Word 2 2, (hamming212Table.c (u i) (q i) a : ℝ) = 2 := by
            intro a
            let e : Fin 2 × Fin 2 ≃ Word 2 2 :=
              { toFun := fun p j => if j.1 = 0 then p.1 else p.2
                invFun := fun u => (u 0, u 1)
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun u => funext fun j => by fin_cases j <;> rfl }
            (fin_cases i <;> fin_cases a <;>
              (rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
               simp [e, hamming212Table]))
            all_goals norm_num
          calc ∑ a : Fin hamming212Table.A, ∑ u : Word 2 2,
            (dec q i).probs a * (hamming212Table.c (u i) (q i) a : ℝ)
              = ∑ a : Fin hamming212Table.A, (dec q i).probs a * ∑ u : Word 2 2,
                  (hamming212Table.c (u i) (q i) a : ℝ) :=
                Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
            _ = ∑ a : Fin hamming212Table.A, (dec q i).probs a * 2 :=
                Finset.sum_congr rfl (fun a _ => by rw [ha_sum a])
            _ = 2 := by rw [← Finset.sum_mul, (dec q i).sum_one, one_mul]
        calc ∑ i : Fin 2, ∑ u : Word 2 2,
                ∑ a : Fin 2, (dec q i).probs a * (hamming212Table.c (u i) (q i) a : ℝ)
            = ∑ _i : Fin 2, (2 : ℝ) := Finset.sum_congr rfl (fun i _ => hcoord i)
          _ = 4 := by norm_num
      linarith
  have hedge_irrefl : ∀ i : Fin 2, decide (i ≠ i) = false := fun i => by simp
  let H := indepHypergraph (fun i j : Fin 2 => decide (i ≠ j)) hedge_irrefl
  have hfrac2 : fracCover H = 2 := by
    apply le_antisymm
    · let z : Finset (Fin 2) → ℝ := fun S => if S = {0} ∨ S = {1} then 1 else 0
      have hz : IsFracCover H z := by
        refine ⟨fun S => by dsimp [z]; split_ifs <;> norm_num, fun S hS => ?_, fun x => ?_⟩
        · dsimp [z]; split_ifs with hor
          · exfalso; apply hS
            rcases hor with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun a ha b hb => by simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
          · rfl
        · have h0_mem : ({0} : Finset (Fin 2)) ∈ H.edges :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => by
              simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
          have h1_mem : ({1} : Finset (Fin 2)) ∈ H.edges :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => by
              simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
          fin_cases x
          · exact le_trans (by norm_num [z])
              (Finset.single_le_sum (f := fun S => if (0 : Fin 2) ∈ S then z S else 0)
                (fun S _ => by dsimp [z]; split_ifs <;> norm_num) h0_mem)
          · exact le_trans (by norm_num [z])
              (Finset.single_le_sum (f := fun S => if (1 : Fin 2) ∈ S then z S else 0)
                (fun S _ => by dsimp [z]; split_ifs <;> norm_num) h1_mem)
      have hz_sum : ∑ S ∈ H.edges, z S = 2 := by
        have h0_mem : ({0} : Finset (Fin 2)) ∈ H.edges :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => by
            simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
        have h1_mem : ({1} : Finset (Fin 2)) ∈ H.edges :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => by
            simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
        have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
        have hsub : ({{0}, {1}} : Finset (Finset (Fin 2))) ⊆ H.edges := by
          intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
          rcases hS with rfl | rfl <;> assumption
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair h01]; dsimp [z]; norm_num
        · intro S _ hSnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hSnot
          simp [z, hSnot.1, hSnot.2]
      rw [← hz_sum]
      exact csInf_le ⟨0, fun v ⟨z', hz', hv⟩ => hv ▸ Finset.sum_nonneg (fun S _ => hz'.1 S)⟩
        ⟨z, hz, rfl⟩
    · let w : Fin 2 → ℝ := fun _ => 1 / 2
      have hw : IsProbDist w := ⟨fun _ => by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
      have hmaxW : ∀ S ∈ H.edges, ∑ x ∈ S, w x ≤ 1 / 2 := by
        intro S hS
        have hS_ind := (Finset.mem_filter.mp hS).2
        have hcard : S.card ≤ 1 := by
          by_contra hgt; push Not at hgt
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
          have he := hS_ind a ha b hb
          simp [hab] at he
        calc ∑ x ∈ S, w x = (S.card : ℝ) * (1 / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (1 / 2) := by gcongr; exact_mod_cast hcard
          _ = 1 / 2 := one_mul _
      have hne : H.edges.Nonempty := by
        obtain ⟨F0, hF0, _⟩ := H.covers_all ⟨0, by decide⟩
        exact ⟨F0, hF0⟩
      obtain ⟨_, hweak⟩ := fracCover_weak_duality (by decide : 0 < 2) H w hw
      have hmax_le : H.edges.sup' hne (fun F => ∑ x ∈ F, w x) ≤ 1 / 2 :=
        Finset.sup'_le _ _ (fun F hF => hmaxW F hF)
      have hdiv_le : 1 / (1 / 2 : ℝ) ≤ fracCover H := by
        have hfc_nn : 0 ≤ fracCover H := by linarith [fracCover_ge_one (by decide : 0 < 2) H]
        have hmul_le : fracCover H * H.edges.sup' hne (fun F => ∑ x ∈ F, w x) ≤
            fracCover H * (1 / 2) :=
          mul_le_mul_of_nonneg_left hmax_le hfc_nn
        have hdiv : 1 ≤ fracCover H * (1 / 2) := le_trans hweak hmul_le
        linarith
      linarith
  have hspec : SinglePriceConflictSpec hamming212Table 1 2 :=
    { edge := fun i j => decide (i ≠ j)
      hsymm := fun i j => by simp [ne_comm]
      hirrefl := hedge_irrefl
      ht_eq := hfrac2.symm
      ht_ge2 := le_rfl
      hpair := fun x₁ x₂ hx => ⟨⟨0, hamming212Table.hQ⟩, fun a => by
        have hne : x₁ ≠ x₂ := of_decide_eq_true hx
        fin_cases x₁ <;> fin_cases x₂ <;> fin_cases a <;>
          simp_all [hamming212Table]⟩
      his_zero := fun S hS q => by
        by_cases h0 : (⟨0, by decide⟩ : Fin hamming212Table.X) ∈ S
        · refine ⟨⟨0, hamming212Table.hA⟩, fun x hx => ?_, fun x => ?_⟩
          · have hx0 : x = ⟨0, by decide⟩ := by
              by_contra hne
              have := hS ⟨0, by decide⟩ h0 x hx
              simp [Ne.symm hne] at this
            simp [hx0, hamming212Table]
          · dsimp [hamming212Table]; split_ifs <;> norm_num
        · refine ⟨⟨1, by decide⟩, fun x hx => ?_, fun x => ?_⟩
          · have hx1 : x = ⟨1, by decide⟩ := by
              have hlt : x.1 < 2 := by simpa [hamming212Table] using x.2
              by_cases h0x : x.1 = 0
              · have hx0 : x = ⟨0, by decide⟩ := Fin.ext h0x
                rw [← hx0] at h0
                exact False.elim (h0 hx)
              · have hx1v : x.1 = 1 := by omega
                exact Fin.ext hx1v
            simp [hx1, hamming212Table]
          · dsimp [hamming212Table]; split_ifs <;> norm_num
      hunif_half := fun _ => ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by
        rw [ch03_sum_fin2 (rfl : hamming212Table.A = 2)]; norm_num⟩, fun x => by
        rcases x with ⟨x, hx⟩
        have hx2 : x < 2 := by simpa [hamming212Table] using hx
        interval_cases x <;>
          (rw [ch03_sum_fin2 (rfl : hamming212Table.A = 2)]
           simp [hamming212Table])⟩ }
  obtain ⟨hRJ_RC, hRC_Ft⟩ := theorem_G_exact_formula hamming212Table 1 zero_lt_one 2 hspec D hD0
    (by norm_num [D])
  have hFt_eq : F_t 2 ((D : ℝ) / 1) = 1 - binEntropy (1 / 4 : ℝ) := by
    have hD_val : (D : ℝ) / 1 = (1 / 4 : ℝ) := by norm_num [D]
    rw [hD_val]
    dsimp [F_t]
    simp only [show ¬ ((1 / 4 : ℝ) ≤ 0) by norm_num,
      show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
    simp [show (2 - 1 : ℝ) = 1 by norm_num, log2_one, log2_two]
  refine ⟨hKL1, hKJ2, ?_, ?_, ?_⟩
  · rw [hKJ2, hKL1]; decide
  · rw [hRJ_RC, hRC_Ft, hFt_eq]
  · rw [hRC_Ft, hFt_eq]

end MinimalityAndHamming


/-! ## Section 6: Six-Observation `L_2` Witness `A` at `D = 7/24` (§11.2) -/

section WitnessA

/-- Raw loss in twelfths for the `6 × 6 × 3` witness table `A` (§11.2). -/
def rawLossA (x q a : ℕ) : ℕ :=
  let i := x / 2
  let u := x % 2
  if q < 3 then
    if i = q then (if a = 0 then 0 else if a = 1 then 6 else 4)
    else if i = (q + 1) % 3 then (if a = 0 then 12 else if a = 1 then 0 else 4)
    else 0
  else
    let j := q - 3
    if i = j then (if a = 2 then 3 else if a = u then 0 else 12)
    else 0

def checkRawLossABounds : Bool :=
  (List.range 6).all fun x =>
    (List.range 6).all fun q =>
      ((List.range 3).all fun a => decide (rawLossA x q a ≤ 12)) &&
      ((List.range 3).any fun a => rawLossA x q a == 0)

lemma rawLossA_bounds_ok : checkRawLossABounds = true := by decide

/-- The `6 × 6 × 3` witness table `A` normalized by `12` (§11.2). -/
def tableA : LossTable where
  X := 6
  Q := 6
  A := 3
  hX := by decide
  hQ := by decide
  hA := by decide
  c x q a := (rawLossA x.1 q.1 a.1 : ℚ) / 12
  h_bounds x q a := by
    have hok := rawLossA_bounds_ok
    simp only [checkRawLossABounds, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hok
    have hle : rawLossA x.1 q.1 a.1 ≤ 12 :=
      of_decide_eq_true (((hok x.1 x.2 q.1 q.2).1) a.1 a.2)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by norm_num)]
    exact_mod_cast hle
  h_row_min x q := by
    have hok := rawLossA_bounds_ok
    simp only [checkRawLossABounds, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      List.any_eq_true, beq_iff_eq] at hok
    obtain ⟨a, ha_lt, ha0⟩ := (hok x.1 x.2 q.1 q.2).2
    refine ⟨⟨a, ha_lt⟩, ?_⟩
    simp [ha0]

private def pEE24 (s : ℕ) : ℕ :=
  if s = 0 then 12 else if s = 1 then 6 else 0

private def pEU24 (s : ℕ) : ℕ :=
  if s = 0 then 12 else if s = 1 then 8 else 6

private def vecE24 (p24 k : ℕ) : ℕ :=
  if k = 0 then 12 - p24 / 2 else if k = 1 then p24 else 0

private def vecU24 (k : ℕ) : ℕ :=
  if k = 0 then 6 else 0

private def checkZ3PatternCases : Bool :=
  (List.range 4).all fun pat =>
    (List.range 3).all fun s =>
      (List.range 3).all fun t =>
        (List.range 3).all fun a =>
          let b := (t + 6 - s - a) % 3
          let v1 := if pat = 0 then vecE24 (pEE24 s) a
            else if pat = 1 then vecE24 (pEU24 s) a else vecU24 a
          let v2 := if pat = 0 then vecE24 (pEE24 s) b
            else if pat = 2 then vecE24 (pEU24 s) b else vecU24 b
          decide (v1 + v2 ≤ 12 + 6 * t)

private lemma z3_pattern_cases_ok : checkZ3PatternCases = true := by decide

private def checkRawAVecId : Bool :=
  (List.range 6).all fun x =>
    (List.range 6).all fun q =>
      let k := (x / 2 + 3 - q % 3) % 3
      if q < 3 then
        [0, 6, 8, 12].all fun p24 =>
          p24 * rawLossA x q 0 + (24 - p24) * rawLossA x q 1 == 12 * vecE24 p24 k
      else
        2 * rawLossA x q 2 == vecU24 k

private lemma rawA_vec_id_ok : checkRawAVecId = true := by decide

private noncomputable def stratA_probs (h : Fin 3) (q1 q2 : Fin tableA.Q) (pos : Fin 2) :
    Simplex 3 (by decide) :=
  let s : ℕ := (q1.1 % 3 + q2.1 % 3 + 3 - h.1) % 3
  let qme := if pos.1 = 0 then q1.1 else q2.1
  let qoth := if pos.1 = 0 then q2.1 else q1.1
  if qme ≥ 3 then diracSimplex (by decide : 0 < 3) (2 : Fin 3)
  else
    let p : ℝ := if qoth < 3 then (pEE24 s : ℝ) / 24 else (pEU24 s : ℝ) / 24
    ⟨fun a => if a.1 = 0 then p else if a.1 = 1 then 1 - p else 0,
      fun a => by
        dsimp [p]
        fin_cases a
        · change 0 ≤ (if qoth < 3 then (pEE24 s : ℝ) / 24 else (pEU24 s : ℝ) / 24)
          split_ifs <;> positivity
        · change 0 ≤ 1 - (if qoth < 3 then (pEE24 s : ℝ) / 24 else (pEU24 s : ℝ) / 24)
          split_ifs
          · by_cases hs0 : s = 0
            · norm_num [hs0, pEE24]
            · by_cases hs1 : s = 1 <;> norm_num [hs0, hs1, pEE24]
          · by_cases hs0 : s = 0
            · norm_num [hs0, pEU24]
            · by_cases hs1 : s = 1 <;> norm_num [hs0, hs1, pEU24]
        · exact le_rfl,
      by rw [Fin.sum_univ_three]; simp⟩

private lemma z3_offset_mod (i i' j k h : ℕ) (hi : i < 3) (hi' : i' < 3) (hj : j < 3)
    (hk : k < 3) (hh : h < 3) :
    let a := (i + 3 - j) % 3
    let b := (i' + 3 - k) % 3
    let t := (i + i' + 3 - h) % 3
    let s := (j + k + 3 - h) % 3
    b = (t + 6 - s - a) % 3 := by
  omega

/-- Per-pair loss bound for center `h : Fin 3`, proved via `ℤ/3` shift symmetry (§11.2). -/
private lemma stratA_two_pos_loss_le (h : Fin 3) (u : Word tableA.X 2)
    (q : Fin 2 → Fin tableA.Q) :
    (∑ pos : Fin 2, ∑ act : Fin 3,
      (stratA_probs h (q 0) (q 1) pos).probs act * (tableA.c (u pos) (q pos) act : ℝ)) ≤
    ((6 + 3 * (((u 0).1 / 2 + (u 1).1 / 2 + 3 - h.1) % 3 : ℕ) : ℚ) : ℝ) / 12 := by
  let i := (u 0).1 / 2
  let i' := (u 1).1 / 2
  let j := (q 0).1 % 3
  let k := (q 1).1 % 3
  have hi0 : (u 0).1 < 6 := by simpa [tableA] using (u 0).2
  have hi1 : (u 1).1 < 6 := by simpa [tableA] using (u 1).2
  have hi : i < 3 := by dsimp [i]; omega
  have hi' : i' < 3 := by dsimp [i']; omega
  have hj : j < 3 := Nat.mod_lt _ (by decide)
  have hk : k < 3 := Nat.mod_lt _ (by decide)
  let s := (j + k + 3 - h.1) % 3
  let t := (i + i' + 3 - h.1) % 3
  let a := (i + 3 - j) % 3
  let b := (i' + 3 - k) % 3
  have hb_eq : b = (t + 6 - s - a) % 3 := z3_offset_mod i i' j k h.1 hi hi' hj hk h.2
  have hvid := rawA_vec_id_ok
  simp only [checkRawAVecId, List.all_eq_true, List.mem_range] at hvid
  have hpat := z3_pattern_cases_ok
  simp only [checkZ3PatternCases, List.all_eq_true, List.mem_range] at hpat
  have hs3 : s < 3 := Nat.mod_lt _ (by decide)
  have ht3 : t < 3 := Nat.mod_lt _ (by decide)
  have ha3 : a < 3 := Nat.mod_lt _ (by decide)
  have hsum1 : ∀ pos : Fin 2,
      ∑ act : Fin 3, (stratA_probs h (q 0) (q 1) pos).probs act *
        (tableA.c (u pos) (q pos) act : ℝ) =
      if (q pos).1 ≥ 3 then (vecU24 (((u pos).1 / 2 + 3 - (q pos).1 % 3) % 3) : ℝ) / 24
      else
        let qoth := if pos.1 = 0 then (q 1).1 else (q 0).1
        let p24 := if qoth < 3 then pEE24 s else pEU24 s
        (vecE24 p24 (((u pos).1 / 2 + 3 - (q pos).1 % 3) % 3) : ℝ) / 24 := by
    intro pos
    dsimp [stratA_probs]
    have hqme : (if pos.1 = 0 then (q 0).1 else (q 1).1) = (q pos).1 := by
      fin_cases pos <;> rfl
    rw [hqme]
    have hid := hvid (u pos).1 (u pos).2 (q pos).1 (q pos).2
    dsimp at hid
    by_cases hqge : (q pos).1 ≥ 3
    · have hnotlt : ¬ ((q pos).1 < 3) := by omega
      simp only [hqge, hnotlt, ↓reduceIte] at hid ⊢
      rw [Fin.sum_univ_three]
      dsimp [diracSimplex, tableA]
      have heq_nat : 2 * rawLossA (u pos).1 (q pos).1 2 =
          vecU24 (((u pos).1 / 2 + 3 - (q pos).1 % 3) % 3) := of_decide_eq_true hid
      have heqR : (2 : ℝ) * (rawLossA (u pos).1 (q pos).1 2 : ℝ) =
          (vecU24 (((u pos).1 / 2 + 3 - (q pos).1 % 3) % 3) : ℝ) := by exact_mod_cast heq_nat
      norm_num; linarith
    · have hqlt : (q pos).1 < 3 := by omega
      simp only [hqge, hqlt, ↓reduceIte] at hid ⊢
      have hp_mem : (if (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3
          then pEE24 s else pEU24 s) ∈ [0, 6, 8, 12] := by
        split_ifs <;> interval_cases hs : s <;> decide
      have hid_p : (if (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3
            then pEE24 s else pEU24 s) * rawLossA (u pos).1 (q pos).1 0 +
          (24 - (if (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3
            then pEE24 s else pEU24 s)) * rawLossA (u pos).1 (q pos).1 1 =
          12 * vecE24 (if (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3
            then pEE24 s else pEU24 s) (((u pos).1 / 2 + 3 - (q pos).1 % 3) % 3) := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hid
        have hp_cases := hp_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_cases
        rcases hp_cases with hp | hp | hp | hp <;> rw [hp]
        · exact hid.1
        · exact hid.2.1
        · exact hid.2.2.1
        · exact hid.2.2.2.1
      have hle24 : (if (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3
          then pEE24 s else pEU24 s) ≤ 24 := by
        have hp_cases := hp_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_cases
        rcases hp_cases with h1 | h1 | h1 | h1 <;> rw [h1] <;> omega
      have hidR : ((if (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3
          then pEE24 s else pEU24 s : ℕ) : ℝ) * (rawLossA (u pos).1 (q pos).1 0 : ℝ) +
          (24 - ((if (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3
            then pEE24 s else pEU24 s : ℕ) : ℝ)) * (rawLossA (u pos).1 (q pos).1 1 : ℝ) =
          12 * (vecE24 (if (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3
            then pEE24 s else pEU24 s) (((u pos).1 / 2 + 3 - (q pos).1 % 3) % 3) : ℝ) := by
        have hsub : (24 : ℝ) - ((if (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3
            then pEE24 s else pEU24 s : ℕ) : ℝ) =
            ((24 - (if (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3
              then pEE24 s else pEU24 s) : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle24]; norm_num
        rw [hsub]
        exact_mod_cast hid_p
      have hs' : ((q 0).1 % 3 + (q 1).1 % 3 + 3 - h.1) % 3 = s := rfl
      simp only [Fin.sum_univ_three, Fin.isValue, tableA, Fin.val_zero, Fin.val_one,
        Fin.val_two, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [hs']
      by_cases hqoth : (if pos.1 = 0 then (q 1).1 else (q 0).1) < 3 <;>
        simp only [hqoth, ↓reduceIte] at hidR ⊢ <;>
        (push_cast; field_simp; linarith [hidR])
  have hsum2 : (∑ pos : Fin 2, ∑ act : Fin 3,
      (stratA_probs h (q 0) (q 1) pos).probs act * (tableA.c (u pos) (q pos) act : ℝ)) ≤
      (12 + 6 * t : ℝ) / 24 := by
    rw [Fin.sum_univ_two, hsum1 0, hsum1 1]
    dsimp [i, i', j, k, s, t, a, b] at *
    by_cases hq0 : (q 0).1 ≥ 3 <;> by_cases hq1 : (q 1).1 ≥ 3
    · have h3 := of_decide_eq_true (hpat 3 (by decide) s hs3 t ht3 a ha3)
      simp only [hq0, hq1, ↓reduceIte]
      rw [← add_div, div_le_div_iff_of_pos_right (by norm_num)]
      have h3' : vecU24 a + vecU24 b ≤ 12 + 6 * t := by dsimp [a, b, s, t]; rw [hb_eq]; exact h3
      exact_mod_cast h3'
    · have hq1_lt : (q 1).1 < 3 := by omega
      have h2 := of_decide_eq_true (hpat 2 (by decide) s hs3 t ht3 a ha3)
      have hq0_not_lt : ¬ ((q 0).1 < 3) := by omega
      simp only [hq0, hq1, hq0_not_lt, ↓reduceIte]
      rw [← add_div, div_le_div_iff_of_pos_right (by norm_num)]
      have h2' : vecU24 a + vecE24 (pEU24 s) b ≤ 12 + 6 * t := by
        dsimp [a, b, s, t]; rw [hb_eq]; exact h2
      exact_mod_cast h2'
    · have hq0_lt : (q 0).1 < 3 := by omega
      have h1 := of_decide_eq_true (hpat 1 (by decide) s hs3 t ht3 a ha3)
      have hq1_not_lt : ¬ ((q 1).1 < 3) := by omega
      simp only [hq0, hq1, hq1_not_lt, ↓reduceIte]
      rw [← add_div, div_le_div_iff_of_pos_right (by norm_num)]
      have h1' : vecE24 (pEU24 s) a + vecU24 b ≤ 12 + 6 * t := by
        dsimp [a, b, s, t]; rw [hb_eq]; exact h1
      exact_mod_cast h1'
    · have hq0_lt : (q 0).1 < 3 := by omega
      have hq1_lt : (q 1).1 < 3 := by omega
      have h0 := of_decide_eq_true (hpat 0 (by decide) s hs3 t ht3 a ha3)
      simp only [hq0, hq1, hq0_lt, hq1_lt, ↓reduceIte]
      rw [← add_div, div_le_div_iff_of_pos_right (by norm_num)]
      have h0' : vecE24 (pEE24 s) a + vecE24 (pEE24 s) b ≤ 12 + 6 * t := by
        dsimp [a, b, s, t]; rw [hb_eq]; exact h0
      exact_mod_cast h0'
  have hl_eq : ((6 + 3 * (((u 0).1 / 2 + (u 1).1 / 2 + 3 - h.1) % 3 : ℕ) : ℚ) : ℝ) / 12 =
      (12 + 6 * t : ℝ) / 24 := by
    dsimp [t, i, i']
    push_cast; ring
  linarith

/-- The 2-position `J`-strategy upper vector `(6 + 3 t)/12` (`(6, 9, 12)` in twelfths)
for center `h : Fin 3`, reduced cleanly by `ℤ/3` shift symmetry (§11.2). -/
private lemma tableA_two_pos_upperVector (h : Fin 3) :
    let l_h : Word tableA.X 2 → ℝ := fun u =>
      ((6 + 3 * (((u 0).1 / 2 + (u 1).1 / 2 + 3 - h.1) % 3 : ℕ) : ℚ) : ℝ) / 12
    IsUpperVector tableA 2 l_h := by
  intro l_h
  let dec_h : JDecoder tableA 2 := fun q pos => stratA_probs h (q 0) (q 1) pos
  have hdec_bound : ∀ (u : Word tableA.X 2) (q : Fin 2 → Fin tableA.Q),
      (∑ pos : Fin 2, ∑ a : Fin 3, (dec_h q pos).probs a * (tableA.c (u pos) (q pos) a : ℝ)) ≤
      l_h u := fun u q => stratA_two_pos_loss_le h u q
  refine ⟨fun u => by dsimp [l_h]; positivity, fun u => ?_, fun μ hμ => ?_⟩
  · dsimp [l_h]
    have ht_lt : ((u 0).1 / 2 + (u 1).1 / 2 + 3 - h.1) % 3 < 3 := Nat.mod_lt _ (by decide)
    have ht_le : ((u 0).1 / 2 + (u 1).1 / 2 + 3 - h.1) % 3 ≤ 2 := by omega
    have hr_le : ((((u 0).1 / 2 + (u 1).1 / 2 + 3 - h.1) % 3 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast ht_le
    have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by erw [pnat_two_val, Nat.cast_two]
    rw [h2_eq]
    push_cast
    linarith only [hr_le]
  · let m_pos : Fin 2 → Fin tableA.X → ℝ := fun pos x =>
      ∑ u : Word tableA.X (2 : ℕ+).1, if u pos = x then μ u else 0
    have hqBest_ex : ∀ pos : Fin 2, ∃ q0 : Fin tableA.Q,
        g tableA (m_pos pos) = h_q tableA (m_pos pos) q0 := fun pos => by
      obtain ⟨q0, _, hq0⟩ := Finset.univ.exists_mem_eq_sup' (fin_univ_nonempty tableA.hQ)
        (fun q => h_q tableA (m_pos pos) q)
      exact ⟨q0, hq0⟩
    choose qBest hqBest using hqBest_ex
    calc ∑ pos : Fin 2, g tableA (m_pos pos)
        = ∑ pos : Fin 2, h_q tableA (m_pos pos) (qBest pos) :=
          Finset.sum_congr rfl (fun pos _ => hqBest pos)
      _ ≤ ∑ pos : Fin 2, ∑ act : Fin tableA.A, (dec_h qBest pos).probs act *
            ∑ x : Fin tableA.X, m_pos pos x * (tableA.c x (qBest pos) act : ℝ) := by
          refine Finset.sum_le_sum (fun pos _ => ?_)
          calc h_q tableA (m_pos pos) (qBest pos) =
                  ∑ act : Fin tableA.A, (dec_h qBest pos).probs act *
                    h_q tableA (m_pos pos) (qBest pos) := by
                rw [← Finset.sum_mul, (dec_h qBest pos).sum_one, one_mul]
            _ ≤ _ := Finset.sum_le_sum (fun act _ => mul_le_mul_of_nonneg_left
                (Finset.inf'_le _ (Finset.mem_univ act)) ((dec_h qBest pos).nonneg act))
      _ = ∑ u : Word tableA.X 2, μ u * ∑ pos : Fin 2, ∑ act : Fin tableA.A,
            (dec_h qBest pos).probs act * (tableA.c (u pos) (qBest pos) act : ℝ) := by
          have hswap : ∀ pos : Fin 2, ∀ act : Fin tableA.A,
              ∑ x : Fin tableA.X, m_pos pos x * (tableA.c x (qBest pos) act : ℝ) =
              ∑ u : Word tableA.X 2, μ u * (tableA.c (u pos) (qBest pos) act : ℝ) :=
              fun pos act => by
            calc ∑ x : Fin tableA.X, m_pos pos x * (tableA.c x (qBest pos) act : ℝ)
                = ∑ x, ∑ u, if u pos = x then μ u * (tableA.c x (qBest pos) act : ℝ) else 0 := by
                  refine Finset.sum_congr rfl (fun x _ => ?_)
                  dsimp [m_pos]; rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl (fun u _ => by by_cases h : u pos = x <;> simp [h])
              _ = ∑ u, ∑ x, if u pos = x then μ u * (tableA.c x (qBest pos) act : ℝ) else 0 :=
                  Finset.sum_comm
              _ = ∑ u, μ u * (tableA.c (u pos) (qBest pos) act : ℝ) :=
                  Finset.sum_congr rfl (fun u _ => by simp)
          have hlhs_eq : ∑ pos : Fin 2, ∑ act : Fin tableA.A, (dec_h qBest pos).probs act *
                ∑ x : Fin tableA.X, m_pos pos x * (tableA.c x (qBest pos) act : ℝ) =
              ∑ pos : Fin 2, ∑ act : Fin tableA.A, ∑ u : Word tableA.X 2,
                (dec_h qBest pos).probs act * (μ u * (tableA.c (u pos) (qBest pos) act : ℝ)) := by
            simp_rw [hswap, Finset.mul_sum]
          rw [hlhs_eq]
          rw [Finset.sum_congr rfl (fun pos _ => Finset.sum_comm), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun pos _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun act _ => by ring)
      _ ≤ ∑ u : Word tableA.X 2, μ u * l_h u := Finset.sum_le_sum (fun u _ =>
          mul_le_mul_of_nonneg_left (hdec_bound u qBest) (hμ.1 u))

/-- Harmonic number `∑_{j=0}^{k-1} 1/(j+1)`. -/
private noncomputable def harmonicNum (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

private lemma harmonicNum_le_one_add_log (k : ℕ) :
    harmonicNum k ≤ 1 + Real.log (max k 1 : ℝ) := by
  induction k with
  | zero => simp [harmonicNum]
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp [harmonicNum]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hmax_k : (max k 1 : ℝ) = (k : ℝ) := by exact_mod_cast Nat.max_eq_left hk1
      have hmax_sk : (max ((k + 1 : ℕ) : ℝ) 1) = ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.max_eq_left (by omega)
      have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hsk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have h1 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          have := Real.one_sub_inv_le_log_of_pos (div_pos hsk_pos hk_pos)
          rwa [inv_div] at this
        rw [Real.log_div hsk_pos.ne' hk_pos.ne'] at h1
        have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field [hsk_pos.ne']
        linarith
      dsimp [harmonicNum] at ih ⊢
      rw [Finset.sum_range_succ, hmax_sk]
      rw [hmax_k] at ih
      linarith

open Classical in
/-- Lovász–Stein greedy covering lemma by harmonic charging on `R ⊆ U` (§11.2). -/
private lemma greedy_cover_harmonic_charge {α ι : Type*} [Fintype ι]
    (U : Finset α) (B : ι → Finset α) (V' m : ℕ) (hm : 0 < m)
    (hB_card : ∀ i, (B i).card ≤ V')
    (hcov : ∀ u ∈ U, m ≤ (Finset.univ.filter (fun i => u ∈ B i)).card) :
    ∃ (K : ℕ) (f : Fin K → ι),
      (∀ u ∈ U, ∃ k : Fin K, u ∈ B (f k)) ∧
      (K : ℝ) * (m : ℝ) ≤ (Fintype.card ι : ℝ) * (1 + Real.log (max V' 1 : ℝ)) := by
  classical
  have hrec : ∀ n : ℕ, ∀ R : Finset α, R ⊆ U → R.card ≤ n →
      ∃ L : List ι, (∀ u ∈ R, ∃ i ∈ L, u ∈ B i) ∧
        (L.length : ℝ) * (m : ℝ) ≤ ∑ i : ι, harmonicNum ((R ∩ B i).card) := by
    intro n
    induction n with
    | zero =>
      intro R _ hR0
      have hRe : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR0)
      subst hRe
      refine ⟨[], fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
      simp [harmonicNum]
    | succ n ih =>
      intro R hRU hRn
      by_cases hRne : R.Nonempty
      · have hι_ne : (Finset.univ : Finset ι).Nonempty := by
          obtain ⟨u0, hu0⟩ := hRne
          have hflt : 0 < (Finset.univ.filter (fun i => u0 ∈ B i)).card :=
            lt_of_lt_of_le hm (hcov u0 (hRU hu0))
          obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hflt
          exact ⟨i0, Finset.mem_univ i0⟩
        obtain ⟨i0, _, hi0_max⟩ :=
          Finset.exists_mem_eq_sup' hι_ne (fun i : ι => (R ∩ B i).card)
        let d := (R ∩ B i0).card
        have hd_max : ∀ i : ι, (R ∩ B i).card ≤ d := fun i => by
          change (R ∩ B i).card ≤ (R ∩ B i0).card
          rw [← hi0_max]; exact Finset.le_sup' (fun j : ι => (R ∩ B j).card) (Finset.mem_univ i)
        have hd_pos : 0 < d := by
          have hsum_pos : 0 < ∑ i : ι, (R ∩ B i).card := by
            have hbi : ∑ i : ι, (R ∩ B i).card =
                ∑ u ∈ R, (Finset.univ.filter (fun i => u ∈ B i)).card := by
              have h1 : ∀ i : ι, (R ∩ B i).card = ∑ u ∈ R, if u ∈ B i then 1 else 0 := fun i => by
                rw [← Finset.sum_filter]
                have hf : R.filter (fun u => u ∈ B i) = R ∩ B i := by ext u; simp
                simp [hf]
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun u _ => by
                rw [← Finset.sum_filter]; simp)
            rw [hbi]
            obtain ⟨u0, hu0⟩ := hRne
            have h0 : 0 < (Finset.univ.filter (fun i => u0 ∈ B i)).card :=
              lt_of_lt_of_le hm (hcov u0 (hRU hu0))
            exact lt_of_lt_of_le h0
              (Finset.single_le_sum (f := fun u => (Finset.univ.filter (fun i => u ∈ B i)).card)
                (fun _ _ => Nat.zero_le _) hu0)
          by_contra hd0
          have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
          have hsum0 : ∑ i : ι, (R ∩ B i).card = 0 := Finset.sum_eq_zero (fun i _ => by
            have := hd_max i; omega)
          omega
        let R' := R \ B i0
        have hR'U : R' ⊆ U := Finset.Subset.trans Finset.sdiff_subset hRU
        have hR'_card : R'.card ≤ n := by
          have hpart : R'.card + d = R.card := Finset.card_sdiff_add_card_inter R (B i0)
          omega
        obtain ⟨L', hL'_cov, hL'_pot⟩ := ih R' hR'U hR'_card
        refine ⟨i0 :: L', fun u hu => ?_, ?_⟩
        · by_cases huB : u ∈ B i0
          · exact ⟨i0, List.mem_cons_self, huB⟩
          · obtain ⟨i, hiL, hiB⟩ := hL'_cov u (Finset.mem_sdiff.mpr ⟨hu, huB⟩)
            exact ⟨i, List.mem_cons_of_mem _ hiL, hiB⟩
        · have hdiff_i : ∀ i : ι,
              (((R ∩ B i0) ∩ B i).card : ℝ) / (d : ℝ) ≤
              harmonicNum ((R ∩ B i).card) - harmonicNum ((R' ∩ B i).card) := by
            intro i
            let r := (R ∩ B i).card
            let r' := (R' ∩ B i).card
            let delta := ((R ∩ B i0) ∩ B i).card
            have hpart : r' + delta = r := by
              have hdisj : Disjoint (R' ∩ B i) ((R ∩ B i0) ∩ B i) := by
                rw [Finset.disjoint_left]; intro u hu1 hu2
                exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu1).1).2
                  (Finset.mem_inter.mp (Finset.mem_inter.mp hu2).1).2
              have hun : (R' ∩ B i) ∪ ((R ∩ B i0) ∩ B i) = R ∩ B i := by
                ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, R']
                tauto
              dsimp [r, r', delta]
              rw [← hun, Finset.card_union_of_disjoint hdisj]
            have hr_le_d : r ≤ d := hd_max i
            have hsum_eq : harmonicNum r - harmonicNum r' =
                ∑ j ∈ Finset.Ico r' r, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
              dsimp [harmonicNum]
              have hsub : Finset.range r' ⊆ Finset.range r := Finset.range_mono (by omega)
              have hrange_eq : Finset.range r = Finset.range r' ∪ Finset.Ico r' r := by
                ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
              have hdisj : Disjoint (Finset.range r') (Finset.Ico r' r) := by
                rw [Finset.disjoint_left]; intro j h1 h2
                simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
              rw [hrange_eq, Finset.sum_union hdisj]
              ring
            rw [hsum_eq]
            have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
            calc (delta : ℝ) / (d : ℝ)
                = ∑ _j ∈ Finset.Ico r' r, ((1 : ℝ) / (d : ℝ)) := by
                  rw [Finset.sum_const, Nat.card_Ico, show r - r' = delta by omega,
                    nsmul_eq_mul, mul_one_div]
              _ ≤ ∑ j ∈ Finset.Ico r' r, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
                  refine Finset.sum_le_sum (fun j hj => ?_)
                  have hj_lt : j < r := (Finset.mem_Ico.mp hj).2
                  have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
                    exact_mod_cast (by omega : j + 1 ≤ d)
                  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.succ_pos j)) hj1_le
          have hsum_delta : (d : ℝ) * (m : ℝ) ≤ ∑ i : ι, (((R ∩ B i0) ∩ B i).card : ℝ) := by
            have hbi : ∑ i : ι, ((R ∩ B i0) ∩ B i).card =
                ∑ u ∈ R ∩ B i0, (Finset.univ.filter (fun i => u ∈ B i)).card := by
              have h1 : ∀ i : ι, ((R ∩ B i0) ∩ B i).card =
                  ∑ u ∈ R ∩ B i0, if u ∈ B i then 1 else 0 := fun i => by
                rw [← Finset.sum_filter]
                have hf : (R ∩ B i0).filter (fun u => u ∈ B i) = (R ∩ B i0) ∩ B i := by
                  ext u; simp [and_assoc]
                simp [hf]
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun u _ => by rw [← Finset.sum_filter]; simp)
            have hnat : d * m ≤ ∑ i : ι, ((R ∩ B i0) ∩ B i).card := by
              rw [hbi]
              calc d * m = ∑ _u ∈ R ∩ B i0, m := by simp [d]
                _ ≤ ∑ u ∈ R ∩ B i0, (Finset.univ.filter (fun i => u ∈ B i)).card :=
                  Finset.sum_le_sum (fun u hu =>
                    hcov u (hRU (Finset.mem_inter.mp hu).1))
            exact_mod_cast hnat
          have hm_le_diff : (m : ℝ) ≤
              ∑ i : ι, (harmonicNum ((R ∩ B i).card) - harmonicNum ((R' ∩ B i).card)) := by
            have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
            calc (m : ℝ) = ((d : ℝ) * (m : ℝ)) / (d : ℝ) := by field_simp [hd_posR.ne']
              _ ≤ (∑ i : ι, (((R ∩ B i0) ∩ B i).card : ℝ)) / (d : ℝ) :=
                  div_le_div_of_nonneg_right hsum_delta hd_posR.le
              _ = ∑ i : ι, (((R ∩ B i0) ∩ B i).card : ℝ) / (d : ℝ) := by
                  simp only [div_eq_mul_inv, Finset.sum_mul]
              _ ≤ ∑ i : ι, (harmonicNum ((R ∩ B i).card) - harmonicNum ((R' ∩ B i).card)) :=
                  Finset.sum_le_sum (fun i _ => hdiff_i i)
          rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
            Finset.sum_sub_distrib] at *
          linarith
      · have hRe : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
        subst hRe
        refine ⟨[], fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
        simp [harmonicNum]
  obtain ⟨L, hL_cov, hL_bound⟩ := hrec U.card U Finset.Subset.rfl le_rfl
  refine ⟨L.length, fun k => L.get k, fun u hu => ?_, ?_⟩
  · obtain ⟨i, hiL, hiB⟩ := hL_cov u hu
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hiL
    exact ⟨k, hiB⟩
  · refine le_trans hL_bound ?_
    calc ∑ i : ι, harmonicNum ((U ∩ B i).card)
        ≤ ∑ i : ι, (1 + Real.log (max V' 1 : ℝ)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have h1 := harmonicNum_le_one_add_log ((U ∩ B i).card)
          have hle : (U ∩ B i).card ≤ V' :=
            le_trans (Finset.card_le_card Finset.inter_subset_right) (hB_card i)
          have hmax_le : (max ((U ∩ B i).card) 1 : ℝ) ≤ (max V' 1 : ℝ) := by
            exact_mod_cast max_le_max hle le_rfl
          have hlog : Real.log (max ((U ∩ B i).card) 1 : ℝ) ≤ Real.log (max V' 1 : ℝ) :=
            Real.log_le_log (by positivity) hmax_le
          linarith
      _ = (Fintype.card ι : ℝ) * (1 + Real.log (max V' 1 : ℝ)) := by simp; ring

private lemma rpow_base_convexOn {z : ℝ} (hz : 0 < z) :
    ConvexOn ℝ Set.univ (fun t : ℝ => z ^ t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have heq : ∀ t : ℝ, z ^ t = Real.exp (Real.log z * t) := fun t =>
    Real.rpow_def_of_pos hz t
  rw [heq, heq, heq]
  have hlin : Real.log z * (a * x + b * y) = a * (Real.log z * x) + b * (Real.log z * y) := by
    ring
  rw [hlin]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Exact causal exponential bound for `tableA` whenever `z ≥ 1` passes the two rational
endpoint tests (`3 - z - z⁻² > 0` and `(z⁴/2 + 3 z⁻⁸/2 + z⁻²)/3 ≤ 1`) (§11.2). -/
private lemma tableA_causal_exp_bound (z : ℝ) (hz1 : 1 ≤ z)
    (hbr1 : 0 < 3 - z - z⁻¹ ^ 2) (hbr1_sq : z⁻¹ ≤ (3 - z - z⁻¹ ^ 2) ^ 2)
    (hbr2 : z ^ 4 / 2 + 3 * z⁻¹ ^ 8 / 2 + z⁻¹ ^ 2 ≤ 3)
    (l : Word tableA.X 1 → ℝ) (hl : IsUpperVector tableA 1 l) :
    ∑ x : Word tableA.X 1, (1 / 6 : ℝ) * (2 : ℝ) ^ (-(12 * log2 z) * l x) ≤
      z ^ (-4 : ℝ) := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  let l1 : Fin tableA.X → ℝ := fun x => l (fun _ => x)
  have hl1 : (∀ x, 0 ≤ l1 x ∧ l1 x ≤ 1) ∧ ∀ p : Fin tableA.X → ℝ, IsProbDist p →
      g tableA p ≤ ∑ x : Fin tableA.X, p x * l1 x :=
    (isUpperVector_one_iff tableA l1).mp (by
      have heq : (fun u : Word tableA.X 1 => l1 (u 0)) = l :=
        funext fun u => congrArg l (funext fun r => by
          have hr0 : r = 0 := Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq r.2 pnat_one_val))
          rw [hr0])
      rwa [heq])
  let lr : Fin 3 → Fin 2 → ℝ := fun i u =>
    12 * l1 ⟨i.1 * 2 + u.1, by change i.1 * 2 + u.1 < 6; omega⟩
  have hlr_nn : ∀ i u, 0 ≤ lr i u := fun i u => mul_nonneg (by norm_num) (hl1.1 _).1
  have h2a : ∀ i : Fin 3, ∀ u v : Fin 2,
      2 * (4 - lr i u) + (4 - lr ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ v) ≤ 0 := by
    intro i u v
    let x1 : Fin tableA.X := ⟨i.1 * 2 + u.1, by simp [tableA]; omega⟩
    let x2 : Fin tableA.X := ⟨((i.1 + 1) % 3) * 2 + v.1, by simp [tableA]; omega⟩
    have hx_ne : x1 ≠ x2 := by
      intro h; have := congrArg Fin.val h; dsimp [x1, x2] at this; omega
    let p : Fin tableA.X → ℝ := fun x => if x = x1 then 2 / 3 else if x = x2 then 1 / 3 else 0
    have hp : IsProbDist p := by
      refine ⟨fun x => by dsimp [p]; split_ifs <;> norm_num, ?_⟩
      dsimp [p]
      have hs : ∑ x : Fin tableA.X,
            (if x = x1 then (2 / 3 : ℝ) else if x = x2 then 1 / 3 else 0) =
          (∑ x : Fin tableA.X, if x = x1 then (2 / 3 : ℝ) else 0) +
            ∑ x : Fin tableA.X, if x = x2 then (1 / 3 : ℝ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases h1x : x = x1
        · subst h1x; simp [hx_ne]
        · by_cases h2x : x = x2
          · subst h2x; simp [hx_ne.symm]
          · simp [h1x, h2x]
      rw [hs]; norm_num
    let q : Fin tableA.Q := ⟨i.1, by simp [tableA]; omega⟩
    have hq_lb : (4 / 12 : ℝ) ≤ h_q tableA p q := by
      refine Finset.le_inf' (fin_univ_nonempty tableA.hA) _ (fun act _ => ?_)
      have hsum_p : ∑ x : Fin tableA.X, p x * (tableA.c x q act : ℝ) =
          (2 / 3) * (tableA.c x1 q act : ℝ) + (1 / 3) * (tableA.c x2 q act : ℝ) := by
        have h1 : ∀ x : Fin tableA.X, p x * (tableA.c x q act : ℝ) =
            (if x = x1 then (2 / 3) * (tableA.c x q act : ℝ) else 0) +
            (if x = x2 then (1 / 3) * (tableA.c x q act : ℝ) else 0) := fun x => by
          dsimp [p]
          by_cases h1x : x = x1
          · subst h1x; simp [hx_ne]
          · by_cases h2x : x = x2
            · subst h2x; simp [hx_ne.symm]
            · simp [h1x, h2x]
        simp_rw [h1, Finset.sum_add_distrib]
        simp
      rw [hsum_p]
      have hq3 : q.1 < 3 := i.2
      have hq_val : q.1 = i.1 := rfl
      have hx1_i : x1.1 / 2 = i.1 := by dsimp [x1]; omega
      have hx2_i : x2.1 / 2 = (i.1 + 1) % 3 := by dsimp [x2]; omega
      have hne1 : (i.1 + 1) % 3 ≠ i.1 := by omega
      dsimp [tableA, rawLossA]
      simp only [↓reduceIte, hx1_i, hx2_i, hq_val, hne1, eq_self]
      fin_cases act <;> norm_num
    have hg_lb : (4 / 12 : ℝ) ≤ ∑ x : Fin tableA.X, p x * l1 x :=
      le_trans hq_lb (le_trans (Finset.le_sup' (fun q' => h_q tableA p q') (Finset.mem_univ q))
        (hl1.2 p hp))
    have hsum_l : ∑ x : Fin tableA.X, p x * l1 x = (2 / 3) * l1 x1 + (1 / 3) * l1 x2 := by
      have h1 : ∀ x : Fin tableA.X, p x * l1 x =
          (if x = x1 then (2 / 3) * l1 x else 0) + (if x = x2 then (1 / 3) * l1 x else 0) :=
        fun x => by
        dsimp [p]
        by_cases h1x : x = x1
        · subst h1x; simp [hx_ne]
        · by_cases h2x : x = x2
          · subst h2x; simp [hx_ne.symm]
          · simp [h1x, h2x]
      simp_rw [h1, Finset.sum_add_distrib]; simp
    rw [hsum_l] at hg_lb
    have hl1_1 : lr i u = 12 * l1 x1 := rfl
    have hl1_2 : lr ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ v = 12 * l1 x2 := rfl
    linarith
  let aAdv : Fin 3 → ℝ := fun i => max (4 - lr i 0) (4 - lr i 1)
  have ha_step : ∀ i : Fin 3,
      2 * aAdv i + aAdv ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ ≤ 0 := by
    intro i
    dsimp [aAdv]
    rcases max_choice (4 - lr i 0) (4 - lr i 1) with h0 | h1 <;>
      rcases max_choice (4 - lr ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ 0)
        (4 - lr ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ 1) with g0 | g1 <;>
      [ rw [h0, g0]; rw [h0, g1]; rw [h1, g0]; rw [h1, g1] ]
    · exact h2a i 0 0
    · exact h2a i 0 1
    · exact h2a i 1 0
    · exact h2a i 1 1
  have h1_le_half : (z ^ (-1 / 2 : ℝ)) ≤ 3 - z - z⁻¹ ^ 2 := by
    have hsq_rpow : (z ^ (-1 / 2 : ℝ)) ^ 2 = z⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
      norm_num; exact Real.rpow_neg_one z
    nlinarith [sq_nonneg (z ^ (-1 / 2 : ℝ)), Real.rpow_pos_of_pos hz_pos (-1 / 2 : ℝ), hbr1,
      hbr1_sq]
  have hbranch1 : (z + z ^ (-2 : ℝ) + z ^ (-1 / 2 : ℝ)) / 3 ≤ 1 := by
    have hz2 : z ^ (-2 : ℝ) = z⁻¹ ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le,
        Real.rpow_natCast, inv_pow]
    linarith
  have hbranch2 : (z ^ (4 : ℝ) / 2 + 3 * z ^ (-8 : ℝ) / 2 + z ^ (-2 : ℝ)) / 3 ≤ 1 := by
    have hz4 : z ^ (4 : ℝ) = z ^ 4 := by norm_cast
    have hz8 : z ^ (-8 : ℝ) = z⁻¹ ^ 8 := by
      rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le,
        Real.rpow_natCast, inv_pow]
    have hz2 : z ^ (-2 : ℝ) = z⁻¹ ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz_pos.le,
        Real.rpow_natCast, inv_pow]
    rw [hz4, hz8, hz2]; linarith
  have hex_mean_le : (1 / 6 : ℝ) * ∑ x : Fin tableA.X, z ^ (4 - 12 * l1 x) ≤ 1 := by
    have hsplit : ∑ x : Fin tableA.X, z ^ (4 - 12 * l1 x) =
        ∑ i : Fin 3, (z ^ (4 - lr i 0) + z ^ (4 - lr i 1)) := by
      let e32 : Fin 3 × Fin 2 ≃ Fin tableA.X :=
        { toFun := fun p => ⟨p.1.1 * 2 + p.2.1, by change p.1.1 * 2 + p.2.1 < 6; omega⟩
          invFun := fun x =>
            (⟨x.1 / 2, by have := x.2; change x.1 < 6 at this; omega⟩,
             ⟨x.1 % 2, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨a, b⟩ => by
            have ha := a.2
            have hb := b.2
            exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          right_inv := fun x => Fin.ext (by dsimp; omega) }
      rw [← Equiv.sum_comp e32, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.sum_univ_two]
      dsimp [lr, e32]
    rw [hsplit]
    by_cases hall : ∀ i : Fin 3, aAdv i ≤ 0
    · have hle1 : ∀ i : Fin 3, ∀ u : Fin 2, z ^ (4 - lr i u) ≤ 1 := fun i u => by
        have h1 : 4 - lr i u ≤ 0 := by
          have : 4 - lr i u ≤ aAdv i := by
            fin_cases u <;> [exact le_max_left _ _; exact le_max_right _ _]
          linarith [hall i]
        exact Real.rpow_le_one_of_one_le_of_nonpos hz1 h1
      calc (1 / 6 : ℝ) * ∑ i : Fin 3, (z ^ (4 - lr i 0) + z ^ (4 - lr i 1))
          ≤ (1 / 6 : ℝ) * ∑ _i : Fin 3, (1 + 1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun i _ => add_le_add (hle1 i 0) (hle1 i 1))) (by norm_num)
        _ = 1 := by rw [Fin.sum_univ_three]; norm_num
    · push Not at hall
      obtain ⟨iStar, hiStar_pos⟩ := hall
      let i1 : Fin 3 := ⟨(iStar.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
      let i2 : Fin 3 := ⟨(iStar.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
      have hi1_next : (⟨(iStar.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i1 := rfl
      have hi2_next : (⟨(i1.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i2 := by
        ext; dsimp [i1, i2]; omega
      have hi0_next : (⟨(i2.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = iStar := by
        ext; dsimp [i2]; omega
      have ha_i1 : aAdv i1 ≤ -2 * aAdv iStar := by linarith [ha_step iStar]
      have ha_i2 : aAdv i2 ≤ -(aAdv iStar) / 2 := by
        have h := ha_step i2; rw [hi0_next] at h; linarith
      have hiStar_le4 : aAdv iStar ≤ 4 := by
        dsimp [aAdv]; exact max_le (by linarith [hlr_nn iStar 0]) (by linarith [hlr_nn iStar 1])
      have hi1_sum : ∀ u : Fin 2, z ^ (4 - lr i1 u) ≤ z ^ (-2 * aAdv iStar) := fun u =>
        Real.rpow_le_rpow_of_exponent_le hz1 (by
          have : 4 - lr i1 u ≤ aAdv i1 := by
            fin_cases u <;> [exact le_max_left _ _; exact le_max_right _ _]
          linarith)
      have hi2_sum : ∀ u : Fin 2, z ^ (4 - lr i2 u) ≤ z ^ (-(aAdv iStar) / 2) := fun u =>
        Real.rpow_le_rpow_of_exponent_le hz1 (by
          have : 4 - lr i2 u ≤ aAdv i2 := by
            fin_cases u <;> [exact le_max_left _ _; exact le_max_right _ _]
          linarith)
      have hiStar_sum :
          z ^ (4 - lr iStar 0) + z ^ (4 - lr iStar 1) ≤
          if aAdv iStar ≤ 1 then 2 * z ^ (aAdv iStar)
          else z ^ (aAdv iStar) + z ^ (4 - 3 * aAdv iStar) := by
        split_ifs with ha1
        · have h0 :=
            Real.rpow_le_rpow_of_exponent_le hz1 (le_max_left (4 - lr iStar 0) (4 - lr iStar 1))
          have h1 :=
            Real.rpow_le_rpow_of_exponent_le hz1 (le_max_right (4 - lr iStar 0) (4 - lr iStar 1))
          linarith
        · push Not at ha1
          have hmark : ∀ uStar uAlt : Fin 2, uStar ≠ uAlt → 4 - lr iStar uStar = aAdv iStar →
              4 - lr iStar uAlt ≤ 4 - 3 * aAdv iStar := by
            intro uStar uAlt hne hmax
            let xStar : Fin tableA.X := ⟨iStar.1 * 2 + uStar.1, by simp [tableA]; omega⟩
            let xAlt : Fin tableA.X := ⟨iStar.1 * 2 + uAlt.1, by simp [tableA]; omega⟩
            have hx_ne : xStar ≠ xAlt := by
              intro h; have := congrArg Fin.val h; dsimp [xStar, xAlt] at this
              exact hne (Fin.ext (by omega))
            let p : Fin tableA.X → ℝ := fun x =>
              if x = xStar then 3 / 4 else if x = xAlt then 1 / 4 else 0
            have hp : IsProbDist p := by
              refine ⟨fun x => by dsimp [p]; split_ifs <;> norm_num, ?_⟩
              dsimp [p]
              have hs : ∑ x : Fin tableA.X,
                (if x = xStar then (3 / 4 : ℝ) else if x = xAlt then 1 / 4 else 0) =
                  (∑ x : Fin tableA.X, if x = xStar then (3 / 4 : ℝ) else 0) +
                    ∑ x : Fin tableA.X, if x = xAlt then (1 / 4 : ℝ) else 0 := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun x _ => ?_)
                by_cases h1x : x = xStar
                · subst h1x; simp [hx_ne]
                · by_cases h2x : x = xAlt
                  · subst h2x; simp [hx_ne.symm]
                  · simp [h1x, h2x]
              rw [hs]; norm_num
            let q : Fin tableA.Q := ⟨iStar.1 + 3, by simp [tableA]; omega⟩
            have hq_lb : (3 / 12 : ℝ) ≤ h_q tableA p q := by
              refine Finset.le_inf' (fin_univ_nonempty tableA.hA) _ (fun act _ => ?_)
              have hsum_p : ∑ x : Fin tableA.X, p x * (tableA.c x q act : ℝ) =
                  (3 / 4) * (tableA.c xStar q act : ℝ) + (1 / 4) * (tableA.c xAlt q act : ℝ) := by
                have h1 : ∀ x : Fin tableA.X, p x * (tableA.c x q act : ℝ) =
                    (if x = xStar then (3 / 4) * (tableA.c x q act : ℝ) else 0) +
                    (if x = xAlt then (1 / 4) * (tableA.c x q act : ℝ) else 0) := fun x => by
                  dsimp [p]
                  by_cases h1x : x = xStar
                  · subst h1x; simp [hx_ne]
                  · by_cases h2x : x = xAlt
                    · subst h2x; simp [hx_ne.symm]
                    · simp [h1x, h2x]
                simp_rw [h1, Finset.sum_add_distrib]; simp
              rw [hsum_p]
              have hq_not_lt : ¬ (q.1 < 3) := by dsimp [q]; omega
              have hq_sub : q.1 - 3 = iStar.1 := by dsimp [q]; omega
              have hxS_i : xStar.1 / 2 = iStar.1 := by dsimp [xStar]; omega
              have hxA_i : xAlt.1 / 2 = iStar.1 := by dsimp [xAlt]; omega
              have hxS_u : xStar.1 % 2 = uStar.1 := by dsimp [xStar]; omega
              have hxA_u : xAlt.1 % 2 = uAlt.1 := by dsimp [xAlt]; omega
              dsimp [tableA, rawLossA]
              simp only [hq_not_lt, ↓reduceIte, hq_sub, hxS_i, hxA_i, hxS_u, hxA_u, eq_self]
              fin_cases act
              · have h02 : (0 : ℕ) ≠ 2 := by decide
                by_cases hu : uStar.1 = 0
                · have h0s : (0 : ℕ) = uStar.1 := hu.symm
                  have h0a : (0 : ℕ) ≠ uAlt.1 := by intro h; exact hne (Fin.ext (by omega))
                  simp only [h02, ↓reduceIte, ← h0s, eq_self, h0a]; norm_num
                · have h0a : (0 : ℕ) = uAlt.1 := by omega
                  rw [← h0a]
                  simp only [h02, ↓reduceIte, Ne.symm hu, eq_self]; norm_num
              · have h12 : (1 : ℕ) ≠ 2 := by decide
                by_cases hu : uStar.1 = 1
                · have h1s : (1 : ℕ) = uStar.1 := hu.symm
                  have h1a : (1 : ℕ) ≠ uAlt.1 := by intro h; exact hne (Fin.ext (by omega))
                  simp only [h12, ↓reduceIte, ← h1s, eq_self, h1a]; norm_num
                · have h1a : (1 : ℕ) = uAlt.1 := by omega
                  rw [← h1a]
                  simp only [h12, ↓reduceIte, Ne.symm hu, eq_self]; norm_num
              · simp only [↓reduceIte]; norm_num
            have hg_lb : (3 / 12 : ℝ) ≤ ∑ x : Fin tableA.X, p x * l1 x :=
              le_trans hq_lb (le_trans (Finset.le_sup' (fun q' => h_q tableA p q')
                (Finset.mem_univ q)) (hl1.2 p hp))
            have hsum_l : ∑ x : Fin tableA.X, p x * l1 x =
                (3 / 4) * l1 xStar + (1 / 4) * l1 xAlt := by
              have h1 : ∀ x : Fin tableA.X, p x * l1 x =
                  (if x = xStar then (3 / 4) * l1 x else 0) +
                  (if x = xAlt then (1 / 4) * l1 x else 0) := fun x => by
                dsimp [p]
                by_cases h1x : x = xStar
                · subst h1x; simp [hx_ne]
                · by_cases h2x : x = xAlt
                  · subst h2x; simp [hx_ne.symm]
                  · simp [h1x, h2x]
              simp_rw [h1, Finset.sum_add_distrib]; simp
            rw [hsum_l] at hg_lb
            have hlS : lr iStar uStar = 12 * l1 xStar := rfl
            have hlA : lr iStar uAlt = 12 * l1 xAlt := rfl
            linarith
          rcases max_choice (4 - lr iStar 0) (4 - lr iStar 1) with hm0 | hm1
          · have halt := hmark 0 1 (by decide) hm0.symm
            rw [← hm0]
            linarith [Real.rpow_le_rpow_of_exponent_le hz1 halt]
          · have halt := hmark 1 0 (by decide) hm1.symm
            rw [← hm1, add_comm (z ^ (4 - lr iStar 0))]
            linarith [Real.rpow_le_rpow_of_exponent_le hz1 halt]
      have h3part : ∑ i : Fin 3, (z ^ (4 - lr i 0) + z ^ (4 - lr i 1)) =
          (z ^ (4 - lr iStar 0) + z ^ (4 - lr iStar 1)) +
          (z ^ (4 - lr i1 0) + z ^ (4 - lr i1 1)) +
          (z ^ (4 - lr i2 0) + z ^ (4 - lr i2 1)) := by
        have hne01 : iStar ≠ i1 := by
          intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
        have hne02 : iStar ≠ i2 := by
          intro h; have := congrArg Fin.val h; dsimp [i2] at this; omega
        have hne12 : i1 ≠ i2 := by
          intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
        have huniv : ({iStar, i1, i2} : Finset (Fin 3)) = Finset.univ := by
          ext k; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
          fin_cases iStar <;> fin_cases k <;> simp [i1, i2, Fin.ext_iff]
        rw [← huniv]
        rw [Finset.sum_insert (by simp [hne01, hne02]),
          Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
        ring
      rw [h3part]
      have hconv := rpow_base_convexOn hz_pos
      let a := aAdv iStar
      change (1 / 6 : ℝ) * ((z ^ (4 - lr iStar 0) + z ^ (4 - lr iStar 1)) +
        (z ^ (4 - lr i1 0) + z ^ (4 - lr i1 1)) +
        (z ^ (4 - lr i2 0) + z ^ (4 - lr i2 1))) ≤ 1
      by_cases ha1 : a ≤ 1
      · have his : z ^ (4 - lr iStar 0) + z ^ (4 - lr iStar 1) ≤ 2 * z ^ a := by
          simpa [a, ha1] using hiStar_sum
        have h_bnd : (1 / 6 : ℝ) * ((z ^ (4 - lr iStar 0) + z ^ (4 - lr iStar 1)) +
            (z ^ (4 - lr i1 0) + z ^ (4 - lr i1 1)) +
            (z ^ (4 - lr i2 0) + z ^ (4 - lr i2 1))) ≤
            (z ^ a + z ^ (-2 * a) + z ^ (-a / 2)) / 3 := by
          linarith [his, hi1_sum 0, hi1_sum 1, hi2_sum 0, hi2_sum 1]
        have ha0 : 0 ≤ a := hiStar_pos.le
        have hconv_pt : ∀ t0 t1 : ℝ, z ^ ((1 - a) * t0 + a * t1) ≤ (1 - a) * z ^ t0 + a * z ^ t1 :=
          fun t0 t1 => by
            have := hconv.2 (Set.mem_univ t0) (Set.mem_univ t1) (sub_nonneg.mpr ha1) ha0 (by ring)
            simpa [smul_eq_mul] using this
        have hc1 : z ^ a ≤ (1 - a) * 1 + a * z := by
          simpa using hconv_pt 0 1
        have hc2 : z ^ (-2 * a) ≤ (1 - a) * 1 + a * z ^ (-2 : ℝ) := by
          calc z ^ (-2 * a) = z ^ ((1 - a) * 0 + a * (-2 : ℝ)) := by congr 1; ring
            _ ≤ (1 - a) * z ^ (0 : ℝ) + a * z ^ (-2 : ℝ) := hconv_pt 0 (-2 : ℝ)
            _ = (1 - a) * 1 + a * z ^ (-2 : ℝ) := by simp
        have hc3 : z ^ (-a / 2) ≤ (1 - a) * 1 + a * z ^ (-1 / 2 : ℝ) := by
          calc z ^ (-a / 2) = z ^ ((1 - a) * 0 + a * (-1 / 2 : ℝ)) := by congr 1; ring
            _ ≤ (1 - a) * z ^ (0 : ℝ) + a * z ^ (-1 / 2 : ℝ) := hconv_pt 0 (-1 / 2 : ℝ)
            _ = (1 - a) * 1 + a * z ^ (-1 / 2 : ℝ) := by simp
        have hsum_c : (z ^ a + z ^ (-2 * a) + z ^ (-a / 2)) / 3 ≤
            (1 - a) * 1 + a * ((z + z ^ (-2 : ℝ) + z ^ (-1 / 2 : ℝ)) / 3) := by linarith
        nlinarith [ha0, ha1, hbranch1]
      · push Not at ha1
        have his : z ^ (4 - lr iStar 0) + z ^ (4 - lr iStar 1) ≤ z ^ a + z ^ (4 - 3 * a) := by
          simpa [a, not_le.mpr ha1] using hiStar_sum
        have h_bnd : (1 / 6 : ℝ) * ((z ^ (4 - lr iStar 0) + z ^ (4 - lr iStar 1)) +
            (z ^ (4 - lr i1 0) + z ^ (4 - lr i1 1)) +
            (z ^ (4 - lr i2 0) + z ^ (4 - lr i2 1))) ≤
            (z ^ a + z ^ (4 - 3 * a) + 2 * z ^ (-2 * a) + 2 * z ^ (-a / 2)) / 6 := by
          linarith [his, hi1_sum 0, hi1_sum 1, hi2_sum 0, hi2_sum 1]
        let lam : ℝ := (a - 1) / 3
        have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
        have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith [hiStar_le4]
        have hconv_pt : ∀ t0 t1 : ℝ,
            z ^ ((1 - lam) * t0 + lam * t1) ≤ (1 - lam) * z ^ t0 + lam * z ^ t1 :=
          fun t0 t1 => by
            have := hconv.2 (Set.mem_univ t0) (Set.mem_univ t1)
              (sub_nonneg.mpr hlam1) hlam0 (by ring)
            simpa [smul_eq_mul] using this
        have hc1 : z ^ a ≤ (1 - lam) * z + lam * z ^ (4 : ℝ) := by
          calc z ^ a = z ^ ((1 - lam) * 1 + lam * 4) := by congr 1; dsimp [lam]; ring
            _ ≤ (1 - lam) * z ^ (1 : ℝ) + lam * z ^ (4 : ℝ) := hconv_pt 1 4
            _ = (1 - lam) * z + lam * z ^ (4 : ℝ) := by simp
        have hc2 : z ^ (4 - 3 * a) ≤ (1 - lam) * z + lam * z ^ (-8 : ℝ) := by
          calc z ^ (4 - 3 * a) = z ^ ((1 - lam) * 1 + lam * (-8 : ℝ)) := by
                congr 1; dsimp [lam]; ring
            _ ≤ (1 - lam) * z ^ (1 : ℝ) + lam * z ^ (-8 : ℝ) := hconv_pt 1 (-8)
            _ = (1 - lam) * z + lam * z ^ (-8 : ℝ) := by simp
        have hc3 : z ^ (-2 * a) ≤ (1 - lam) * z ^ (-2 : ℝ) + lam * z ^ (-8 : ℝ) := by
          calc z ^ (-2 * a) = z ^ ((1 - lam) * (-2 : ℝ) + lam * (-8 : ℝ)) := by
                congr 1; dsimp [lam]; ring
            _ ≤ (1 - lam) * z ^ (-2 : ℝ) + lam * z ^ (-8 : ℝ) := hconv_pt (-2) (-8)
        have hc4 : z ^ (-a / 2) ≤ (1 - lam) * z ^ (-1 / 2 : ℝ) + lam * z ^ (-2 : ℝ) := by
          calc z ^ (-a / 2) = z ^ ((1 - lam) * (-1 / 2 : ℝ) + lam * (-2 : ℝ)) := by
                congr 1; dsimp [lam]; ring
            _ ≤ (1 - lam) * z ^ (-1 / 2 : ℝ) + lam * z ^ (-2 : ℝ) := hconv_pt (-1 / 2) (-2)
        have hsum_c : (z ^ a + z ^ (4 - 3 * a) + 2 * z ^ (-2 * a) + 2 * z ^ (-a / 2)) / 6 ≤
            (1 - lam) * ((z + z ^ (-2 : ℝ) + z ^ (-1 / 2 : ℝ)) / 3) +
            lam * ((z ^ (4 : ℝ) / 2 + 3 * z ^ (-8 : ℝ) / 2 + z ^ (-2 : ℝ)) / 3) := by linarith
        nlinarith [hlam0, hlam1, hbranch1, hbranch2]
  have hpow_rw : ∀ x : Word tableA.X 1,
      (2 : ℝ) ^ (-(12 * log2 z) * l x) = z ^ (-4 : ℝ) * z ^ (4 - 12 * l1 (x 0)) := by
    intro x
    have hx_eq : l x = l1 (x 0) := by
      dsimp [l1]; congr 1; ext r; rw [Subsingleton.elim r 0]
    rw [hx_eq]
    have heq2 : (2 : ℝ) ^ (-(12 * log2 z) * l1 (x 0)) = z ^ (-(12 * l1 (x 0))) := by
      rw [show -(12 * log2 z) * l1 (x 0) = log2 z * (-(12 * l1 (x 0))) by ring,
        Real.rpow_mul (by norm_num), two_rpow_log2_eq hz_pos]
    rw [heq2, ← Real.rpow_add hz_pos,
      show (-4 : ℝ) + (4 - 12 * l1 (x 0)) = -(12 * l1 (x 0)) by ring]
  let e1 : Word tableA.X 1 ≃ Fin tableA.X :=
    { toFun := fun u => u 0
      invFun := fun x _ => x
      left_inv := fun u => by ext r; rw [Subsingleton.elim r 0]
      right_inv := fun _ => rfl }
  calc ∑ x : Word tableA.X 1, (1 / 6 : ℝ) * (2 : ℝ) ^ (-(12 * log2 z) * l x)
      = z ^ (-4 : ℝ) * ((1 / 6 : ℝ) * ∑ x : Word tableA.X 1, z ^ (4 - 12 * l1 (x 0))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [hpow_rw x]; ring
    _ = z ^ (-4 : ℝ) * ((1 / 6 : ℝ) * ∑ x : Fin tableA.X, z ^ (4 - 12 * l1 x)) := by
        have hsum_e : ∑ x : Word tableA.X 1, z ^ (4 - 12 * l1 (x 0)) =
            ∑ x : Fin tableA.X, z ^ (4 - 12 * l1 x) := by
          rw [← Equiv.sum_comp e1.symm]
          rfl
        rw [hsum_e]
    _ ≤ z ^ (-4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hex_mean_le (Real.rpow_nonneg hz_pos.le _)
    _ = z ^ (-4 : ℝ) := mul_one _

private lemma witnessA_int15_sep :
    149 ^ 15 * 15 ^ 15 > 100 ^ 15 * 3 ^ 15 * 11 ^ 11 * 3 ^ 3 := by decide

private lemma witnessA_poly240_lt_250 :
    (polyPowTrunc 81 [1, 1, 1] 240).sum < 2 ^ 250 := by
  rw [← kron81_eq_sum_ternary_240]
  decide

private lemma witnessA_poly240_cov_139 :
    176 * 3 ^ 240 < (polyPowTrunc 81 [1, 1, 1] 240).sum * 2 ^ 139 := by
  rw [← kron81_eq_sum_ternary_240]
  decide

private lemma witnessA_747_240_check :
    2 ^ 19 * fpBase < powDn (natDivDn (747 ^ 2) (2 * 500 ^ 2)) 120 := by decide

private lemma witnessA_2_139_lt_747_240 : 2 ^ 139 * 500 ^ 240 < 747 ^ 240 := by
  let r : ℚ := 747 ^ 2 / (2 * 500 ^ 2)
  have hr_eq : r = ((747 ^ 2 : ℕ) : ℚ) / ((2 * 500 ^ 2 : ℕ) : ℚ) := by
    dsimp [r]; norm_num
  have hdn := powDn_nat_spec (a := 747 ^ 2) (b := 2 * 500 ^ 2) (by decide) 120
  rw [← hr_eq] at hdn
  have hchk :
      ((2 ^ 19 : ℕ) : ℚ) < (powDn (natDivDn (747 ^ 2) (2 * 500 ^ 2)) 120 : ℚ) / fpBase := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr fpBase_pos)]
    exact_mod_cast witnessA_747_240_check
  have hrpow : ((2 ^ 19 : ℕ) : ℚ) < r ^ 120 := lt_of_lt_of_le hchk hdn
  have hq : ((2 ^ 139 * 500 ^ 240 : ℕ) : ℚ) < (747 ^ 240 : ℕ) := by
    have hmul := mul_lt_mul_of_pos_right hrpow
      (by positivity : (0 : ℚ) < (2 ^ 120 * 500 ^ 240 : ℕ))
    have hl : ((2 ^ 19 : ℕ) : ℚ) * (2 ^ 120 * 500 ^ 240 : ℕ) = (2 ^ 139 * 500 ^ 240 : ℕ) := by
      push_cast; ring
    have hr : r ^ 120 * (2 ^ 120 * 500 ^ 240 : ℕ) = (747 ^ 240 : ℕ) := by
      dsimp [r]; field
    linarith
  exact_mod_cast hq

private def witnessA_V240 : ℕ :=
  (Finset.univ.filter (fun d : Fin 240 → Fin 3 => ∑ r : Fin 240, (d r).1 ≤ 80)).card

private lemma witnessA_V240_eq_poly :
    witnessA_V240 = (polyPowTrunc 81 [1, 1, 1] 240).sum :=
  (polyPowTrunc_ternary_sum 240).symm

private lemma mod3_add_sub_cancel (y c : ℕ) (hy : y < 3) (hc : c < 3) :
    (c + (y + 3 - c) % 3) % 3 = y := by
  omega

private lemma mod3_sub_add_cancel (d c : ℕ) (hd : d < 3) (hc : c < 3) :
    ((c + d) % 3 + 3 - c) % 3 = d := by
  omega

private lemma mod3_sub_sub_inv (y c : ℕ) (hy : y < 3) (hc : c < 3) :
    (y + 3 - (y + 3 - c) % 3) % 3 = c := by
  omega

private lemma witnessA_V240_pos : 0 < witnessA_V240 := by
  have h := witnessA_poly240_cov_139
  rw [← witnessA_V240_eq_poly] at h
  by_contra h0
  have hz : witnessA_V240 = 0 := Nat.eq_zero_of_not_pos h0
  rw [hz, zero_mul] at h
  exact absurd h (Nat.not_lt_zero _)

open Classical in
private def hammingBall (m R : ℕ) (c : Fin m → Fin 3) : Finset (Fin m → Fin 3) :=
  Finset.univ.filter (fun y => ∑ r : Fin m, ((y r).1 + 3 - (c r).1) % 3 ≤ R)

open Classical in
private lemma hammingBall_card (m R : ℕ) (c : Fin m → Fin 3) :
    (hammingBall m R c).card =
      (Finset.univ.filter (fun d : Fin m → Fin 3 => ∑ r : Fin m, (d r).1 ≤ R)).card := by
  classical
  let ec : (Fin m → Fin 3) ≃ (Fin m → Fin 3) :=
    { toFun := fun y r => ⟨((y r).1 + 3 - (c r).1) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩
      invFun := fun d r => ⟨((c r).1 + (d r).1) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩
      left_inv := fun y => funext (fun r => Fin.ext
        (mod3_add_sub_cancel (y r).1 (c r).1 (y r).2 (c r).2))
      right_inv := fun d => funext (fun r => Fin.ext
        (mod3_sub_add_cancel (d r).1 (c r).1 (d r).2 (c r).2)) }
  refine Finset.card_bij (fun y _ => ec y) ?_ ?_ ?_
  · intro y hy
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, ec] at hy ⊢
    exact hy
  · intro y1 _ y2 _ heq; exact ec.injective heq
  · intro d hd
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    refine ⟨ec.symm d, ?_, ec.apply_symm_apply d⟩
    dsimp [ec]
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun r _ => ?_))) hd
    exact mod3_sub_add_cancel (d r).1 (c r).1 (d r).2 (c r).2

open Classical in
private lemma hammingBall_cov (m R : ℕ) (y : Fin m → Fin 3) :
    (Finset.univ.filter (fun d : Fin m → Fin 3 => ∑ r : Fin m, (d r).1 ≤ R)).card ≤
      (Finset.univ.filter (fun c => y ∈ hammingBall m R c)).card := by
  classical
  let ey : (Fin m → Fin 3) ≃ (Fin m → Fin 3) :=
    { toFun := fun c r => ⟨((y r).1 + 3 - (c r).1) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩
      invFun := fun d r => ⟨((y r).1 + 3 - (d r).1) % 3, Nat.mod_lt _ (Nat.zero_lt_succ 2)⟩
      left_inv := fun c => funext (fun r => Fin.ext
        (mod3_sub_sub_inv (y r).1 (c r).1 (y r).2 (c r).2))
      right_inv := fun d => funext (fun r => Fin.ext
        (mod3_sub_sub_inv (y r).1 (d r).1 (y r).2 (d r).2)) }
  refine le_of_eq (Eq.symm (Finset.card_bij (fun c _ => ey c) ?_ ?_ ?_))
  · intro c hc
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, ey] at hc ⊢
    exact hc
  · intro c1 _ c2 _ heq; exact ey.injective heq
  · intro d hd
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    refine ⟨ey.symm d, ?_, ey.apply_symm_apply d⟩
    dsimp [ey]
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun r _ => ?_))) hd
    exact mod3_sub_sub_inv (y r).1 (d r).1 (y r).2 (d r).2

open Classical in
private lemma hammingBall_greedy (m R V' : ℕ) (hV_pos : 0 < V')
    (hV_eq : V' = (Finset.univ.filter (fun d : Fin m → Fin 3 => ∑ r : Fin m, (d r).1 ≤ R)).card) :
    ∃ (K : ℕ) (f : Fin K → (Fin m → Fin 3)),
      (∀ u : Fin m → Fin 3, ∃ k : Fin K, u ∈ hammingBall m R (f k)) ∧
      (K : ℝ) * (V' : ℝ) ≤ ((3 : ℝ) ^ m) * (1 + Real.log (max V' 1 : ℝ)) := by
  classical
  obtain ⟨K, f, hf_cov, hK_bound⟩ := greedy_cover_harmonic_charge
    (Finset.univ : Finset (Fin m → Fin 3)) (hammingBall m R) V' V' hV_pos
    (fun c => by rw [hammingBall_card m R c, ← hV_eq])
    (fun y _ => by
      convert (by simpa only [← hV_eq] using hammingBall_cov m R y))
  have hcard_eq : (Fintype.card (Fin m → Fin 3) : ℝ) = (3 : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard_eq] at hK_bound
  exact ⟨K, f, fun u => hf_cov u (Finset.mem_univ u), hK_bound⟩

open Classical in
private lemma witnessA_feas_of_ball (m R : ℕ) (b : ℕ+) (D : ℚ) (K : ℕ)
    (hb : b.1 = 2 * m) (hK_pos : 1 ≤ K) (f : Fin K → (Fin m → Fin 3))
    (hf_cov : ∀ u : Fin m → Fin 3, ∃ k : Fin K, u ∈ hammingBall m R (f k))
    (hRD : ((m * 6 + 3 * R : ℕ) : ℝ) / 12 ≤ (b.1 : ℝ) * (D : ℝ)) :
    HasJCoverSize tableA b D K := by
  let proj : Word tableA.X b.1 → (Fin m → Fin 3) := fun u r =>
    ⟨((u ⟨2 * r.1, by omega⟩).1 / 2 + (u ⟨2 * r.1 + 1, by omega⟩).1 / 2) % 3,
      Nat.mod_lt _ (by decide)⟩
  refine ⟨hK_pos, fun k => Finset.univ.filter (fun u => proj u ∈ hammingBall m R (f k)),
    fun u => by
      obtain ⟨k, hk⟩ := hf_cov (proj u)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hk⟩⟩,
    fun k => ?_⟩
  let dec : JDecoder tableA b.1 := fun q i =>
    let r : Fin m := ⟨i.1 / 2, by omega⟩
    let pos : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
    stratA_probs (f k r) (q ⟨2 * r.1, by omega⟩) (q ⟨2 * r.1 + 1, by omega⟩) pos
  refine ⟨dec, fun u hu q => ?_⟩
  have huB : proj u ∈ hammingBall m R (f k) := (Finset.mem_filter.mp hu).2
  have hsum_t : ∑ r : Fin m, ((proj u r).1 + 3 - (f k r).1) % 3 ≤ R :=
    (Finset.mem_filter.mp huB).2
  let eb : Fin b.1 ≃ Fin m × Fin 2 :=
    { toFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩)
      invFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp only; have := Nat.div_add_mod i.1 2; omega)
      right_inv := fun p => Prod.ext (Fin.ext (by dsimp only; have := p.2.2; omega))
        (Fin.ext (by dsimp only; have := p.2.2; omega)) }
  rw [← Equiv.sum_comp eb.symm, Fintype.sum_prod_type]
  have hpair_le : ∀ r : Fin m,
      (∑ pos : Fin 2, ∑ a : Fin 3,
        (dec q (eb.symm (r, pos))).probs a *
          (tableA.c (u (eb.symm (r, pos))) (q (eb.symm (r, pos))) a : ℝ)) ≤
      ((6 + 3 * (((proj u r).1 + 3 - (f k r).1) % 3 : ℕ) : ℚ) : ℝ) / 12 := by
    intro r
    let ur : Word tableA.X 2 := fun pos => u ⟨2 * r.1 + pos.1, by omega⟩
    let qr : Fin 2 → Fin tableA.Q := fun pos => q ⟨2 * r.1 + pos.1, by omega⟩
    have hstep := stratA_two_pos_loss_le (f k r) ur qr
    have heq_lhs : (∑ pos : Fin 2, ∑ a : Fin 3,
        (dec q (eb.symm (r, pos))).probs a *
          (tableA.c (u (eb.symm (r, pos))) (q (eb.symm (r, pos))) a : ℝ)) =
        ∑ pos : Fin 2, ∑ a : Fin 3,
          (stratA_probs (f k r) (qr 0) (qr 1) pos).probs a *
            (tableA.c (ur pos) (qr pos) a : ℝ) := by
      refine Finset.sum_congr rfl (fun pos _ => Finset.sum_congr rfl (fun a _ => ?_))
      have hr_idx : (2 * r.1 + pos.1) / 2 = r.1 := by have := pos.2; omega
      have hpos_idx : (2 * r.1 + pos.1) % 2 = pos.1 := by have := pos.2; omega
      dsimp [dec, ur, qr, eb]
      refine congrArg (· * _) (congrArg (fun (d : Simplex tableA.A tableA.hA) => d.probs a) ?_)
      congr 1
      · exact congrArg (f k) (Fin.ext hr_idx)
      · exact congrArg q (Fin.ext (by dsimp only; omega))
      · exact congrArg q (Fin.ext (by dsimp only; omega))
      · exact Fin.ext hpos_idx
    have hmod_eq : ((ur 0).1 / 2 + (ur 1).1 / 2 + 3 - (f k r).1) % 3 =
        ((proj u r).1 + 3 - (f k r).1) % 3 := by
      dsimp [ur, proj]; omega
    rw [heq_lhs, ← hmod_eq]
    exact hstep
  calc ∑ r : Fin m, ∑ pos : Fin 2, ∑ a : Fin 3,
          (dec q (eb.symm (r, pos))).probs a *
            (tableA.c (u (eb.symm (r, pos))) (q (eb.symm (r, pos))) a : ℝ)
      ≤ ∑ r : Fin m,
          ((6 + 3 * (((proj u r).1 + 3 - (f k r).1) % 3 : ℕ) : ℚ) : ℝ) / 12 :=
        Finset.sum_le_sum (fun r _ => hpair_le r)
    _ = ((m * 6 + 3 * ∑ r : Fin m, ((proj u r).1 + 3 - (f k r).1) % 3 : ℕ) : ℝ) / 12 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← div_eq_mul_inv]
        congr 1
        push_cast
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ ≤ ((m * 6 + 3 * R : ℕ) : ℝ) / 12 := by gcongr
    _ ≤ (b.1 : ℝ) * (D : ℝ) := hRD

open Classical in
private lemma witnessA_KJ480_lt_of_V (V' : ℕ) (hV_eq : V' = witnessA_V240)
    (hV_pos : 0 < V') (hV_lt250 : V' < 2 ^ 250) (hV_cov : 3 ^ 240 * 176 < V' * 2 ^ 139)
    (hD0 : 0 ≤ (7 / 24 : ℚ)) :
    K_J tableA 480 (7 / 24) hD0 < 2 ^ 139 := by
  let D : ℚ := 7 / 24
  obtain ⟨K, f, hf_cov, hK_bound⟩ := hammingBall_greedy 240 80 V' hV_pos hV_eq
  have hK_lt : K < 2 ^ 139 := by
    have hV_lt250R : (V' : ℝ) < (2 : ℝ) ^ (250 : ℕ) := by exact_mod_cast hV_lt250
    have hmaxV : (max V' 1 : ℝ) = (V' : ℝ) := by exact_mod_cast Nat.max_eq_left hV_pos
    have hlogV : Real.log (max V' 1 : ℝ) < 175 := by
      rw [hmaxV]
      have h1 : Real.log (V' : ℝ) < Real.log ((2 : ℝ) ^ (250 : ℕ)) :=
        Real.log_lt_log (by exact_mod_cast hV_pos) hV_lt250R
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      have hln2 : Real.log 2 < (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]
      linarith
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ 240 := pow_pos (by norm_num) 240
    have hKm_lt : (K : ℝ) * (V' : ℝ) < (3 : ℝ) ^ 240 * 176 := by
      have hlt1 : (3 : ℝ) ^ 240 * (1 + Real.log (max V' 1 : ℝ)) < (3 : ℝ) ^ 240 * 176 :=
        mul_lt_mul_of_pos_left (by linarith) h3pos
      exact lt_of_le_of_lt hK_bound hlt1
    have hcov_139 : ((3 : ℝ) ^ 240) * 176 < (V' : ℝ) * (2 : ℝ) ^ 139 := by
      exact_mod_cast hV_cov
    have hKV_nat : (K : ℝ) * (V' : ℝ) < (2 : ℝ) ^ 139 * (V' : ℝ) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right hKV_nat (Nat.cast_nonneg V')
  have hK_pos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0
    obtain ⟨k, _⟩ := hf_cov (fun _ => 0)
    exact Fin.elim0 k
  have hfeas480 : HasJCoverSize tableA 480 (7 / 24) K :=
    witnessA_feas_of_ball 240 80 480 (7 / 24) K rfl hK_pos f hf_cov (by
      have hb_eq : ((480 : ℕ+).1 : ℝ) = 480 := by exact_mod_cast (by decide : (480 : ℕ+).1 = 480)
      rw [hb_eq]; norm_num)
  have hK_le_pow : K ≤ tableA.X ^ (480 : ℕ+).1 := Nat.le_of_lt (
    lt_of_lt_of_le (lt_of_lt_of_le hK_lt (Nat.pow_le_pow_left (by decide) 139))
      (Nat.pow_le_pow_right tableA.hX (by decide : 139 ≤ (480 : ℕ+).1)))
  have hKJ_le_K : K_J tableA 480 (7 / 24) hD0 ≤ K :=
    Nat.find_min' (exists_exact_J_cover tableA 480 (7 / 24) hD0) ⟨hK_le_pow, hfeas480⟩
  exact lt_of_le_of_lt hKJ_le_K hK_lt

/-- Full Witness A separation theorem at `D = 7/24` (§11.2):
asymptotic `R_J ≤ R_2/2 < R_C`, causal `R_C ≥ (log2 (149/100)) / 2`, and finite-length
`N = 240` (`n = 480`) certificate `K_J < 2^139 < (747/500)^240 ≤ K_C`. -/
theorem witness_A_L2_separation :
    let D : ℚ := 7 / 24
    let hD0 : 0 ≤ D := by norm_num
    let q15 : Fin 3 → ℝ := fun k => if k.1 = 0 then 11 / 15 else if k.1 = 1 then 3 / 15 else 1 / 15
    R_J tableA D hD0 ≤ R_b tableA 2 D / 2 ∧
    R_b tableA 2 D / 2 ≤ (log2 3 - shannonEntropy q15) / 2 ∧
    (log2 3 - shannonEntropy q15) / 2 < log2 (149 / 100 : ℝ) / 2 ∧
    log2 (149 / 100 : ℝ) / 2 ≤ R_C tableA D hD0 ∧
    K_J tableA 480 D hD0 < 2 ^ 139 ∧
    ((2 ^ 139 : ℝ) < (747 / 500 : ℝ) ^ 240 ∧
      ((747 / 500 : ℝ) ^ 240 ≤ (K_C tableA 480 D hD0 : ℝ))) := by
  intro D hD0 q15
  classical
  have hRJ_le_R2 : R_J tableA D hD0 ≤ R_b tableA 2 D / 2 := by
    have h := R_J_le_R_b_div tableA 2 (D := D) (by norm_num [D])
    have h2 : ((2 : ℕ+).1 : ℝ) = 2 := by rw [pnat_two_val, Nat.cast_two]
    rwa [h2] at h
  have hR2_le : R_b tableA 2 D / 2 ≤ (log2 3 - shannonEntropy q15) / 2 := by
    have hV2_lb : ∀ {s : ℝ} (hs : 0 ≤ s),
        ((2 : ℝ) ^ (-s / 2) + (2 : ℝ) ^ (-3 * s / 4) + (2 : ℝ) ^ (-s)) / 3 ≤ V_b tableA 2 s := by
      intro s _
      refine le_csInf (ch03_outer_Vb_nonempty tableA 2 s) ?_
      rintro v ⟨P, hP, rfl⟩
      have hbdd : BddAbove { w : ℝ | ∃ l : Word tableA.X 2 → ℝ, IsUpperVector tableA 2 l ∧
          w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
        refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
        have hl0 : ∀ u, 0 ≤ l u := hl.1
        calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
              Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith [hl0 u]))
                (hP.1 u))
          _ = 1 := by simpa using hP.2
      let l_h : Fin 3 → Word tableA.X 2 → ℝ := fun h u =>
        ((6 + 3 * (((u 0).1 / 2 + (u 1).1 / 2 + 3 - h.1) % 3 : ℕ) : ℚ) : ℝ) / 12
      have hpt_avg : ∀ u : Word tableA.X 2,
          (∑ h : Fin 3, (1 / 3 : ℝ) * (2 : ℝ) ^ (-s * l_h h u)) =
          ((2 : ℝ) ^ (-s / 2) + (2 : ℝ) ^ (-3 * s / 4) + (2 : ℝ) ^ (-s)) / 3 := by
        intro u
        let m := ((u 0).1 / 2 + (u 1).1 / 2) % 3
        have hm : m < 3 := Nat.mod_lt _ (by decide)
        have hperm : ∀ h : Fin 3,
            ((u 0).1 / 2 + (u 1).1 / 2 + 3 - h.1) % 3 = (m + 3 - h.1) % 3 := by
          intro h; dsimp [m]; omega
        rw [Fin.sum_univ_three]
        have hp0 : ((u 0).1 / 2 + (u 1).1 / 2 + 3) % 3 = (m + 3) % 3 := by dsimp [m]; omega
        have hp1 : ((u 0).1 / 2 + (u 1).1 / 2 + 2) % 3 = (m + 2) % 3 := by dsimp [m]; omega
        have hp2 : ((u 0).1 / 2 + (u 1).1 / 2 + 3 - 2) % 3 = (m + 1) % 3 := by dsimp [m]; omega
        dsimp [l_h]
        rw [hp0, hp1, hp2]
        interval_cases m <;> norm_num <;> ring_nf
      have havg_eq : ((2 : ℝ) ^ (-s / 2) + (2 : ℝ) ^ (-3 * s / 4) + (2 : ℝ) ^ (-s)) / 3 =
          ∑ h : Fin 3, (1 / 3 : ℝ) * ∑ u : Word tableA.X 2, P u * (2 : ℝ) ^ (-s * l_h h u) := by
        calc _ = ∑ u, P u * (((2 : ℝ) ^ (-s / 2) + (2 : ℝ) ^ (-3 * s / 4) + (2 : ℝ) ^ (-s)) / 3) :=
              by rw [← Finset.sum_mul, hP.2, one_mul]
          _ = ∑ u, P u * ∑ h : Fin 3, (1 / 3 : ℝ) * (2 : ℝ) ^ (-s * l_h h u) :=
              Finset.sum_congr rfl (fun u _ => by rw [hpt_avg u])
          _ = ∑ h : Fin 3, (1 / 3 : ℝ) * ∑ u, P u * (2 : ℝ) ^ (-s * l_h h u) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun h _ => ?_)
              refine Finset.sum_congr rfl (fun u _ => by ring)
      have havg_ge : ((2 : ℝ) ^ (-s / 2) + (2 : ℝ) ^ (-3 * s / 4) + (2 : ℝ) ^ (-s)) / 3 ≤
          ∑ h : Fin 3, (1 / 3 : ℝ) * ∑ u : Word tableA.X 2, P u * (2 : ℝ) ^ (-s * l_h h u) :=
        havg_eq.le
      have hex_h : ∃ h : Fin 3,
          ((2 : ℝ) ^ (-s / 2) + (2 : ℝ) ^ (-3 * s / 4) + (2 : ℝ) ^ (-s)) / 3 ≤
          ∑ u : Word tableA.X 2, P u * (2 : ℝ) ^ (-s * l_h h u) := by
        by_contra hnone
        push Not at hnone
        have hlt_sum : ∑ h : Fin 3, (1 / 3 : ℝ) *
              ∑ u : Word tableA.X 2, P u * (2 : ℝ) ^ (-s * l_h h u) <
            ((2 : ℝ) ^ (-s / 2) + (2 : ℝ) ^ (-3 * s / 4) + (2 : ℝ) ^ (-s)) / 3 := by
          calc _ < ∑ _h : Fin 3, (1 / 3 : ℝ) *
                (((2 : ℝ) ^ (-s / 2) + (2 : ℝ) ^ (-3 * s / 4) + (2 : ℝ) ^ (-s)) / 3) := by
                refine Finset.sum_lt_sum (fun h _ =>
                  mul_le_mul_of_nonneg_left (hnone h).le (by norm_num))
                  ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left (hnone 0) (by norm_num)⟩
            _ = _ := by rw [Fin.sum_univ_three]; ring
        linarith
      obtain ⟨h, hh⟩ := hex_h
      exact le_trans hh (le_csSup hbdd ⟨l_h h, tableA_two_pos_upperVector h, rfl⟩)
    have hR2_sup : R_b tableA 2 D ≤ log2 3 - shannonEntropy q15 := by
      refine csSup_le (R_b_set_nonempty tableA 2 D) ?_
      rintro v ⟨s, hs, rfl⟩
      let Z : ℝ := (2 : ℝ) ^ (-s / 2) + (2 : ℝ) ^ (-3 * s / 4) + (2 : ℝ) ^ (-s)
      have hZ_pos : 0 < Z := by positivity
      have hV2 := hV2_lb hs
      have hlogV := log2_le_log2 (div_pos hZ_pos (by norm_num)) hV2
      rw [log2_div_sub hZ_pos (by norm_num)] at hlogV
      let ps : Fin 3 → ℝ := fun k =>
        if k.1 = 0 then (2 : ℝ) ^ (-s / 2) / Z
        else if k.1 = 1 then (2 : ℝ) ^ (-3 * s / 4) / Z
        else (2 : ℝ) ^ (-s) / Z
      have hps : IsProbDist ps := by
        refine ⟨fun k => by fin_cases k <;> dsimp [ps] <;> positivity, ?_⟩
        rw [Fin.sum_univ_three]; dsimp [ps]; field [hZ_pos.ne']
      have hq15 : IsProbDist q15 := by
        refine ⟨fun k => by fin_cases k <;> dsimp [q15] <;> norm_num, ?_⟩
        rw [Fin.sum_univ_three]; dsimp [q15]; norm_num
      have hps_pos : ∀ k : Fin 3, 0 < ps k := fun k => by
        fin_cases k <;> dsimp [ps] <;> positivity
      have hkl := klDiv_nonneg hq15 hps (fun k _ => hps_pos k)
      have hkl_eq : klDiv q15 ps = -shannonEntropy q15 + log2 Z + s * (7 / 12) := by
        unfold klDiv shannonEntropy
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        have hq0 : q15 0 = 11 / 15 := rfl
        have hq1 : q15 1 = 3 / 15 := rfl
        have hq2 : q15 2 = 1 / 15 := rfl
        have hp0 : ps 0 = (2 : ℝ) ^ (-s / 2) / Z := rfl
        have hp1 : ps 1 = (2 : ℝ) ^ (-3 * s / 4) / Z := rfl
        have hp2 : ps 2 = (2 : ℝ) ^ (-s) / Z := rfl
        rw [hq0, hq1, hq2, hp0, hp1, hp2]
        simp only [show (11 / 15 : ℝ) ≠ 0 by norm_num, show (3 / 15 : ℝ) ≠ 0 by norm_num,
          show (1 / 15 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
        have hd0 : (11 / 15 : ℝ) / ((2 : ℝ) ^ (-s / 2) / Z) =
            (11 / 15 : ℝ) * Z / (2 : ℝ) ^ (-s / 2) := by field_simp [hZ_pos.ne']
        have hd1 : (3 / 15 : ℝ) / ((2 : ℝ) ^ (-3 * s / 4) / Z) =
            (3 / 15 : ℝ) * Z / (2 : ℝ) ^ (-3 * s / 4) := by field_simp [hZ_pos.ne']
        have hd2 : (1 / 15 : ℝ) / ((2 : ℝ) ^ (-s) / Z) =
            (1 / 15 : ℝ) * Z / (2 : ℝ) ^ (-s) := by field_simp [hZ_pos.ne']
        rw [hd0, hd1, hd2,
          log2_div_sub (mul_pos (by norm_num) hZ_pos) (Real.rpow_pos_of_pos (by norm_num) _),
          log2_div_sub (mul_pos (by norm_num) hZ_pos) (Real.rpow_pos_of_pos (by norm_num) _),
          log2_div_sub (mul_pos (by norm_num) hZ_pos) (Real.rpow_pos_of_pos (by norm_num) _),
          log2_mul_add (by norm_num) hZ_pos, log2_mul_add (by norm_num) hZ_pos,
          log2_mul_add (by norm_num) hZ_pos, log2_two_rpow, log2_two_rpow, log2_two_rpow]
        ring
      change -log2 (V_b tableA 2 s) - s * 2 * (D : ℝ) ≤ log2 3 - shannonEntropy q15
      have hD_eq : (D : ℝ) = 7 / 24 := by norm_num [D]
      rw [hD_eq]
      linarith
    linarith
  have hEnt_lt : (log2 3 - shannonEntropy q15) / 2 < log2 (149 / 100 : ℝ) / 2 := by
    have h15_lhs : 15 * (log2 3 - shannonEntropy q15) =
        log2 ((100 ^ 15 * 3 ^ 15 * 11 ^ 11 * 3 ^ 3 : ℝ) / (100 ^ 15 * 15 ^ 15 : ℝ)) := by
      unfold shannonEntropy
      rw [Fin.sum_univ_three]
      have hq0 : q15 0 = 11 / 15 := rfl
      have hq1 : q15 1 = 3 / 15 := rfl
      have hq2 : q15 2 = 1 / 15 := rfl
      rw [hq0, hq1, hq2]
      simp only [show (11 / 15 : ℝ) ≠ 0 by norm_num, show (3 / 15 : ℝ) ≠ 0 by norm_num,
        show (1 / 15 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
      conv_lhs =>
        rw [log2_div_sub (by norm_num) (by norm_num),
          log2_div_sub (by norm_num) (by norm_num),
          log2_div_sub (by norm_num) (by norm_num)]
      conv_rhs =>
        rw [log2_div_sub (by positivity) (by positivity),
          log2_mul_add (by positivity) (by positivity),
          log2_mul_add (by positivity) (by positivity),
          log2_mul_add (by positivity) (by positivity),
          log2_mul_add (by positivity) (by positivity)]
        simp only [log2_pow_eq (by norm_num : (0 : ℝ) < 100),
          log2_pow_eq (by norm_num : (0 : ℝ) < 3),
          log2_pow_eq (by norm_num : (0 : ℝ) < 11),
          log2_pow_eq (by norm_num : (0 : ℝ) < 15)]
      simp only [log2_one]
      ring
    have h15_rhs : 15 * log2 (149 / 100 : ℝ) =
        log2 ((149 ^ 15 * 15 ^ 15 : ℝ) / (100 ^ 15 * 15 ^ 15 : ℝ)) := by
      conv_lhs => rw [log2_div_sub (by norm_num) (by norm_num)]
      conv_rhs =>
        rw [log2_div_sub (by positivity) (by positivity),
          log2_mul_add (by positivity) (by positivity),
          log2_mul_add (by positivity) (by positivity)]
        simp only [log2_pow_eq (by norm_num : (0 : ℝ) < 149),
          log2_pow_eq (by norm_num : (0 : ℝ) < 15),
          log2_pow_eq (by norm_num : (0 : ℝ) < 100)]
      ring
    have hsepR : (100 ^ 15 * 3 ^ 15 * 11 ^ 11 * 3 ^ 3 : ℝ) < (149 ^ 15 * 15 ^ 15 : ℝ) := by
      exact_mod_cast witnessA_int15_sep
    have hlog_lt : log2 ((100 ^ 15 * 3 ^ 15 * 11 ^ 11 * 3 ^ 3 : ℝ) / (100 ^ 15 * 15 ^ 15 : ℝ)) <
        log2 ((149 ^ 15 * 15 ^ 15 : ℝ) / (100 ^ 15 * 15 ^ 15 : ℝ)) := by
      unfold log2
      refine div_lt_div_of_pos_right (Real.log_lt_log (by positivity) ?_) log_two_pos
      exact div_lt_div_of_pos_right hsepR (by positivity)
    linarith
  have hKC_bound : ∀ (z : ℝ) (_hz1 : 1 ≤ z),
      0 < 3 - z - z⁻¹ ^ 2 → z⁻¹ ≤ (3 - z - z⁻¹ ^ 2) ^ 2 →
      z ^ 4 / 2 + 3 * z⁻¹ ^ 8 / 2 + z⁻¹ ^ 2 ≤ 3 →
      ∀ n : ℕ+, z ^ ((n.1 : ℝ) / 2) ≤ (K_C tableA n D hD0 : ℝ) := by
    intro z hz1 hbr1 hbr1_sq hbr2 n
    have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz1
    let P_unif : Fin tableA.X → ℝ := fun _ => 1 / 6
    have hPu : IsProbDist P_unif := ⟨fun _ => by norm_num, by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      dsimp [tableA, P_unif]; norm_num⟩
    let s : ℝ := 12 * log2 z
    have hs_nn : 0 ≤ s := mul_nonneg (by norm_num) (log2_nonneg hz1)
    have hM1 := tableA_causal_exp_bound z hz1 hbr1 hbr1_sq hbr2
    let e1 : Word tableA.X 1 ≃ Fin tableA.X :=
      { toFun := fun u => u 0
        invFun := fun x _ => x
        left_inv := fun u => by ext r; rw [Subsingleton.elim r 0]
        right_inv := fun _ => rfl }
    have hkc := causal_cover_size_lower_of_exp tableA P_unif hPu s hs_nn (z ^ (-4 : ℝ))
      (Real.rpow_pos_of_pos hz_pos _) (fun l hl => by
        have hM := hM1 (fun u => l (u 0)) hl
        have hsum_eq : ∑ x : Fin tableA.X, P_unif x * (2 : ℝ) ^ (-s * l x) =
            ∑ x : Word tableA.X 1, (1 / 6 : ℝ) * (2 : ℝ) ^ (-(12 * log2 z) * l (x 0)) := by
          rw [← Equiv.sum_comp e1.symm]
          rfl
        rw [hsum_eq]
        exact hM) n D hD0
    have hpow_eq : (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) / (z ^ (-4 : ℝ)) ^ n.1 =
        z ^ ((n.1 : ℝ) / 2) := by
      have h1 : (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) = z ^ (-(7 / 2 : ℝ) * (n.1 : ℝ)) := by
        have hD_eq : (D : ℝ) = 7 / 24 := by norm_num [D]
        rw [hD_eq]
        rw [show -s * (n.1 : ℝ) * (7 / 24 : ℝ) = log2 z * (-(7 / 2 : ℝ) * (n.1 : ℝ)) by
          dsimp [s]; ring]
        rw [Real.rpow_mul (by norm_num), two_rpow_log2_eq hz_pos]
      have h2 : (z ^ (-4 : ℝ)) ^ n.1 = z ^ (-4 * (n.1 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
      rw [h1, h2, ← Real.rpow_sub hz_pos]
      congr 1; ring
    have hle : (2 : ℝ) ^ (-s * (n.1 : ℝ) * (D : ℝ)) / (z ^ (-4 : ℝ)) ^ n.1 ≤
        (K_C tableA n D hD0 : ℝ) :=
      (div_le_iff₀ (pow_pos (Real.rpow_pos_of_pos hz_pos _) n.1)).mpr hkc
    rwa [hpow_eq] at hle
  have hRC_ge : log2 (149 / 100 : ℝ) / 2 ≤ R_C tableA D hD0 := by
    refine le_ciInf (fun n => ?_)
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.mpr n.2
    have hkc := hKC_bound (149 / 100 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n
    have hlog := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hkc
    rw [log2_rpow_eq (by norm_num)] at hlog
    rw [le_div_iff₀ hn_pos]
    linarith
  have hKC480_ge : (747 / 500 : ℝ) ^ 240 ≤ (K_C tableA 480 D hD0 : ℝ) := by
    have h := hKC_bound (747 / 500 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 480
    have h480_nat : ((480 : ℕ+) : ℕ) = 480 := rfl
    have h480 : (((480 : ℕ+) : ℕ) : ℝ) = 480 := by rw [h480_nat]; norm_num
    have hdiv : (480 : ℝ) / 2 = (240 : ℕ) := by norm_num
    erw [h480] at h
    rw [hdiv, Real.rpow_natCast] at h
    exact h
  have hKJ480_lt : K_J tableA 480 D hD0 < 2 ^ 139 :=
    witnessA_KJ480_lt_of_V witnessA_V240 rfl witnessA_V240_pos
      (by rw [witnessA_V240_eq_poly]; exact witnessA_poly240_lt_250)
      (by rw [witnessA_V240_eq_poly]; linarith [witnessA_poly240_cov_139]) hD0
  have hsep480 : (2 ^ 139 : ℝ) < (747 / 500 : ℝ) ^ 240 := by
    have hq : ((2 ^ 139 * 500 ^ 240 : ℕ) : ℝ) < (747 ^ 240 : ℕ) := by
      exact_mod_cast witnessA_2_139_lt_747_240
    have hq' : (2 : ℝ) ^ 139 * (500 : ℝ) ^ 240 < (747 : ℝ) ^ 240 := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hq
    have h500 : (0 : ℝ) < 500 ^ 240 := by positivity
    rw [div_pow, lt_div_iff₀ h500]
    exact hq'
  exact ⟨hRJ_le_R2, hR2_le, hEnt_lt, hRC_ge, hKJ480_lt, hsep480, hKC480_ge⟩

end WitnessA

private lemma const_two_upperVector (T : LossTable) :
    IsUpperVector T 2 (fun _ => (2 : ℝ)) := by
  have h := const_upperVector T 2
  have h2 : ((2 : ℕ+).1 : ℝ) = 2 := by rw [pnat_two_val, Nat.cast_two]
  simpa only [h2] using h

private lemma V_b_rpow_le (T : LossTable) {b : ℕ+} {sp s : ℝ}
    (hsp_pos : 0 < sp) (hs_ge : sp ≤ s) :
    V_b T b sp ^ (s / sp) ≤ V_b T b s := by
  have hr1 : 1 ≤ s / sp := (one_le_div hsp_pos).mpr hs_ge
  have hs_pos : 0 < s := lt_of_lt_of_le hsp_pos hs_ge
  have hs_nn : 0 ≤ s := hs_pos.le
  have hconst : IsUpperVector T b (fun _ => (b.1 : ℝ)) := const_upperVector T b
  refine le_csInf (ch03_outer_Vb_nonempty T b s) ?_
  rintro _ ⟨P, hP, rfl⟩
  have hbdd_s : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
    refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
    calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_nn) (hl.1 u)))
            (hP.1 u))
      _ = 1 := by simpa using hP.2
  have hbdd_sp : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ u, P u * (2 : ℝ) ^ (-sp * l u) } := by
    refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
    calc ∑ u, P u * (2 : ℝ) ^ (-sp * l u) ≤ ∑ u, P u * 1 :=
          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsp_pos.le) (hl.1 u)))
            (hP.1 u))
      _ = 1 := by simpa using hP.2
  have hV_sp_le_sup : V_b T b sp ≤ sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
      IsUpperVector T b l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-sp * l u) } :=
    csInf_le ⟨0, fun v ⟨P', hP', hv⟩ => hv ▸ le_trans (Finset.sum_nonneg (fun u _ =>
      mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))
      (le_csSup ⟨1, by
        rintro w ⟨l, hl, rfl⟩
        calc ∑ u, P' u * (2 : ℝ) ^ (-sp * l u) ≤ ∑ u, P' u * 1 :=
              Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsp_pos.le) (hl.1 u)))
                (hP'.1 u))
          _ = 1 := by simpa using hP'.2⟩
        ⟨fun _ => (b.1 : ℝ), hconst, rfl⟩)⟩ ⟨P, hP, rfl⟩
  have hsup_le : sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ u, P u * (2 : ℝ) ^ (-sp * l u) } ^ (s / sp) ≤
      sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
    have hconv_r := convexOn_rpow hr1
    have hsup_r : ∀ l : Word T.X b.1 → ℝ, IsUpperVector T b l →
        (∑ u, P u * (2 : ℝ) ^ (-sp * l u)) ^ (s / sp) ≤
        sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
          w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
      intro l hl
      have hj := hconv_r.map_sum_le (t := Finset.univ) (w := P)
        (p := fun u => (2 : ℝ) ^ (-sp * l u)) (fun u _ => hP.1 u) hP.2
        (fun u _ => Real.rpow_nonneg (by norm_num) _)
      simp only [smul_eq_mul] at hj
      have hrpow_eq : (∑ u, P u * ((2 : ℝ) ^ (-sp * l u)) ^ (s / sp)) =
          ∑ u, P u * (2 : ℝ) ^ (-s * l u) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [← Real.rpow_mul (by norm_num)]
        congr 2; field_simp [hsp_pos.ne']
      rw [hrpow_eq] at hj
      exact le_trans hj (le_csSup hbdd_s ⟨l, hl, rfl⟩)
    let S_s := sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) }
    have hS_s_nn : 0 ≤ S_s := le_trans (Finset.sum_nonneg (fun u _ =>
      mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)))
      (le_csSup hbdd_s ⟨fun _ => (b.1 : ℝ), hconst, rfl⟩)
    have hinv_r : sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u, P u * (2 : ℝ) ^ (-sp * l u) } ≤ S_s ^ (sp / s) := by
      refine csSup_le (ch03_inner_Vb_nonempty T b sp P) ?_
      rintro _ ⟨l, hl, rfl⟩
      have h1 := hsup_r l hl
      have he : (∑ u, P u * (2 : ℝ) ^ (-sp * l u)) =
          ((∑ u, P u * (2 : ℝ) ^ (-sp * l u)) ^ (s / sp)) ^ (sp / s) := by
        rw [← Real.rpow_mul (Finset.sum_nonneg (fun u _ =>
          mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)))]
        have hmul : s / sp * (sp / s) = 1 := by field_simp [hsp_pos.ne', hs_pos.ne']
        rw [hmul, Real.rpow_one]
      rw [he]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg (fun u _ =>
        mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _))) _) h1
        (div_pos hsp_pos hs_pos).le
    have h2 := Real.rpow_le_rpow (le_trans (Finset.sum_nonneg (fun u _ =>
      mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)))
      (le_csSup hbdd_sp ⟨fun _ => (b.1 : ℝ), hconst, rfl⟩)) hinv_r
      (div_pos hs_pos hsp_pos).le
    have heq_Ss : (S_s ^ (sp / s)) ^ (s / sp) = S_s := by
      rw [← Real.rpow_mul hS_s_nn]
      have hmul : sp / s * (s / sp) = 1 := by field_simp [hsp_pos.ne', hs_pos.ne']
      rw [hmul, Real.rpow_one]
    rwa [heq_Ss] at h2
  exact le_trans (Real.rpow_le_rpow (V_b_pos T b hsp_pos.le).le hV_sp_le_sup
    (div_pos hs_pos hsp_pos).le) hsup_le



/-! ## Section 7: `3 × 4 × 2` Minimal-Action Witness (`H = 10^50`, `d = 3749/500`, §11.3) -/

section Witness3x4x2

def H342 : ℕ := 10 ^ 50

def d342 : ℚ := 3749 / 500

def D342 : ℚ := d342 / H342

def rawLoss342 (x q a : ℕ) : ℕ :=
  if q = 0 then
    if x = 0 then (if a = 0 then 48 else 0)
    else if x = 1 then (if a = 0 then 0 else 8)
    else 0
  else if q = 1 then
    if x = 1 then (if a = 0 then 15 else 0)
    else if x = 2 then (if a = 0 then 0 else 15)
    else 0
  else if q = 2 then
    if x = 0 then (if a = 0 then 6 else 0)
    else (if a = 0 then 0 else H342)
  else
    if x = 0 then (if a = 0 then 0 else H342)
    else (if a = 0 then 6 else 0)

/-- The `3 × 4 × 2` minimal-action loss table normalized by `H = 10^50` (§11.3). -/
def table342 : LossTable where
  X := 3
  Q := 4
  A := 2
  hX := by decide
  hQ := by decide
  hA := by decide
  c x q a := (rawLoss342 x.1 q.1 a.1 : ℚ) / H342
  h_bounds x q a := by
    have hH : 48 ≤ H342 := by norm_num [H342]
    have hH_pos : (0 : ℚ) < H342 := by norm_num [H342]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hH_pos]
    have hleH : rawLoss342 x.1 q.1 a.1 ≤ H342 := by
      dsimp [rawLoss342]
      split_ifs <;> first | exact le_rfl | exact le_trans (by decide) hH
    exact_mod_cast hleH
  h_row_min x q := by
    fin_cases x <;> fin_cases q
    · exact ⟨1, by simp [rawLoss342]⟩
    · exact ⟨0, by simp [rawLoss342]⟩
    · exact ⟨1, by simp [rawLoss342]⟩
    · exact ⟨0, by simp [rawLoss342]⟩
    · exact ⟨0, by simp [rawLoss342]⟩
    · exact ⟨1, by simp [rawLoss342]⟩
    · exact ⟨0, by simp [rawLoss342]⟩
    · exact ⟨1, by simp [rawLoss342]⟩
    · exact ⟨0, by simp [rawLoss342]⟩
    · exact ⟨0, by simp [rawLoss342]⟩
    · exact ⟨0, by simp [rawLoss342]⟩
    · exact ⟨1, by simp [rawLoss342]⟩

private lemma table342_one_letter_strategy (pE pF : ℚ) (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1)
    (hpF0 : 0 ≤ pF) (hpF1 : pF ≤ 1) :
    let l : Fin 3 → ℝ := fun x =>
      if x.1 = 0 then (max (48 * pE) 6 : ℝ) / H342
      else if x.1 = 1 then (max (8 * (1 - pE)) (max (15 * pF) 6) : ℝ) / H342
      else (max (15 * (1 - pF)) 6 : ℝ) / H342
    IsUpperVector table342 1 (fun u : Word table342.X 1 => l (u 0)) := by
  intro l
  refine (isUpperVector_one_iff table342 (fun x : Fin table342.X => l x)).mpr ?_
  change (∀ x : Fin 3, 0 ≤ l x ∧ l x ≤ 1) ∧
    ∀ p : Fin 3 → ℝ, IsProbDist p → g table342 p ≤ ∑ x : Fin 3, p x * l x
  have hH : (48 : ℝ) ≤ H342 := by norm_num [H342]
  have hH_pos : (0 : ℝ) < H342 := Nat.cast_pos.mpr (by unfold H342; positivity)
  have hpE0R : (0 : ℝ) ≤ pE := by exact_mod_cast hpE0
  have hpE1R : (pE : ℝ) ≤ 1 := by exact_mod_cast hpE1
  have hpF0R : (0 : ℝ) ≤ pF := by exact_mod_cast hpF0
  have hpF1R : (pF : ℝ) ≤ 1 := by exact_mod_cast hpF1
  refine ⟨fun x => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · fin_cases x <;> dsimp [l] <;> positivity
  · fin_cases x <;> dsimp [l] <;> rw [div_le_one hH_pos] <;>
      simp only [max_le_iff] <;> constructor <;>
      first
      | nlinarith [hpE0R, hpE1R, hpF0R, hpF1R, hH]
      | (constructor <;> nlinarith [hpE0R, hpE1R, hpF0R, hpF1R, hH])
  · refine Finset.sup'_le (fin_univ_nonempty table342.hQ) _ (fun q _ => ?_)
    fin_cases q
    · calc h_q table342 p ⟨0, by decide⟩
          ≤ pE * ∑ x, p x * (table342.c x ⟨0, by decide⟩ ⟨0, by decide⟩ : ℝ) +
              (1 - pE) * ∑ x, p x * (table342.c x ⟨0, by decide⟩ ⟨1, by decide⟩ : ℝ) := by
            have h0 : h_q table342 p ⟨0, by decide⟩ ≤
                ∑ x, p x * (table342.c x ⟨0, by decide⟩ ⟨0, by decide⟩ : ℝ) :=
              Finset.inf'_le _ (Finset.mem_univ _)
            have h1 : h_q table342 p ⟨0, by decide⟩ ≤
                ∑ x, p x * (table342.c x ⟨0, by decide⟩ ⟨1, by decide⟩ : ℝ) :=
              Finset.inf'_le _ (Finset.mem_univ _)
            have hm0 := mul_le_mul_of_nonneg_left h0 hpE0R
            have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hpE1R)
            exact le_trans (le_of_eq (by ring)) (add_le_add hm0 hm1)
        _ = p 0 * ((48 * (pE : ℝ)) / H342) + p 1 * ((8 * (1 - (pE : ℝ))) / H342) := by
            rw [Fin.sum_univ_three, Fin.sum_univ_three]
            simp [table342, rawLoss342]; ring
        _ ≤ ∑ x : Fin 3, p x * l x := by
            rw [Fin.sum_univ_three]
            have h0 : (48 * (pE : ℝ)) / H342 ≤ l 0 :=
              div_le_div_of_nonneg_right (le_max_left _ _) hH_pos.le
            have h1 : (8 * (1 - (pE : ℝ))) / H342 ≤ l 1 :=
              div_le_div_of_nonneg_right (le_max_left _ _) hH_pos.le
            have h2 : 0 ≤ p 2 * l 2 := by
              apply mul_nonneg (hp.1 2); dsimp [l]; positivity
            nlinarith [hp.1 0, hp.1 1]
    · calc h_q table342 p ⟨1, by decide⟩
          ≤ pF * ∑ x, p x * (table342.c x ⟨1, by decide⟩ ⟨0, by decide⟩ : ℝ) +
              (1 - pF) * ∑ x, p x * (table342.c x ⟨1, by decide⟩ ⟨1, by decide⟩ : ℝ) := by
            have h0 : h_q table342 p ⟨1, by decide⟩ ≤
                ∑ x, p x * (table342.c x ⟨1, by decide⟩ ⟨0, by decide⟩ : ℝ) :=
              Finset.inf'_le _ (Finset.mem_univ _)
            have h1 : h_q table342 p ⟨1, by decide⟩ ≤
                ∑ x, p x * (table342.c x ⟨1, by decide⟩ ⟨1, by decide⟩ : ℝ) :=
              Finset.inf'_le _ (Finset.mem_univ _)
            have hm0 := mul_le_mul_of_nonneg_left h0 hpF0R
            have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hpF1R)
            exact le_trans (le_of_eq (by ring)) (add_le_add hm0 hm1)
        _ = p 1 * ((15 * (pF : ℝ)) / H342) + p 2 * ((15 * (1 - (pF : ℝ))) / H342) := by
            rw [Fin.sum_univ_three, Fin.sum_univ_three]
            simp [table342, rawLoss342]; ring
        _ ≤ ∑ x : Fin 3, p x * l x := by
            rw [Fin.sum_univ_three]
            have h0 : 0 ≤ p 0 * l 0 := by
              apply mul_nonneg (hp.1 0); dsimp [l]; positivity
            have h1 : (15 * (pF : ℝ)) / H342 ≤ l 1 :=
              div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hH_pos.le
            have h2 : (15 * (1 - (pF : ℝ))) / H342 ≤ l 2 :=
              div_le_div_of_nonneg_right (le_max_left _ _) hH_pos.le
            nlinarith [hp.1 1, hp.1 2]
    · calc h_q table342 p ⟨2, by decide⟩
          ≤ ∑ x : Fin 3, p x * (table342.c x ⟨2, by decide⟩ ⟨0, by decide⟩ : ℝ) :=
            Finset.inf'_le _ (Finset.mem_univ (⟨0, by decide⟩ : Fin table342.A))
        _ = p 0 * (6 / H342) := by
            rw [Fin.sum_univ_three]; simp [table342, rawLoss342]
        _ ≤ ∑ x : Fin 3, p x * l x := by
            rw [Fin.sum_univ_three]
            have h0 : (6 : ℝ) / H342 ≤ l 0 :=
              div_le_div_of_nonneg_right (le_max_right _ _) hH_pos.le
            have h1 : 0 ≤ p 1 * l 1 := mul_nonneg (hp.1 1) (by dsimp [l]; positivity)
            have h2 : 0 ≤ p 2 * l 2 := mul_nonneg (hp.1 2) (by dsimp [l]; positivity)
            nlinarith [hp.1 0]
    · calc h_q table342 p ⟨3, by decide⟩
          ≤ ∑ x : Fin 3, p x * (table342.c x ⟨3, by decide⟩ ⟨0, by decide⟩ : ℝ) :=
            Finset.inf'_le _ (Finset.mem_univ (⟨0, by decide⟩ : Fin table342.A))
        _ = p 1 * (6 / H342) + p 2 * (6 / H342) := by
            rw [Fin.sum_univ_three]; simp [table342, rawLoss342]
        _ ≤ ∑ x : Fin 3, p x * l x := by
            rw [Fin.sum_univ_three]
            have h0 : 0 ≤ p 0 * l 0 := mul_nonneg (hp.1 0) (by dsimp [l]; positivity)
            have h1 : (6 : ℝ) / H342 ≤ l 1 :=
              div_le_div_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hH_pos.le
            have h2 : (6 : ℝ) / H342 ≤ l 2 :=
              div_le_div_of_nonneg_right (le_max_right _ _) hH_pos.le
            nlinarith [hp.1 1, hp.1 2]

private def L342Raw : Fin 3 → Fin 3 → ℕ :=
  ![![18, 12, 15], ![12, 18, 15], ![15, 15, 12]]

private def pairedE342 (qoth x : ℕ) : ℕ :=
  if qoth = 2 then (if x = 0 then 12 else if x = 1 then 6 else 0)
  else (if x = 1 then 8 else 0)

private def pairedF342 (qoth x : ℕ) : ℕ :=
  if qoth = 2 then (if x = 1 then 6 else if x = 2 then 9 else 0)
  else (if x = 1 then 9 else if x = 2 then 6 else 0)

private def pairedU342 (x : ℕ) : ℕ := if x = 0 then 6 else 0

private def pairedV342 (x : ℕ) : ℕ := if x = 0 then 0 else 6

private def checkJoint342 : Bool :=
  (List.range 4).all fun q0 =>
    (List.range 4).all fun q1 =>
      (List.range 3).all fun x0 =>
        (List.range 3).all fun x1 =>
          let c0 := if q0 = 0 then pairedE342 q1 x0 else if q0 = 1 then pairedF342 q1 x0
            else if q0 = 2 then pairedU342 x0 else pairedV342 x0
          let c1 := if q1 = 0 then pairedE342 q0 x1 else if q1 = 1 then pairedF342 q0 x1
            else if q1 = 2 then pairedU342 x1 else pairedV342 x1
          decide (c0 + c1 ≤ match x0, x1 with
            | 0, 0 => 18 | 0, 1 => 12 | 0, 2 => 15
            | 1, 0 => 12 | 1, 1 => 18 | 1, 2 => 15
            | 2, 0 => 15 | 2, 1 => 15 | _, _ => 12)

private lemma joint342_ok : checkJoint342 = true := by decide

private lemma table342_joint_upperVector :
    let lL : Word table342.X 2 → ℝ := fun u => (L342Raw (u 0) (u 1) : ℝ) / H342
    IsUpperVector table342 2 lL := by
  intro lL
  have hH_pos : (0 : ℝ) < H342 := Nat.cast_pos.mpr (by unfold H342; positivity)
  let decL : JDecoder table342 2 := fun q pos =>
    let qme := if pos.1 = 0 then q 0 else q 1
    let qoth := if pos.1 = 0 then q 1 else q 0
    if qme.1 = 0 then
      let p : ℝ := if qoth.1 = 2 then 1 / 4 else 0
      ⟨fun a => if a.1 = 0 then p else 1 - p,
        fun a => by fin_cases a <;> dsimp [p] <;> split_ifs <;> norm_num,
        by rw [ch03_sum_fin2 (rfl : table342.A = 2)]; simp⟩
    else if qme.1 = 1 then
      let p : ℝ := if qoth.1 = 2 then 2 / 5 else 3 / 5
      ⟨fun a => if a.1 = 0 then p else 1 - p,
        fun a => by fin_cases a <;> dsimp [p] <;> split_ifs <;> norm_num,
        by rw [ch03_sum_fin2 (rfl : table342.A = 2)]; simp⟩
    else diracSimplex table342.hA ⟨0, by decide⟩
  have hdec1 : ∀ (qme qoth : Fin 4) (x : Fin 3),
      (∑ a : Fin 2, (decL (fun pos => if pos.1 = 0 then qme else qoth) 0).probs a *
        (table342.c x qme a : ℝ)) =
      ((if qme.1 = 0 then pairedE342 qoth.1 x.1
        else if qme.1 = 1 then pairedF342 qoth.1 x.1
        else if qme.1 = 2 then pairedU342 x.1 else pairedV342 x.1 : ℕ) : ℝ) / H342 := by
    intro qme qoth x
    dsimp [decL]
    fin_cases qme <;> fin_cases x <;>
      simp only [Fin.isValue, Fin.sum_univ_two, diracSimplex, table342, rawLoss342,
        pairedE342, pairedF342, pairedU342, pairedV342]
    all_goals
      simp only [Fin.val_eq_zero_iff, Fin.isValue, one_div, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        Nat.cast_ofNat, Rat.cast_div, Rat.cast_natCast, one_ne_zero, Nat.mod_succ,
        CharP.cast_eq_zero, zero_div, Rat.cast_zero, mul_zero, add_zero, zero_ne_one, Nat.cast_ite,
        OfNat.ofNat_ne_one, zero_add]
    all_goals by_cases hq2 : qoth.1 = 2 <;> simp only [hq2, ↓reduceIte] <;>
      (field_simp [hH_pos.ne']; norm_num)
  have hdec2 : ∀ (q : Fin 2 → Fin 4) (u : Word 3 2),
      (∑ pos : Fin 2, ∑ a : Fin 2, (decL q pos).probs a * (table342.c (u pos) (q pos) a : ℝ)) ≤
      lL u := by
    intro q u
    have hok := joint342_ok
    simp only [checkJoint342, List.all_eq_true, List.mem_range] at hok
    have hnat := of_decide_eq_true (hok (q 0).1 (q 0).2 (q 1).1 (q 1).2 (u 0).1 (u 0).2
      (u 1).1 (u 1).2)
    have hp0 : (∑ a : Fin 2, (decL q 0).probs a * (table342.c (u 0) (q 0) a : ℝ)) =
        ((if (q 0).1 = 0 then pairedE342 (q 1).1 (u 0).1
          else if (q 0).1 = 1 then pairedF342 (q 1).1 (u 0).1
          else if (q 0).1 = 2 then pairedU342 (u 0).1 else pairedV342 (u 0).1 : ℕ) : ℝ) / H342 := by
      have hq_eq : (fun pos : Fin 2 => if pos.1 = 0 then q 0 else q 1) = q :=
        funext fun pos => by fin_cases pos <;> rfl
      have h := hdec1 (q 0) (q 1) (u 0)
      erw [hq_eq] at h
      exact h
    have hp1 : (∑ a : Fin 2, (decL q 1).probs a * (table342.c (u 1) (q 1) a : ℝ)) =
        ((if (q 1).1 = 0 then pairedE342 (q 0).1 (u 1).1
          else if (q 1).1 = 1 then pairedF342 (q 0).1 (u 1).1
          else if (q 1).1 = 2 then pairedU342 (u 1).1 else pairedV342 (u 1).1 : ℕ) : ℝ) / H342 := by
      have hdec_eq : decL q 1 = decL (fun pos : Fin 2 => if pos.1 = 0 then q 1 else q 0) 0 := rfl
      rw [hdec_eq]
      exact hdec1 (q 1) (q 0) (u 1)
    have hL_eq : L342Raw (u 0) (u 1) =
        match (u 0).1, (u 1).1 with
        | 0, 0 => 18 | 0, 1 => 12 | 0, 2 => 15
        | 1, 0 => 12 | 1, 1 => 18 | 1, 2 => 15
        | 2, 0 => 15 | 2, 1 => 15 | _, _ => 12 := by
      obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
      obtain ⟨x1, hx1⟩ : ∃ x1 : Fin 3, u 1 = x1 := ⟨u 1, rfl⟩
      rw [hx0, hx1]
      fin_cases x0 <;> fin_cases x1 <;> rfl
    rw [Fin.sum_univ_two, hp0, hp1, ← add_div]
    dsimp [lL]; rw [hL_eq]
    refine div_le_div_of_nonneg_right ?_ hH_pos.le
    exact_mod_cast hnat
  refine ⟨fun u => by dsimp [lL]; positivity, fun u => ?_, fun μ hμ => ?_⟩
  · have h18 : L342Raw (u 0) (u 1) ≤ 18 := by
      obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
      obtain ⟨x1, hx1⟩ : ∃ x1 : Fin 3, u 1 = x1 := ⟨u 1, rfl⟩
      rw [hx0, hx1]
      fin_cases x0 <;> fin_cases x1 <;> decide
    have hH18 : (18 : ℝ) ≤ 2 * H342 := by norm_num [H342]
    dsimp [lL]
    rw [div_le_iff₀ hH_pos]
    have hR : (L342Raw (u 0) (u 1) : ℝ) ≤ 18 := by exact_mod_cast h18
    have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by erw [pnat_two_val, Nat.cast_two]
    rw [h2_eq]
    linarith
  · let m_pos : Fin 2 → Fin table342.X → ℝ := fun pos x =>
      ∑ u : Word table342.X (2 : ℕ+).1, if u pos = x then μ u else 0
    have hqBest_ex : ∀ pos : Fin 2, ∃ q0 : Fin table342.Q,
        g table342 (m_pos pos) = h_q table342 (m_pos pos) q0 := fun pos => by
      obtain ⟨q0, _, hq0⟩ := Finset.univ.exists_mem_eq_sup' (fin_univ_nonempty table342.hQ)
        (fun q => h_q table342 (m_pos pos) q)
      exact ⟨q0, hq0⟩
    choose qBest hqBest using hqBest_ex
    calc ∑ pos : Fin 2, g table342 (m_pos pos)
        = ∑ pos : Fin 2, h_q table342 (m_pos pos) (qBest pos) :=
          Finset.sum_congr rfl (fun pos _ => hqBest pos)
      _ ≤ ∑ pos : Fin 2, ∑ act : Fin table342.A, (decL qBest pos).probs act *
            ∑ x : Fin table342.X, m_pos pos x * (table342.c x (qBest pos) act : ℝ) := by
          refine Finset.sum_le_sum (fun pos _ => ?_)
          calc h_q table342 (m_pos pos) (qBest pos) =
                  ∑ act : Fin table342.A, (decL qBest pos).probs act *
                    h_q table342 (m_pos pos) (qBest pos) := by
                rw [← Finset.sum_mul, (decL qBest pos).sum_one, one_mul]
            _ ≤ _ := Finset.sum_le_sum (fun act _ => mul_le_mul_of_nonneg_left
                (Finset.inf'_le _ (Finset.mem_univ act)) ((decL qBest pos).nonneg act))
      _ = ∑ u : Word table342.X 2, μ u * ∑ pos : Fin 2, ∑ act : Fin table342.A,
            (decL qBest pos).probs act * (table342.c (u pos) (qBest pos) act : ℝ) := by
          have hswap : ∀ pos : Fin 2, ∀ act : Fin table342.A,
              ∑ x : Fin table342.X, m_pos pos x * (table342.c x (qBest pos) act : ℝ) =
              ∑ u : Word table342.X 2, μ u * (table342.c (u pos) (qBest pos) act : ℝ) :=
              fun pos act => by
            calc ∑ x : Fin table342.X, m_pos pos x * (table342.c x (qBest pos) act : ℝ)
                = ∑ x, ∑ u, if u pos = x then μ u * (table342.c x (qBest pos) act : ℝ) else 0 := by
                  refine Finset.sum_congr rfl (fun x _ => ?_)
                  dsimp [m_pos]; rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl (fun u _ => by by_cases h : u pos = x <;> simp [h])
              _ = ∑ u, ∑ x, if u pos = x then μ u * (table342.c x (qBest pos) act : ℝ) else 0 :=
                  Finset.sum_comm
              _ = ∑ u, μ u * (table342.c (u pos) (qBest pos) act : ℝ) :=
                  Finset.sum_congr rfl (fun u _ => by simp)
          have hlhs_eq : ∑ pos : Fin 2, ∑ act : Fin table342.A, (decL qBest pos).probs act *
                ∑ x : Fin table342.X, m_pos pos x * (table342.c x (qBest pos) act : ℝ) =
              ∑ pos : Fin 2, ∑ act : Fin table342.A, ∑ u : Word table342.X 2,
                (decL qBest pos).probs act * (μ u * (table342.c (u pos) (qBest pos) act : ℝ)) := by
            simp_rw [hswap, Finset.mul_sum]
          rw [hlhs_eq]
          rw [Finset.sum_congr rfl (fun pos _ => Finset.sum_comm), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun pos _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun act _ => by ring)
      _ ≤ ∑ u : Word table342.X 2, μ u * lL u := Finset.sum_le_sum (fun u _ =>
          mul_le_mul_of_nonneg_left (hdec2 qBest u) (hμ.1 u))

private noncomputable def w342 (t : ℝ) : Fin 3 → ℝ :=
  let z := t⁻¹
  let S := (t - 1) / (1 + z ^ 3) + t + 1
  ![((t - 1) / (1 + z ^ 3)) / S, t / S, 1 / S]

private noncomputable def theta342 (t : ℝ) : Fin 3 → ℝ :=
  let z := t⁻¹
  let T := 1 + z ^ 3 * (1 + z + z ^ 2) / (1 + z) + (1 + z ^ 4 / (1 + z))
  ![1 / T, (z ^ 3 * (1 + z + z ^ 2) / (1 + z)) / T, (1 + z ^ 4 / (1 + z)) / T]

noncomputable def v342 (t : ℝ) : ℝ :=
  let z := t⁻¹
  let S := (t - 1) / (1 + z ^ 3) + t + 1
  z ^ 6 * (1 - (t / S) * (1 - z ^ 3))

private noncomputable def W342 (z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![z ^ 12, z ^ 6, z ^ 6], ![z ^ 6, z ^ 7, z ^ 9], ![z ^ 9, z ^ 8, z ^ 6]]

private lemma w342_prob {t : ℝ} (ht : 1 ≤ t) : IsProbDist (w342 t) := by
  let z := t⁻¹
  have hz_nn : 0 ≤ z := inv_nonneg.mpr (by linarith)
  have hS_pos : 0 < (t - 1) / (1 + z ^ 3) + t + 1 := by positivity
  refine ⟨fun i => by fin_cases i <;> dsimp [w342] <;> positivity, ?_⟩
  rw [Fin.sum_univ_three]; dsimp [w342]; field [hS_pos.ne']

private lemma theta342_prob {t : ℝ} (ht : 1 ≤ t) : IsProbDist (theta342 t) := by
  let z := t⁻¹
  have hz_nn : 0 ≤ z := inv_nonneg.mpr (by linarith)
  have hT_pos : 0 < 1 + z ^ 3 * (1 + z + z ^ 2) / (1 + z) + (1 + z ^ 4 / (1 + z)) := by positivity
  refine ⟨fun i => by fin_cases i <;> dsimp [theta342] <;> positivity, ?_⟩
  rw [Fin.sum_univ_three]; dsimp [theta342]; field [hT_pos.ne']

private lemma w342_W_eq_v {t : ℝ} (ht : 0 < t) :
    ∀ j : Fin 3, ∑ i : Fin 3, w342 t i * W342 t⁻¹ i j = v342 t := by
  intro j
  have hS_ne : (t - 1) / (1 + t⁻¹ ^ 3) + t + 1 ≠ 0 := by
    have : 0 < (t - 1) / (1 + t⁻¹ ^ 3) + t + 1 := by
      have ht_nn : 0 < t := ht
      have : 0 < 1 + t⁻¹ ^ 3 := by positivity
      have h1 : (t - 1) / (1 + t⁻¹ ^ 3) + t = ((t - 1) + t * (1 + t⁻¹ ^ 3)) / (1 + t⁻¹ ^ 3) := by
        field_simp [this.ne']
      have hnum : 0 < (t - 1) + t * (1 + t⁻¹ ^ 3) := by
        have hinv : t * t⁻¹ ^ 3 = t⁻¹ ^ 2 := by
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
        by_cases ht1 : 1 ≤ t
        · have hpos2 : 0 < t * (1 + t⁻¹ ^ 3) := by positivity
          linarith
        · have ht_lt1 : t < 1 := lt_of_not_ge ht1
          have hinv_gt1 : 1 < t⁻¹ := (one_lt_inv₀ ht).mpr ht_lt1
          have hinv2_gt1 : 1 < t⁻¹ ^ 2 := one_lt_pow₀ hinv_gt1 (by decide)
          linarith
      nlinarith [div_pos hnum this]
    exact this.ne'
  have h1z : 1 + t⁻¹ ^ 3 ≠ 0 := by positivity
  have h1t3_ne : 1 + t ^ 3 ≠ 0 := by positivity
  have hD2_ne : 1 + t + 2 * t ^ 4 ≠ 0 := by positivity
  have hS_eq : (t - 1) / (1 + t⁻¹ ^ 3) + t + 1 = (1 + t + 2 * t ^ 4) / (1 + t ^ 3) := by
    field_simp [ht.ne', h1t3_ne, h1z]; ring
  rw [Fin.sum_univ_three]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals
    dsimp only [w342, W342, v342]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [hS_eq]
    field_simp [ht.ne', h1z, h1t3_ne, hD2_ne]; ring

private lemma W_theta342_eq_v {t : ℝ} (ht : 0 < t) :
    ∀ i : Fin 3, ∑ j : Fin 3, W342 t⁻¹ i j * theta342 t j = v342 t := by
  intro i
  have h1z : 1 + t⁻¹ ≠ 0 := by positivity
  have h1z3 : 1 + t⁻¹ ^ 3 ≠ 0 := by positivity
  have h1t3_ne : 1 + t ^ 3 ≠ 0 := by positivity
  have hD2_ne : 1 + t + 2 * t ^ 4 ≠ 0 := by positivity
  have hS_eq : (t - 1) / (1 + t⁻¹ ^ 3) + t + 1 = (1 + t + 2 * t ^ 4) / (1 + t ^ 3) := by
    field_simp [ht.ne', h1t3_ne, h1z3]; ring
  have hT_ne : 1 + t⁻¹ ^ 3 * (1 + t⁻¹ + t⁻¹ ^ 2) / (1 + t⁻¹) + (1 + t⁻¹ ^ 4 / (1 + t⁻¹)) ≠ 0 := by
    positivity
  rw [Fin.sum_univ_three]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals
    dsimp only [W342, theta342, v342]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [hS_eq]
    field_simp [ht.ne', h1z, h1z3, h1t3_ne, hD2_ne, hT_ne]; ring

private lemma one_sub_pow_le_mul {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (n : ℕ) :
    1 - z ^ n ≤ (n : ℝ) * (1 - z) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow1 : z ^ k ≤ 1 := pow_le_one₀ hz0 hz1
    have h1 : 1 - z ^ (k + 1) = (1 - z ^ k) + z ^ k * (1 - z) := by rw [pow_succ]; ring
    have h2 : z ^ k * (1 - z) ≤ 1 - z := mul_le_of_le_one_left (sub_nonneg.mpr hz1) hpow1
    rw [h1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

private lemma table342_hv_diff {t : ℝ} (ht_lo : 1 < t) (ht_hi : t ≤ 1003 / 1000)
    (h1000 : 250 * (t - 1) ≤ 1 - (t⁻¹) ^ 1000) :
    w342 t 0 * (t⁻¹) ^ 1006 + w342 t 1 + w342 t 2 * (t⁻¹) ^ 15 ≤ v342 t := by
  have ht_pos : 0 < t := by linarith only [ht_lo]
  let z : ℝ := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_lt1 : z < 1 := inv_lt_one_of_one_lt₀ ht_lo
  let S := (t - 1) / (1 + z ^ 3) + t + 1
  have hS_pos : 0 < S := by positivity
  have hz6_gt : (9 / 10 : ℝ) < z ^ 6 := by
    have hz_ge : (1000 / 1003 : ℝ) ≤ z := by
      dsimp [z]; rw [inv_eq_one_div, le_div_iff₀ ht_pos]; linarith only [ht_hi]
    have h := pow_le_pow_left₀ (by norm_num) hz_ge 6
    linarith only [h, (by norm_num : (9 / 10 : ℝ) < (1000 / 1003 : ℝ) ^ 6)]
  have hz_t : 1 - z ≤ t - 1 := by
    dsimp [z]
    rw [← sub_nonneg, show (t - 1) - (1 - t⁻¹) = (t - 1) ^ 2 / t by
      field_simp [ht_pos.ne']]
    exact div_nonneg (sq_nonneg _) ht_pos.le
  have h1z9 : 1 - z ^ 9 ≤ 9 * (t - 1) := by
    have h1 := one_sub_pow_le_mul hz_pos.le hz_lt1.le 9
    rw [Nat.cast_ofNat] at h1
    linarith only [h1, hz_t]
  have htz6 : t - z ^ 6 ≤ 7 * (t - 1) := by
    have h1z6 := one_sub_pow_le_mul hz_pos.le hz_lt1.le 6
    rw [Nat.cast_ofNat] at h1z6
    linarith only [h1z6, hz_t]
  have hupper : (1 - z ^ 9) * (t - z ^ 6) ≤ 63 * (t - 1) ^ 2 := by
    have h01 : 0 ≤ 1 - z ^ 9 := sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)
    have h02 : 0 ≤ t - z ^ 6 := by
      have hz6 : z ^ 6 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
      nlinarith only [hz6, ht_lo]
    nlinarith only [h1z9, htz6, h01, h02]
  have hlower : 63 * (t - 1) ^ 2 ≤ ((t - 1) / (1 + z ^ 3)) * z ^ 6 * (1 - z ^ 1000) := by
    have h1z3 : 1 / 2 ≤ 1 / (1 + z ^ 3) :=
      one_div_le_one_div_of_le (by positivity)
        (by have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le; linarith only [hz3])
    have hprod : (t - 1) * (1 / 2) * (9 / 10) * (250 * (t - 1)) ≤
        ((t - 1) / (1 + z ^ 3)) * z ^ 6 * (1 - z ^ 1000) := by
      have h1 : (t - 1) * (1 / 2) ≤ (t - 1) / (1 + z ^ 3) := by
        rw [div_eq_mul_inv (t - 1) (1 + z ^ 3), ← one_div (1 + z ^ 3)]
        exact mul_le_mul_of_nonneg_left h1z3 (sub_nonneg.mpr ht_lo.le)
      have h2 : (t - 1) * (1 / 2) * (9 / 10) ≤ ((t - 1) / (1 + z ^ 3)) * z ^ 6 :=
        mul_le_mul h1 hz6_gt.le (by norm_num)
          (div_nonneg (sub_nonneg.mpr ht_lo.le) (by positivity))
      exact mul_le_mul h2 h1000 (mul_nonneg (by norm_num) (sub_nonneg.mpr ht_lo.le))
        (by positivity)
    have hcoef : 63 * (t - 1) ^ 2 ≤ (t - 1) * (1 / 2) * (9 / 10) * (250 * (t - 1)) := by
      nlinarith only [sq_nonneg (t - 1)]
    exact le_trans hcoef hprod
  have hdiff_id : S * (v342 t - (w342 t 0 * z ^ 1006 + w342 t 1 + w342 t 2 * z ^ 15)) =
      ((t - 1) / (1 + z ^ 3)) * z ^ 6 * (1 - z ^ 1000) - (1 - z ^ 9) * (t - z ^ 6) := by
    have h1z3_ne : 1 + t⁻¹ ^ 3 ≠ 0 := by positivity
    have h1t3_ne : 1 + t ^ 3 ≠ 0 := by positivity
    have hD2_ne : 1 + t + 2 * t ^ 4 ≠ 0 := by positivity
    have hS_eq : (t - 1) / (1 + t⁻¹ ^ 3) + t + 1 = (1 + t + 2 * t ^ 4) / (1 + t ^ 3) := by
      field_simp [ht_pos.ne', h1t3_ne, h1z3_ne]; ring
    rw [show z ^ 1006 = z ^ 6 * z ^ 1000 by ring, show z ^ 15 = z ^ 6 * z ^ 9 by ring]
    dsimp only [v342, w342, S, z]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [hS_eq]
    generalize t⁻¹ ^ 1000 = z1000
    field_simp [ht_pos.ne', h1z3_ne, h1t3_ne, hD2_ne]; ring
  have h0 : 0 ≤ S * (v342 t - (w342 t 0 * z ^ 1006 + w342 t 1 + w342 t 2 * z ^ 15)) := by
    rw [hdiff_id]; linarith only [hupper, hlower]
  have hle := nonneg_of_mul_nonneg_right h0 hS_pos
  linarith only [hle]

private lemma table342_V1_bounds {t : ℝ} (ht_lo : 1 < t) (ht_hi : t ≤ 1003 / 1000) :
    v342 t ≤ V_b table342 1 ((H342 : ℝ) * log2 t) ∧
    V_b table342 1 ((H342 : ℝ) * log2 t) ≤ v342 t + 6072 / (H342 : ℝ) := by
  have ht_pos : 0 < t := by linarith
  let z : ℝ := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_nn : 0 ≤ z := hz_pos.le
  have hz_lt1 : z < 1 := inv_lt_one_of_one_lt₀ ht_lo
  have hH_pos : (0 : ℝ) < (H342 : ℝ) := Nat.cast_pos.mpr (by unfold H342; positivity)
  let s : ℝ := (H342 : ℝ) * log2 t
  have hs_nn : 0 ≤ s := mul_nonneg hH_pos.le (log2_nonneg ht_lo.le)
  have hpow_z : ∀ x : ℝ, (2 : ℝ) ^ (-s * (x / H342)) = z ^ x := fun x => by
    have heq : -s * (x / H342) = log2 t * (-x) := by dsimp [s]; field [hH_pos.ne']
    rw [heq, Real.rpow_mul (by norm_num), two_rpow_log2_eq ht_pos, Real.rpow_neg ht_pos.le,
      Real.inv_rpow ht_pos.le]
  have hpow_z' : ∀ x : ℝ, (2 : ℝ) ^ (-(s * (x / H342))) = z ^ x := fun x => by
    rw [← neg_mul]; exact hpow_z x
  let lA : Fin 3 → ℝ :=
    fun x => if x.1 = 0 then 12 / H342 else if x.1 = 1 then 6 / H342 else 9 / H342
  let lB : Fin 3 → ℝ :=
    fun x => if x.1 = 0 then 6 / H342 else if x.1 = 1 then 7 / H342 else 8 / H342
  let lC : Fin 3 → ℝ :=
    fun x => if x.1 = 0 then 6 / H342 else if x.1 = 1 then 9 / H342 else 6 / H342
  have hlA : IsUpperVector table342 1 (fun u => lA (u 0)) := by
    convert table342_one_letter_strategy (1 / 4) (2 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) using 1
    ext u
    obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
    rw [hx0]; fin_cases x0 <;> (dsimp [lA]; norm_num)
  have hlB : IsUpperVector table342 1 (fun u => lB (u 0)) := by
    convert table342_one_letter_strategy (1 / 8) (7 / 15) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) using 1
    ext u
    obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
    rw [hx0]; fin_cases x0 <;> (dsimp [lB]; norm_num)
  have hlC : IsUpperVector table342 1 (fun u => lC (u 0)) := by
    convert table342_one_letter_strategy 0 (3 / 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) using 1
    ext u
    obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
    rw [hx0]; fin_cases x0 <;> (dsimp [lC]; norm_num)
  let e1 : Word table342.X 1 ≃ Fin 3 :=
    { toFun := fun u => u 0, invFun := fun x _ => x,
      left_inv := fun u => by ext i; rw [Subsingleton.elim i 0], right_inv := fun _ => rfl }
  have hlb : v342 t ≤ V_b table342 1 s := by
    refine le_csInf (ch03_outer_Vb_nonempty table342 1 s) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hbdd : BddAbove { w : ℝ | ∃ l : Word table342.X 1 → ℝ, IsUpperVector table342 1 l ∧
        w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
      refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
      calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_nn) (hl.1 u)))
              (hP.1 u))
        _ = 1 := by simpa using hP.2
    let lcol : Fin 3 → Word table342.X 1 → ℝ := fun j u =>
      if j.1 = 0 then lA (u 0) else if j.1 = 1 then lB (u 0) else lC (u 0)
    have hlcol_uv : ∀ j, IsUpperVector table342 1 (lcol j) := fun j => by
      fin_cases j <;> [exact hlA; exact hlB; exact hlC]
    have hpt_W : ∀ u : Word table342.X 1,
        (∑ j : Fin 3, theta342 t j * (2 : ℝ) ^ (-s * lcol j u)) = v342 t := by
      intro u
      have hterm : ∀ j : Fin 3, (2 : ℝ) ^ (-s * lcol j u) = W342 z (u 0) j := fun j => by
        obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
        dsimp [lcol]; rw [hx0]
        fin_cases x0 <;> fin_cases j <;> dsimp [lcol, lA, lB, lC, W342]
        all_goals (rw [hpow_z, ← Real.rpow_natCast]; norm_num)
      simp_rw [hterm, mul_comm (theta342 t _)]
      exact W_theta342_eq_v ht_pos (u 0)
    have havg : v342 t = ∑ j : Fin 3, theta342 t j *
        ∑ u : Word table342.X 1, P u * (2 : ℝ) ^ (-s * lcol j u) := by
      calc v342 t = ∑ u, P u * v342 t := by rw [← Finset.sum_mul, hP.2, one_mul]
        _ = ∑ u, P u * ∑ j, theta342 t j * (2 : ℝ) ^ (-s * lcol j u) :=
            Finset.sum_congr rfl (fun u _ => by rw [hpt_W u])
        _ = ∑ j, theta342 t j * ∑ u, P u * (2 : ℝ) ^ (-s * lcol j u) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun u _ => by ring))
    have hth := theta342_prob ht_lo.le
    by_contra hlt; push Not at hlt
    have hall : ∀ j : Fin 3, ∑ u, P u * (2 : ℝ) ^ (-s * lcol j u) < v342 t := fun j =>
      lt_of_le_of_lt (le_csSup hbdd ⟨lcol j, hlcol_uv j, rfl⟩) hlt
    have hsum_lt : ∑ j : Fin 3, theta342 t j * ∑ u, P u * (2 : ℝ) ^ (-s * lcol j u) < v342 t := by
      have hex_pos : ∃ j0, 0 < theta342 t j0 := by
        by_contra h0; push Not at h0
        have : ∑ j, theta342 t j ≤ 0 := Finset.sum_nonpos (fun j _ => h0 j)
        linarith [hth.2]
      obtain ⟨j0, hj0⟩ := hex_pos
      calc _ < ∑ j, theta342 t j * v342 t := Finset.sum_lt_sum (fun j _ =>
              mul_le_mul_of_nonneg_left (hall j).le (hth.1 j))
            ⟨j0, Finset.mem_univ j0, mul_lt_mul_of_pos_left (hall j0) hj0⟩
        _ = v342 t := by rw [← Finset.sum_mul, hth.2, one_mul]
    exact lt_irrefl _ (havg ▸ hsum_lt)
  have hub : V_b table342 1 s ≤ v342 t + 6072 / (H342 : ℝ) := by
    let Pw : Word table342.X 1 → ℝ := fun u => w342 t (u 0)
    have hw := w342_prob ht_lo.le
    have hPw : IsProbDist Pw := ⟨fun u => hw.1 _, by
      have hs_eq : ∑ u : Word table342.X 1, Pw u = ∑ x : Fin 3, w342 t x := by
        rw [← Equiv.sum_comp e1.symm]
        exact Finset.sum_congr rfl (fun x _ => rfl)
      exact hs_eq.trans hw.2⟩
    refine le_trans (csInf_le ⟨0, by
      rintro v ⟨P', hP', rfl⟩
      exact le_trans (Finset.sum_nonneg (fun u _ =>
        mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))
        (le_csSup ⟨1, by
          rintro w ⟨l, hl, rfl⟩
          calc ∑ u, P' u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P' u * 1 :=
                Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                  (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_nn) (hl.1 u))) (hP'.1 u))
            _ = 1 := by simpa using hP'.2⟩
          ⟨fun _ => 1,
            by simpa only [pnat_one_val, Nat.cast_one] using const_upperVector table342 1,
            rfl⟩)⟩ ⟨Pw, hPw, rfl⟩) ?_
    refine csSup_le (ch03_inner_Vb_nonempty table342 1 s Pw) ?_
    rintro _ ⟨l, hl, rfl⟩
    let lr : Fin 3 → ℝ := fun x => (H342 : ℝ) * l (fun _ => x)
    have hlr_nn : ∀ x, 0 ≤ lr x := fun x => mul_nonneg hH_pos.le (hl.1 _)
    have hl_eq : ∀ u : Word table342.X 1, (2 : ℝ) ^ (-s * l u) = z ^ (lr (u 0)) := fun u => by
      have hu : l u = lr (u 0) / H342 := by
        have hu0 : l u = l (e1.symm (u 0)) := congrArg l (e1.symm_apply_apply u).symm
        dsimp [lr, e1]
        rw [hu0]
        exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
      rw [hu, hpow_z]
    erw [← Equiv.sum_comp e1.symm]
    have hsum_rew : (∑ x : Fin 3, Pw (e1.symm x) * (2 : ℝ) ^ (-s * l (e1.symm x))) =
        ∑ x : Fin 3, w342 t x * z ^ (lr x) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hl_eq]; rfl
    rw [hsum_rew]
    have hz_gt_half : (1 / 2 : ℝ) < z := by
      dsimp [z]; rw [inv_eq_one_div, lt_div_iff₀ ht_pos]; linarith
    have hw_S_le3 : (t - 1) / (1 + z ^ 3) + t + 1 ≤ 3 := by
      have h1 : (t - 1) / (1 + z ^ 3) ≤ t - 1 :=
        div_le_self (by linarith) (by linarith [pow_nonneg hz_pos.le 3])
      linarith
    have hw1_ge : (1 / 3 : ℝ) ≤ w342 t 1 := by
      dsimp [w342]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hw2_ge : (1 / 3 : ℝ) ≤ w342 t 2 := by
      dsimp [w342]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hw1_ge_w2 : w342 t 2 ≤ w342 t 1 := by
      dsimp [w342]
      exact div_le_div_of_nonneg_right ht_lo.le (by positivity)
    have hv_ge_z9 : z ^ 9 ≤ v342 t := by
      have hC_eq : ∑ i : Fin 3,
          w342 t i * z ^ (if i.1 = 0 then (6 : ℕ) else if i.1 = 1 then 9 else 6) =
          v342 t := by
        have h1 := w342_W_eq_v ht_pos 2
        rw [Fin.sum_univ_three] at h1 ⊢
        simpa [W342, z] using h1
      rw [← hC_eq]
      calc z ^ 9 = ∑ i : Fin 3, w342 t i * z ^ 9 := by rw [← Finset.sum_mul, hw.2, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by
            fin_cases i <;>
              [exact pow_le_pow_of_le_one hz_nn hz_lt1.le (by decide); exact le_rfl;
               exact pow_le_pow_of_le_one hz_nn hz_lt1.le (by decide)]) (hw.1 i))
    have hpow_z9_lb : 1 - 9 * (t - 1) ≤ z ^ 9 := by
      have h1_sub : 1 - (t - 1) ≤ z := by
        dsimp [z]
        rw [← mul_le_mul_iff_left₀ ht_pos, sub_mul, sub_mul, one_mul, inv_mul_cancel₀ ht_pos.ne']
        nlinarith [sq_nonneg (t - 1)]
      have hbern := one_add_mul_le_pow (by linarith [ht_hi] : (-2 : ℝ) ≤ -(t - 1)) 9
      have h0 : 0 ≤ 1 - (t - 1) := by linarith
      calc 1 - 9 * (t - 1) = 1 + (9 : ℕ) * (-(t - 1)) := by push_cast; ring
        _ ≤ (1 + -(t - 1)) ^ 9 := hbern
        _ = (1 - (t - 1)) ^ 9 := by ring_nf
        _ ≤ z ^ 9 := pow_le_pow_left₀ h0 h1_sub 9
    have h1000 : 250 * (t - 1) ≤ 1 - z ^ 1000 := by
      have ht1000 : 1 + 1000 * (t - 1) ≤ t ^ 1000 := by
        have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t - 1) 1000
        simpa [add_sub_cancel] using h
      have hinv1000 : z ^ 1000 ≤ (1 + 1000 * (t - 1))⁻¹ := by
        dsimp [z]; rw [inv_pow]
        exact inv_anti₀ (by linarith) ht1000
      have h14 : 1 + 1000 * (t - 1) ≤ 4 := by linarith
      have hfrac : 250 * (t - 1) ≤ 1 - (1 + 1000 * (t - 1))⁻¹ := by
        have hpos : 0 < 1 + 1000 * (t - 1) := by linarith
        rw [le_sub_iff_add_le, ← sub_nonneg]
        have heq : 1 - (250 * (t - 1) + (1 + 1000 * (t - 1))⁻¹) =
            (750 - 250000 * (t - 1)) * (t - 1) / (1 + 1000 * (t - 1)) := by
          field_simp [hpos.ne']; ring
        rw [heq]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hpos.le
      linarith
    have hl1_2_tail : (∑ x : Fin 3, w342 t x * z ^ (lr x)) ≤
        if 1006 < lr 1 ∨ 1006 < lr 2 then 1 - (250 / 3) * (t - 1)
        else ∑ x : Fin 3, w342 t x * z ^ (lr x) := by
      split_ifs with hbig
      · have hdz : ∀ x, z ^ (lr x) ≤ 1 := fun x =>
          Real.rpow_le_one (hz_pos.le) hz_lt1.le (hlr_nn x)
        rcases hbig with hb1 | hb2
        · have hz1006 : z ^ (lr 1) ≤ z ^ 1000 := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le
              (by rw [Nat.cast_ofNat]; linarith)
          calc ∑ x : Fin 3, w342 t x * z ^ (lr x)
              = w342 t 0 * z ^ (lr 0) + w342 t 1 * z ^ (lr 1) + w342 t 2 * z ^ (lr 2) := by
                rw [Fin.sum_univ_three]
            _ ≤ w342 t 0 * 1 + w342 t 1 * z ^ 1000 + w342 t 2 * 1 := by
                have h0 := mul_le_mul_of_nonneg_left (hdz 0) (hw.1 0)
                have h1 := mul_le_mul_of_nonneg_left hz1006 (hw.1 1)
                have h2 := mul_le_mul_of_nonneg_left (hdz 2) (hw.1 2)
                linarith
            _ = 1 - w342 t 1 * (1 - z ^ 1000) := by
                have hs := hw.2; rw [Fin.sum_univ_three] at hs; linarith
            _ ≤ 1 - (1 / 3) * (250 * (t - 1)) := by
                have := mul_le_mul hw1_ge h1000 (by linarith) (hw.1 1)
                linarith
            _ = _ := by ring
        · have hz1006 : z ^ (lr 2) ≤ z ^ 1000 := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le
              (by rw [Nat.cast_ofNat]; linarith)
          calc ∑ x : Fin 3, w342 t x * z ^ (lr x)
              = w342 t 0 * z ^ (lr 0) + w342 t 1 * z ^ (lr 1) + w342 t 2 * z ^ (lr 2) := by
                rw [Fin.sum_univ_three]
            _ ≤ w342 t 0 * 1 + w342 t 1 * 1 + w342 t 2 * z ^ 1000 := by
                have h0 := mul_le_mul_of_nonneg_left (hdz 0) (hw.1 0)
                have h1 := mul_le_mul_of_nonneg_left (hdz 1) (hw.1 1)
                have h2 := mul_le_mul_of_nonneg_left hz1006 (hw.1 2)
                linarith
            _ = 1 - w342 t 2 * (1 - z ^ 1000) := by
                have hs := hw.2; rw [Fin.sum_univ_three] at hs; linarith
            _ ≤ 1 - (1 / 3) * (250 * (t - 1)) := by
                have := mul_le_mul hw2_ge h1000 (by linarith) (hw.1 2)
                linarith
            _ = _ := by ring
      · exact le_rfl
    by_cases hbig12 : 1006 < lr 1 ∨ 1006 < lr 2
    · simp only [hbig12, ↓reduceIte] at hl1_2_tail
      linarith [hl1_2_tail, hpow_z9_lb, hv_ge_z9, (by positivity : (0 : ℝ) ≤ 6072 / (H342 : ℝ))]
    · push Not at hbig12
      have hl1 : (∀ x, 0 ≤ l (fun _ => x) ∧ l (fun _ => x) ≤ 1) ∧
          ∀ p : Fin 3 → ℝ, IsProbDist p → g table342 p ≤ ∑ x : Fin 3, p x * l (fun _ => x) :=
        (isUpperVector_one_iff table342 (fun x => l (fun _ => x))).mp (by
          have : Subsingleton (Fin (1 : ℕ+).1) := by rw [pnat_one_val]; infer_instance
          convert hl using 1
          ext u; congr 1; ext r
          exact congrArg Fin.val (congrArg u (Subsingleton.elim _ r)))
      have hedgeE : lr 0 + 6 * lr 1 ≥ 48 := by
        let pE : Fin 3 → ℝ := fun x => if x.1 = 0 then 1 / 7 else if x.1 = 1 then 6 / 7 else 0
        have hpE : IsProbDist pE := ⟨fun x => by fin_cases x <;> norm_num [pE], by
          rw [Fin.sum_univ_three]; norm_num [pE]⟩
        have hgE := hl1.2 pE hpE
        have hq0 : (48 / 7 : ℝ) / H342 ≤ h_q table342 pE ⟨0, by decide⟩ := by
          refine Finset.le_inf' (fin_univ_nonempty table342.hA) _ (fun a _ => ?_)
          rw [ch03_sum_fin3 (rfl : table342.X = 3)]
          fin_cases a
          · suffices (48 / 7 : ℝ) / H342 ≤ 1 / 7 * (48 / H342) by
              simpa [pE, table342, rawLoss342] using this
            exact le_of_eq (by ring)
          · suffices (48 / 7 : ℝ) / H342 ≤ 6 / 7 * (8 / H342) by
              simpa [pE, table342, rawLoss342] using this
            exact le_of_eq (by ring)
        have hle := le_trans hq0 (le_trans (Finset.le_sup' (fun q => h_q table342 pE q)
          (Finset.mem_univ (⟨0, by decide⟩ : Fin table342.Q))) hgE)
        have hl0_eq : l (fun _ => (0 : Fin 3)) = lr 0 / (H342 : ℝ) := by
          dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
        have hl1_eq : l (fun _ => (1 : Fin 3)) = lr 1 / (H342 : ℝ) := by
          dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
        have hle_sum : (48 / 7 : ℝ) / H342 ≤
            1 / 7 * (lr 0 / H342) + 6 / 7 * (lr 1 / H342) := by
          rw [Fin.sum_univ_three, hl0_eq, hl1_eq] at hle
          simpa [pE] using hle
        have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
        field_simp [hH_pos.ne'] at hle'
        linarith only [hle']
      have hedgeF : lr 1 + lr 2 ≥ 15 := by
        let pF : Fin 3 → ℝ := fun x => if x.1 = 0 then 0 else 1 / 2
        have hpF : IsProbDist pF := ⟨fun x => by fin_cases x <;> norm_num [pF], by
          rw [Fin.sum_univ_three]; norm_num [pF]⟩
        have hgF := hl1.2 pF hpF
        have hq1 : (15 / 2 : ℝ) / H342 ≤ h_q table342 pF ⟨1, by decide⟩ := by
          refine Finset.le_inf' (fin_univ_nonempty table342.hA) _ (fun a _ => ?_)
          rw [ch03_sum_fin3 (rfl : table342.X = 3)]
          fin_cases a
          · suffices (15 / 2 : ℝ) / H342 ≤ 1 / 2 * (15 / H342) by
              simpa [pF, table342, rawLoss342] using this
            exact le_of_eq (by ring)
          · suffices (15 / 2 : ℝ) / H342 ≤ 1 / 2 * (15 / H342) by
              simpa [pF, table342, rawLoss342] using this
            exact le_of_eq (by ring)
        have hle := le_trans hq1 (le_trans (Finset.le_sup' (fun q => h_q table342 pF q)
          (Finset.mem_univ (⟨1, by decide⟩ : Fin table342.Q))) hgF)
        have hl1_eq : l (fun _ => (1 : Fin 3)) = lr 1 / (H342 : ℝ) := by
          dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
        have hl2_eq : l (fun _ => (2 : Fin 3)) = lr 2 / (H342 : ℝ) := by
          dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
        have hle_sum : (15 / 2 : ℝ) / H342 ≤
            1 / 2 * (lr 1 / H342) + 1 / 2 * (lr 2 / H342) := by
          rw [Fin.sum_univ_three, hl1_eq, hl2_eq] at hle
          simpa [pF] using hle
        have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
        field_simp [hH_pos.ne'] at hle'
        linarith only [hle']
      by_cases hbig0 : 1006 < lr 0
      · have hz_ab : w342 t 1 * z ^ (lr 1) + w342 t 2 * z ^ (lr 2) ≤ w342 t 1 + w342 t 2 * z ^ 15 :=
          by
          let a := z ^ (lr 1)
          let b := z ^ (lr 2)
          have ha1 : a ≤ 1 := Real.rpow_le_one hz_pos.le hz_lt1.le (hlr_nn 1)
          have hb1 : b ≤ 1 := Real.rpow_le_one hz_pos.le hz_lt1.le (hlr_nn 2)
          have hab : a * b ≤ z ^ 15 := by
            rw [← Real.rpow_add hz_pos, ← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le
              (by rw [Nat.cast_ofNat]; exact hedgeF)
          have h1ab : 0 ≤ 1 - a + z ^ 15 - b := by nlinarith [ha1, hb1, hab]
          nlinarith [hw1_ge_w2, ha1, hw.1 2]
        have hz0 : z ^ (lr 0) ≤ z ^ 1006 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le (by rw [Nat.cast_ofNat]; linarith)
        have hv_diff : w342 t 0 * z ^ 1006 + w342 t 1 + w342 t 2 * z ^ 15 ≤ v342 t :=
          table342_hv_diff ht_lo ht_hi h1000
        calc ∑ x : Fin 3, w342 t x * z ^ (lr x)
            = w342 t 0 * z ^ (lr 0) + (w342 t 1 * z ^ (lr 1) + w342 t 2 * z ^ (lr 2)) := by
              rw [Fin.sum_univ_three]; ring
          _ ≤ w342 t 0 * z ^ 1006 + (w342 t 1 + w342 t 2 * z ^ 15) :=
              add_le_add (mul_le_mul_of_nonneg_left hz0 (hw.1 0)) hz_ab
          _ ≤ v342 t := by linarith only [hv_diff]
          _ ≤ v342 t + 6072 / (H342 : ℝ) := by
              linarith only [(by positivity : (0 : ℝ) ≤ 6072 / H342)]
      · push Not at hbig0
        have hguard : ∀ x : Fin 3, 6 - 6072 / (H342 : ℝ) ≤ lr x := by
          have h6H : (6 : ℝ) ≤ H342 := by norm_num [H342]
          have h0 : 6 - 6072 / (H342 : ℝ) ≤ lr 0 := by
            let pU0 : Fin 3 → ℝ := fun x =>
              if x.1 = 0 then 1 - 6 / (H342 : ℝ) else if x.1 = 1 then 6 / (H342 : ℝ) else 0
            have hpU0 : IsProbDist pU0 := ⟨fun x => by
              fin_cases x <;> dsimp [pU0] <;> [
                (rw [sub_nonneg]; exact div_le_one_of_le₀ h6H (by positivity));
                positivity; exact le_rfl], by rw [Fin.sum_univ_three]; simp [pU0]⟩
            have hq2 : (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                h_q table342 pU0 ⟨2, by decide⟩ := by
              refine Finset.le_inf' (fin_univ_nonempty table342.hA) _ (fun a _ => ?_)
              rw [ch03_sum_fin3 (rfl : table342.X = 3)]
              fin_cases a
              · suffices (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                    (1 - 6 / (H342 : ℝ)) * (6 / H342) by
                  simpa [pU0, table342, rawLoss342] using this
                exact le_of_eq (by ring)
              · suffices (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                    (6 / (H342 : ℝ)) * ((H342 : ℝ) / H342) by
                  simpa [pU0, table342, rawLoss342] using this
                field_simp [hH_pos.ne']; linarith only []
            have hle := le_trans hq2 (le_trans (Finset.le_sup' (fun q => h_q table342 pU0 q)
              (Finset.mem_univ (⟨2, by decide⟩ : Fin table342.Q))) (hl1.2 pU0 hpU0))
            have hl0_eq : l (fun _ => (0 : Fin 3)) = lr 0 / (H342 : ℝ) := by
              dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
            have hl1_eq : l (fun _ => (1 : Fin 3)) = lr 1 / (H342 : ℝ) := by
              dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
            have hle_sum : (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                (1 - 6 / (H342 : ℝ)) * (lr 0 / H342) + (6 / (H342 : ℝ)) * (lr 1 / H342) := by
              rw [Fin.sum_univ_three, hl0_eq, hl1_eq] at hle
              simpa [pU0] using hle
            have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
            field_simp [hH_pos.ne'] at hle'
            have hmul : (1 - 6 / (H342 : ℝ)) * lr 0 + (6 / (H342 : ℝ)) * lr 1 ≥
                6 * (1 - 6 / (H342 : ℝ)) := by
              field_simp [hH_pos.ne']; linarith only [hle']
            have h6H_nn : (0 : ℝ) ≤ 6 / (H342 : ℝ) := by positivity
            have h1 : (6 / (H342 : ℝ)) * lr 1 ≤ (6 / (H342 : ℝ)) * 1006 :=
              mul_le_mul_of_nonneg_left hbig12.1 h6H_nn
            have h2 : (1 - 6 / (H342 : ℝ)) * lr 0 ≤ lr 0 := by nlinarith only [h6H_nn, hlr_nn 0]
            have hconst : 6 * (1 - 6 / (H342 : ℝ)) - (6 / (H342 : ℝ)) * 1006 =
                6 - 6072 / (H342 : ℝ) := by ring
            linarith only [hmul, h1, h2, hconst]
          have h12 : ∀ x : Fin 3, x.1 = 1 ∨ x.1 = 2 → 6 - 6072 / (H342 : ℝ) ≤ lr x := by
            intro x hx12
            let pV : Fin 3 → ℝ := fun y =>
              if y.1 = 0 then 6 / (H342 : ℝ) else if y = x then 1 - 6 / (H342 : ℝ) else 0
            have hpV : IsProbDist pV := by
              refine ⟨fun y => by
                dsimp [pV]
                split_ifs
                · positivity
                · rw [sub_nonneg]; exact div_le_one_of_le₀ h6H (by positivity)
                · exact le_rfl, ?_⟩
              rcases hx12 with hx | hx <;>
                [ (have hx_eq : x = 1 := Fin.ext hx; subst hx_eq;
                    rw [Fin.sum_univ_three]; simp [pV]);
                  (have hx_eq : x = 2 := Fin.ext hx; subst hx_eq;
                    rw [Fin.sum_univ_three]; simp [pV]) ]
            have hq3 : (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                h_q table342 pV ⟨3, by decide⟩ := by
              refine Finset.le_inf' (fin_univ_nonempty table342.hA) _ (fun a _ => ?_)
              rcases hx12 with hx | hx
              · have hx_eq : x = 1 := Fin.ext hx; subst hx_eq
                rw [ch03_sum_fin3 (rfl : table342.X = 3)]
                fin_cases a
                · suffices (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                      (1 - 6 / (H342 : ℝ)) * (6 / H342) by
                    simpa [pV, table342, rawLoss342] using this
                  exact le_of_eq (by ring)
                · suffices (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                      (6 / (H342 : ℝ)) * ((H342 : ℝ) / H342) by
                    simpa [pV, table342, rawLoss342] using this
                  field_simp [hH_pos.ne']; linarith only []
              · have hx_eq : x = 2 := Fin.ext hx; subst hx_eq
                rw [ch03_sum_fin3 (rfl : table342.X = 3)]
                fin_cases a
                · suffices (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                      (1 - 6 / (H342 : ℝ)) * (6 / H342) by
                    simpa [pV, table342, rawLoss342] using this
                  exact le_of_eq (by ring)
                · suffices (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                      (6 / (H342 : ℝ)) * ((H342 : ℝ) / H342) by
                    simpa [pV, table342, rawLoss342] using this
                  field_simp [hH_pos.ne']; linarith only []
            have hle := le_trans hq3 (le_trans (Finset.le_sup' (fun q => h_q table342 pV q)
              (Finset.mem_univ (⟨3, by decide⟩ : Fin table342.Q))) (hl1.2 pV hpV))
            have h6H_nn : (0 : ℝ) ≤ 6 / (H342 : ℝ) := by positivity
            have hl0_eq : l (fun _ => (0 : Fin 3)) = lr 0 / (H342 : ℝ) := by
              dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
            rcases hx12 with hx | hx
            · have hx_eq : x = 1 := Fin.ext hx; subst hx_eq
              have hl1_eq : l (fun _ => (1 : Fin 3)) = lr 1 / (H342 : ℝ) := by
                dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
              have hle_sum : (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                  (6 / (H342 : ℝ)) * (lr 0 / H342) + (1 - 6 / (H342 : ℝ)) * (lr 1 / H342) := by
                rw [Fin.sum_univ_three, hl0_eq, hl1_eq] at hle
                simpa [pV] using hle
              have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
              have hmul : (6 / (H342 : ℝ)) * lr 0 + (1 - 6 / (H342 : ℝ)) * lr 1 ≥
                  6 * (1 - 6 / (H342 : ℝ)) := by
                field_simp [hH_pos.ne'] at hle' ⊢; linarith only [hle']
              have h1 : (6 / (H342 : ℝ)) * lr 0 ≤ (6 / (H342 : ℝ)) * 1006 :=
                mul_le_mul_of_nonneg_left hbig0 h6H_nn
              have h2 : (1 - 6 / (H342 : ℝ)) * lr 1 ≤ lr 1 := by
                nlinarith only [h6H_nn, hlr_nn 1]
              have hconst : 6 * (1 - 6 / (H342 : ℝ)) - (6 / (H342 : ℝ)) * 1006 =
                  6 - 6072 / (H342 : ℝ) := by ring
              linarith only [hmul, h1, h2, hconst]
            · have hx_eq : x = 2 := Fin.ext hx; subst hx_eq
              have hl2_eq : l (fun _ => (2 : Fin 3)) = lr 2 / (H342 : ℝ) := by
                dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
              have hle_sum : (6 * (1 - 6 / (H342 : ℝ))) / H342 ≤
                  (6 / (H342 : ℝ)) * (lr 0 / H342) + (1 - 6 / (H342 : ℝ)) * (lr 2 / H342) := by
                rw [Fin.sum_univ_three, hl0_eq, hl2_eq] at hle
                simpa [pV] using hle
              have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
              have hmul : (6 / (H342 : ℝ)) * lr 0 + (1 - 6 / (H342 : ℝ)) * lr 2 ≥
                  6 * (1 - 6 / (H342 : ℝ)) := by
                field_simp [hH_pos.ne'] at hle' ⊢; linarith only [hle']
              have h1 : (6 / (H342 : ℝ)) * lr 0 ≤ (6 / (H342 : ℝ)) * 1006 :=
                mul_le_mul_of_nonneg_left hbig0 h6H_nn
              have h2 : (1 - 6 / (H342 : ℝ)) * lr 2 ≤ lr 2 := by
                nlinarith only [h6H_nn, hlr_nn 2]
              have hconst : 6 * (1 - 6 / (H342 : ℝ)) - (6 / (H342 : ℝ)) * 1006 =
                  6 - 6072 / (H342 : ℝ) := by ring
              linarith only [hmul, h1, h2, hconst]
          intro x; fin_cases x
          · exact h0
          · exact h12 1 (Or.inl rfl)
          · exact h12 2 (Or.inr rfl)
        let l' : Fin 3 → ℝ := fun x => max (lr x) 6
        have hl'_ge6 : ∀ x, 6 ≤ l' x := fun x => le_max_right _ _
        have hl'_diff : ∀ x, l' x - lr x ≤ 6072 / (H342 : ℝ) := fun x => by
          dsimp [l']; rw [sub_le_iff_le_add]
          exact max_le (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 6072) hH_pos.le])
            (by linarith [hguard x])
        have hstep_log : ∀ x, z ^ (lr x) - z ^ (l' x) ≤ 6072 / (H342 : ℝ) := fun x => by
          have hle_exp : z ^ (lr x) - z ^ (l' x) = z ^ (lr x) * (1 - z ^ (l' x - lr x)) := by
            rw [mul_sub, mul_one, ← Real.rpow_add hz_pos, add_sub_cancel]
          have h1exp : 1 - z ^ (l' x - lr x) ≤ (l' x - lr x) * Real.log t := by
            have heq : z ^ (l' x - lr x) = Real.exp (-( (l' x - lr x) * Real.log t)) := by
              rw [Real.rpow_def_of_pos hz_pos]
              congr 1; dsimp [z]; rw [Real.log_inv]; ring
            rw [heq]
            linarith [Real.add_one_le_exp (-((l' x - lr x) * Real.log t))]
          have hlogt : Real.log t ≤ 1 := by
            have := Real.log_le_log ht_pos (by linarith [ht_hi] : t ≤ 2)
            linarith [Real.log_two_lt_d9]
          have hz_le1 : z ^ (lr x) ≤ 1 := Real.rpow_le_one hz_pos.le hz_lt1.le (hlr_nn x)
          have hdiff_nn : 0 ≤ l' x - lr x := sub_nonneg.mpr (le_max_left _ _)
          have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht_lo.le
          calc z ^ (lr x) - z ^ (l' x)
              = z ^ (lr x) * (1 - z ^ (l' x - lr x)) := hle_exp
            _ ≤ 1 * ((l' x - lr x) * Real.log t) :=
                mul_le_mul hz_le1 h1exp (sub_nonneg.mpr (Real.rpow_le_one hz_pos.le hz_lt1.le
                  hdiff_nn)) zero_le_one
            _ ≤ (6072 / (H342 : ℝ)) * 1 := by
                rw [one_mul]; exact mul_le_mul (hl'_diff x) hlogt hlogt_nn (by positivity)
            _ = 6072 / (H342 : ℝ) := mul_one _
        have hl'_E : l' 0 + 6 * l' 1 ≥ 48 := by
          linarith [le_max_left (lr 0) 6, le_max_left (lr 1) 6]
        have hl'_F : l' 1 + l' 2 ≥ 15 := by linarith [le_max_left (lr 1) 6, le_max_left (lr 2) 6]
        have hl'_v : ∑ x : Fin 3, w342 t x * z ^ (l' x) ≤ v342 t := by
          let vA : Fin 3 → ℝ := fun x => if x.1 = 0 then 12 else if x.1 = 1 then 6 else 9
          let vB : Fin 3 → ℝ := fun x => if x.1 = 0 then 6 else if x.1 = 1 then 7 else 8
          let vC : Fin 3 → ℝ := fun x => if x.1 = 0 then 6 else if x.1 = 1 then 9 else 6
          have hA_v : ∑ x : Fin 3, w342 t x * z ^ (vA x) = v342 t := by
            have h1 := w342_W_eq_v ht_pos 0
            rw [Fin.sum_univ_three] at h1 ⊢
            simpa [vA, W342, z, Real.rpow_natCast] using h1
          have hB_v : ∑ x : Fin 3, w342 t x * z ^ (vB x) = v342 t := by
            have h1 := w342_W_eq_v ht_pos 1
            rw [Fin.sum_univ_three] at h1 ⊢
            simpa [vB, W342, z, Real.rpow_natCast] using h1
          have hC_v : ∑ x : Fin 3, w342 t x * z ^ (vC x) = v342 t := by
            have h1 := w342_W_eq_v ht_pos 2
            rw [Fin.sum_univ_three] at h1 ⊢
            simpa [vC, W342, z, Real.rpow_natCast] using h1
          have hconv := rpow_base_convexOn hz_pos
          by_cases h1_9 : 9 ≤ l' 1
          · refine le_trans (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le (by
                fin_cases x <;> (dsimp [vC]; linarith only [hl'_ge6 0, hl'_ge6 2, h1_9])))
              (hw.1 x))) hC_v.le
          · push Not at h1_9
            by_cases h1_7 : 7 ≤ l' 1
            · let lam : ℝ := (9 - l' 1) / 2
              have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
              have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
              have hcomb : ∀ x : Fin 3, (1 - lam) * vC x + lam * vB x ≤ l' x := by
                intro x; fin_cases x
                all_goals (dsimp [lam, vC, vB]; linarith [hl'_ge6 0])
              calc ∑ x : Fin 3, w342 t x * z ^ (l' x)
                  ≤ ∑ x : Fin 3, w342 t x * ((1 - lam) * z ^ (vC x) + lam * z ^ (vB x)) := by
                    refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hw.1 x))
                    have h1 := Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le (hcomb x)
                    have h2 := hconv.2 (Set.mem_univ (vC x)) (Set.mem_univ (vB x))
                      (sub_nonneg.mpr hlam1) hlam0 (by ring)
                    simp only [smul_eq_mul] at h2
                    exact le_trans h1 h2
                _ = (1 - lam) * v342 t + lam * v342 t := by
                    simp_rw [mul_add, Finset.sum_add_distrib]
                    have hL : ∑ x, w342 t x * ((1 - lam) * z ^ (vC x)) = (1 - lam) * v342 t := by
                      calc _ = (1 - lam) * ∑ x, w342 t x * z ^ (vC x) := by
                            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
                        _ = (1 - lam) * v342 t := by rw [hC_v]
                    have hR : ∑ x, w342 t x * (lam * z ^ (vB x)) = lam * v342 t := by
                      calc _ = lam * ∑ x, w342 t x * z ^ (vB x) := by
                            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
                        _ = lam * v342 t := by rw [hB_v]
                    rw [hL, hR]
                _ = v342 t := by ring
            · push Not at h1_7
              let lam : ℝ := 7 - l' 1
              have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
              have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith [hl'_ge6 1]
              have hcomb : ∀ x : Fin 3, (1 - lam) * vB x + lam * vA x ≤ l' x := by
                intro x; fin_cases x
                all_goals (dsimp [lam, vB, vA]; linarith)
              calc ∑ x : Fin 3, w342 t x * z ^ (l' x)
                  ≤ ∑ x : Fin 3, w342 t x * ((1 - lam) * z ^ (vB x) + lam * z ^ (vA x)) := by
                    refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hw.1 x))
                    have h1 := Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le (hcomb x)
                    have h2 := hconv.2 (Set.mem_univ (vB x)) (Set.mem_univ (vA x))
                      (sub_nonneg.mpr hlam1) hlam0 (by ring)
                    simp only [smul_eq_mul] at h2
                    exact le_trans h1 h2
                _ = (1 - lam) * v342 t + lam * v342 t := by
                    simp_rw [mul_add, Finset.sum_add_distrib]
                    have hL : ∑ x, w342 t x * ((1 - lam) * z ^ (vB x)) = (1 - lam) * v342 t := by
                      calc _ = (1 - lam) * ∑ x, w342 t x * z ^ (vB x) := by
                            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
                        _ = (1 - lam) * v342 t := by rw [hB_v]
                    have hR : ∑ x, w342 t x * (lam * z ^ (vA x)) = lam * v342 t := by
                      calc _ = lam * ∑ x, w342 t x * z ^ (vA x) := by
                            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
                        _ = lam * v342 t := by rw [hA_v]
                    rw [hL, hR]
                _ = v342 t := by ring
        calc ∑ x : Fin 3, w342 t x * z ^ (lr x)
            ≤ ∑ x : Fin 3, w342 t x * (z ^ (l' x) + 6072 / (H342 : ℝ)) := by
              refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hw.1 x))
              linarith [hstep_log x]
          _ = (∑ x : Fin 3, w342 t x * z ^ (l' x)) + 6072 / (H342 : ℝ) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul]
          _ ≤ v342 t + 6072 / (H342 : ℝ) := by linarith
  exact ⟨hlb, hub⟩

private noncomputable def adjW342 (z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j =>
    let a := (i.1 + 1) % 3
    let b := (i.1 + 2) % 3
    let c := (j.1 + 1) % 3
    let d := (j.1 + 2) % 3
    W342 z ⟨a, Nat.mod_lt _ (by decide)⟩ ⟨c, Nat.mod_lt _ (by decide)⟩ *
      W342 z ⟨b, Nat.mod_lt _ (by decide)⟩ ⟨d, Nat.mod_lt _ (by decide)⟩ -
    W342 z ⟨a, Nat.mod_lt _ (by decide)⟩ ⟨d, Nat.mod_lt _ (by decide)⟩ *
      W342 z ⟨b, Nat.mod_lt _ (by decide)⟩ ⟨c, Nat.mod_lt _ (by decide)⟩

private noncomputable def detW342 (z : ℝ) : ℝ :=
  -z ^ 18 * (1 - z ^ 2) * ((1 - z ^ 6) * (z + z ^ 3) + (1 - z ^ 3) * (1 - z))

private lemma W342_adj_id (z : ℝ) (i k : Fin 3) :
    ∑ j : Fin 3, W342 z i j * adjW342 z k j = if i = k then detW342 z else 0 := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases k <;>
    simp [W342, adjW342, detW342] <;> ring

private lemma w342_joint_gain_eq {t : ℝ} (ht : 0 < t) :
    let z := t⁻¹
    (∑ i : Fin 3, ∑ j : Fin 3, w342 t i * w342 t j * z ^ (L342Raw i j)) - v342 t ^ 2 =
    z ^ 12 * (w342 t 0) ^ 2 * (1 - z ^ 6) := by
  intro z
  have hA := w342_W_eq_v ht 0
  have hC := w342_W_eq_v ht 2
  rw [Fin.sum_univ_three] at hA hC
  have hAC : w342 t 0 * z ^ 12 + w342 t 1 * z ^ 6 + w342 t 2 * z ^ 9 =
      w342 t 0 * z ^ 6 + w342 t 1 * z ^ 9 + w342 t 2 * z ^ 6 := by
    simpa [W342, z] using hA.trans hC.symm
  have hCC : (∑ i : Fin 3, ∑ j : Fin 3,
      w342 t i * w342 t j * z ^ ((if i.1 = 0 then (6 : ℕ) else if i.1 = 1 then 9 else 6) +
        (if j.1 = 0 then (6 : ℕ) else if j.1 = 1 then 9 else 6))) = v342 t ^ 2 := by
    have hsum : ∀ i j : Fin 3,
        w342 t i * w342 t j * z ^ ((if i.1 = 0 then (6 : ℕ) else if i.1 = 1 then 9 else 6) +
          (if j.1 = 0 then (6 : ℕ) else if j.1 = 1 then 9 else 6)) =
        (w342 t i * z ^ (if i.1 = 0 then (6 : ℕ) else if i.1 = 1 then 9 else 6)) *
        (w342 t j * z ^ (if j.1 = 0 then (6 : ℕ) else if j.1 = 1 then 9 else 6)) := by
      intro i j; rw [pow_add]; ring
    simp_rw [hsum, ← Finset.mul_sum, ← Finset.sum_mul]
    have hC' : ∑ i : Fin 3, w342 t i * z ^ (if i.1 = 0 then (6 : ℕ) else if i.1 = 1 then 9 else 6) =
        v342 t := by
      rw [Fin.sum_univ_three]
      simpa [W342, z] using hC
    rw [hC', sq]
  have hLHS_val : (∑ i : Fin 3, ∑ j : Fin 3, w342 t i * w342 t j * z ^ (L342Raw i j)) =
      w342 t 0 * w342 t 0 * z ^ 18 + w342 t 0 * w342 t 1 * z ^ 12 +
      w342 t 0 * w342 t 2 * z ^ 15 +
      (w342 t 1 * w342 t 0 * z ^ 12 + w342 t 1 * w342 t 1 * z ^ 18 +
      w342 t 1 * w342 t 2 * z ^ 15) +
      (w342 t 2 * w342 t 0 * z ^ 15 + w342 t 2 * w342 t 1 * z ^ 15 +
      w342 t 2 * w342 t 2 * z ^ 12) := by
    simp [Fin.sum_univ_three, L342Raw]
  have hCC_val : (∑ i : Fin 3, ∑ j : Fin 3,
      w342 t i * w342 t j * z ^ ((if i.1 = 0 then (6 : ℕ) else if i.1 = 1 then 9 else 6) +
        (if j.1 = 0 then (6 : ℕ) else if j.1 = 1 then 9 else 6))) =
      w342 t 0 * w342 t 0 * z ^ 12 + w342 t 0 * w342 t 1 * z ^ 15 +
      w342 t 0 * w342 t 2 * z ^ 12 +
      (w342 t 1 * w342 t 0 * z ^ 15 + w342 t 1 * w342 t 1 * z ^ 18 +
      w342 t 1 * w342 t 2 * z ^ 15) +
      (w342 t 2 * w342 t 0 * z ^ 12 + w342 t 2 * w342 t 1 * z ^ 15 +
      w342 t 2 * w342 t 2 * z ^ 12) := by
    simp [Fin.sum_univ_three]
  rw [← hCC, hLHS_val, hCC_val]
  linear_combination (w342 t 0 * z ^ 6 + w342 t 0 * z ^ 6) * hAC

private lemma table342_v_bounds {t : ℝ} (ht1 : 1 < t) (ht_hi : t ≤ 1003 / 1000) :
    (1 / 2 : ℝ) < v342 t ∧ v342 t ≤ 1 := by
  have ht_pos : 0 < t := by linarith
  let z : ℝ := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_lt1 : z < 1 := inv_lt_one_of_one_lt₀ ht1
  have hz_lo : (1000 / 1003 : ℝ) ≤ z := by
    dsimp [z]; rw [inv_eq_one_div, le_div_iff₀ ht_pos]; linarith
  have hw := w342_prob ht1.le
  have hC_eq : ∑ i : Fin 3,
      w342 t i * z ^ (if i.1 = 0 then (6 : ℕ) else if i.1 = 1 then 9 else 6) = v342 t := by
    have h1 := w342_W_eq_v ht_pos 2
    rw [Fin.sum_univ_three] at h1 ⊢
    simpa [W342, z] using h1
  have hv_ge_half : (1 / 2 : ℝ) < v342 t := by
    have hz9 : (1 / 2 : ℝ) < z ^ 9 := by
      have := pow_le_pow_left₀ (by norm_num) hz_lo 9
      linarith [this, (by norm_num : (1 / 2 : ℝ) < (1000 / 1003 : ℝ) ^ 9)]
    have h9_le : z ^ 9 ≤ v342 t := by
      rw [← hC_eq]
      calc z ^ 9 = ∑ i : Fin 3, w342 t i * z ^ 9 := by rw [← Finset.sum_mul, hw.2, one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by
            fin_cases i <;>
              [exact pow_le_pow_of_le_one hz_pos.le hz_lt1.le (by decide); exact le_rfl;
              exact pow_le_pow_of_le_one hz_pos.le hz_lt1.le (by decide)]) (hw.1 i))
    linarith
  have hv_le_1 : v342 t ≤ 1 := by
    rw [← hC_eq]
    calc ∑ i : Fin 3, w342 t i * z ^ _ ≤ ∑ i : Fin 3, w342 t i * 1 :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (pow_le_one₀ hz_pos.le hz_lt1.le) (hw.1 i))
      _ = 1 := by simpa using hw.2
  exact ⟨hv_ge_half, hv_le_1⟩

private lemma table342_matrix_gap {t : ℝ} (ht_lo : 20001 / 20000 ≤ t) (ht_hi : t ≤ 1003 / 1000) :
    ∃ wt : Fin 3 → Fin 3 → ℝ,
      (∀ a b : Fin 3, 0 ≤ wt a b) ∧
      (∀ u0 u1 : Fin 3,
        (∑ a : Fin 3, ∑ b : Fin 3, wt a b * (W342 t⁻¹ u0 a * W342 t⁻¹ u1 b)) +
          (10 : ℝ) ^ (-26 : ℤ) * t⁻¹ ^ (L342Raw u0 u1) = v342 t ^ 2) ∧
      (∑ a : Fin 3, ∑ b : Fin 3, wt a b) + (10 : ℝ) ^ (-26 : ℤ) ≤ 1 - (10 : ℝ) ^ (-42 : ℤ) := by
  have ht1 : 1 < t := by linarith
  have ht_pos : 0 < t := by linarith
  let z : ℝ := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_lt1 : z < 1 := inv_lt_one_of_one_lt₀ ht1
  have hz_lo : (1000 / 1003 : ℝ) ≤ z := by
    dsimp [z]; rw [inv_eq_one_div, le_div_iff₀ ht_pos]; linarith
  have hz_hi : z ≤ 20000 / 20001 := by
    dsimp [z]; rw [inv_eq_one_div, div_le_iff₀ ht_pos]; linarith
  have h1z_lo : (1 / 20001 : ℝ) ≤ 1 - z := by linarith
  have hdet_lb : (10 : ℝ) ^ (-10 : ℤ) < |detW342 z| := by
    have hz18 : (1 / 2 : ℝ) < z ^ 18 := by
      have := pow_le_pow_left₀ (by norm_num) hz_lo 18
      linarith [this, (by norm_num : (1 / 2 : ℝ) < (1000 / 1003 : ℝ) ^ 18)]
    have h1z2 : (1 / 20001 : ℝ) ≤ 1 - z ^ 2 := by
      have heq : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
      rw [heq]; nlinarith [hz_pos]
    have h1z6 : (1 / 20001 : ℝ) ≤ 1 - z ^ 6 := by
      have heq : 1 - z ^ 6 = (1 - z) * (1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5) := by ring
      rw [heq]
      have hge1 : 1 ≤ 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 := by
        linarith [(by positivity : 0 ≤ z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5)]
      nlinarith
    have hzz3 : (1 : ℝ) ≤ z + z ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hz_lo 3
      linarith [hz_lo, this, (by norm_num : (1 : ℝ) ≤ 1000 / 1003 + (1000 / 1003) ^ 3)]
    have hpos_det : 0 <
      z ^ 18 * (1 - z ^ 2) * ((1 - z ^ 6) * (z + z ^ 3) + (1 - z ^ 3) * (1 - z)) := by
      have h13 : 0 < (1 - z ^ 3) * (1 - z) :=
        mul_pos (sub_pos.mpr (pow_lt_one₀ hz_pos.le hz_lt1 (by decide))) (by linarith)
      positivity
    have hdet_abs : |detW342 z| =
        z ^ 18 * (1 - z ^ 2) * ((1 - z ^ 6) * (z + z ^ 3) + (1 - z ^ 3) * (1 - z)) := by
      dsimp [detW342]
      rw [show -z ^ 18 * (1 - z ^ 2) * ((1 - z ^ 6) * (z + z ^ 3) + (1 - z ^ 3) * (1 - z)) =
        -(z ^ 18 * (1 - z ^ 2) * ((1 - z ^ 6) * (z + z ^ 3) + (1 - z ^ 3) * (1 - z))) by ring,
        abs_neg, abs_of_pos hpos_det]
    rw [hdet_abs]
    have h13 : 0 ≤ (1 - z ^ 3) * (1 - z) :=
      mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)) (by linarith)
    have hbr : (1 / 20001 : ℝ) ≤ (1 - z ^ 6) * (z + z ^ 3) + (1 - z ^ 3) * (1 - z) := by nlinarith
    have h1 : (1 / 2 : ℝ) * (1 / 20001) < z ^ 18 * (1 - z ^ 2) := by nlinarith
    have hmul : (1 / 2 : ℝ) * (1 / 20001) * (1 / 20001) <
        z ^ 18 * (1 - z ^ 2) * ((1 - z ^ 6) * (z + z ^ 3) + (1 - z ^ 3) * (1 - z)) :=
      mul_lt_mul h1 hbr (by norm_num) (by positivity)
    exact lt_trans (by norm_num) hmul
  have hdet_ne : detW342 z ≠ 0 := fun h => by
    rw [h, abs_zero] at hdet_lb; linarith [(by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (-10 : ℤ))]
  let Winv : Fin 3 → Fin 3 → ℝ := fun j k => adjW342 z k j / detW342 z
  have hWinv_abs : ∀ j k : Fin 3, |Winv j k| < (10 : ℝ) ^ (10 : ℕ) := by
    have hadj_abs : ∀ i j : Fin 3, |adjW342 z i j| ≤ 1 := by
      have hW_01 : ∀ i j : Fin 3, 0 ≤ W342 z i j ∧ W342 z i j ≤ 1 := fun i j => by
        fin_cases i <;> fin_cases j <;> constructor
        all_goals first
          | exact pow_nonneg hz_pos.le _
          | exact pow_le_one₀ hz_pos.le hz_lt1.le
      intro i j; dsimp [adjW342]
      have ha := hW_01 ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(j.1 + 1) % 3,
        Nat.mod_lt _ (by decide)⟩
      have hb := hW_01 ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(j.1 + 2) % 3,
        Nat.mod_lt _ (by decide)⟩
      have hc := hW_01 ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(j.1 + 2) % 3,
        Nat.mod_lt _ (by decide)⟩
      have hd := hW_01 ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩ ⟨(j.1 + 1) % 3,
        Nat.mod_lt _ (by decide)⟩
      rw [abs_le]; constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2]
    intro j k; dsimp [Winv]; rw [abs_div]
    calc |adjW342 z k j| / |detW342 z| ≤ 1 / |detW342 z| :=
          div_le_div_of_nonneg_right (hadj_abs k j) (abs_nonneg _)
      _ < 1 / (10 : ℝ) ^ (-10 : ℤ) := one_div_lt_one_div_of_lt (by positivity) hdet_lb
      _ = (10 : ℝ) ^ (10 : ℕ) := by norm_num
  let gamma : Fin 3 → Fin 3 → ℝ := fun a b =>
    ∑ i : Fin 3, ∑ j : Fin 3, Winv a i * Winv b j * z ^ (L342Raw i j)
  have hgamma_abs : ∀ a b : Fin 3, |gamma a b| < (10 : ℝ) ^ (22 : ℕ) := fun a b => by
    have hsum : |gamma a b| ≤ ∑ i : Fin 3, ∑ j : Fin 3, |Winv a i * Winv b j * z ^ (L342Raw i j)| :=
      le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    have hterm : ∀ i j : Fin 3, |Winv a i * Winv b j * z ^ (L342Raw i j)| < (10 : ℝ) ^ (20 : ℕ) :=
      by
      intro i j
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hz_pos.le _)]
      have h1 : |Winv a i| * |Winv b j| < (10 : ℝ) ^ (10 : ℕ) * (10 : ℝ) ^ (10 : ℕ) :=
        mul_lt_mul'' (hWinv_abs a i) (hWinv_abs b j) (abs_nonneg _) (abs_nonneg _)
      have hzpow : z ^ (L342Raw i j) ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
      calc |Winv a i| * |Winv b j| * z ^ (L342Raw i j) ≤ |Winv a i| * |Winv b j| * 1 :=
            mul_le_mul_of_nonneg_left hzpow (by positivity)
        _ < (10 : ℝ) ^ (20 : ℕ) := by nlinarith
    have h9 : ∑ _i : Fin 3, ∑ _j : Fin 3, (10 : ℝ) ^ (20 : ℕ) = 9 * (10 : ℝ) ^ (20 : ℕ) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
    have hlt : ∑ i : Fin 3, ∑ j : Fin 3, |Winv a i * Winv b j * z ^ (L342Raw i j)| <
        9 * (10 : ℝ) ^ (20 : ℕ) := by
      rw [← h9]
      refine Finset.sum_lt_sum (fun i _ => (Finset.sum_lt_sum (fun j _ => (hterm i j).le)
        ⟨0, Finset.mem_univ 0, hterm i 0⟩).le) ⟨0, Finset.mem_univ 0,
        Finset.sum_lt_sum (fun j _ => (hterm 0 j).le) ⟨0, Finset.mem_univ 0, hterm 0 0⟩⟩
    linarith [hsum, hlt, (by norm_num : 9 * (10 : ℝ) ^ (20 : ℕ) < (10 : ℝ) ^ (22 : ℕ))]
  have htheta_ge : ∀ i : Fin 3, (1 / 5 : ℝ) ≤ theta342 t i := by
    have hT_ub : 1 + z ^ 3 * (1 + z + z ^ 2) / (1 + z) + (1 + z ^ 4 / (1 + z)) ≤ 5 := by
      have h1z_ge : (3 / 2 : ℝ) ≤ 1 + z := by linarith [hz_lo]
      have h2 : z ^ 3 * (1 + z + z ^ 2) / (1 + z) ≤ 2 := by
        have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
        have h12 : 1 + z + z ^ 2 ≤ 3 := by nlinarith [hz_pos, hz_lt1]
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h3 : z ^ 4 / (1 + z) ≤ 1 := by
        have hz4 : z ^ 4 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
        rw [div_le_one (by linarith)]; linarith
      linarith
    have hT_pos : 0 < 1 + z ^ 3 * (1 + z + z ^ 2) / (1 + z) + (1 + z ^ 4 / (1 + z)) := by
      positivity
    intro i; fin_cases i
    · dsimp [theta342]; rw [le_div_iff₀ hT_pos]; linarith
    · dsimp [theta342]; rw [le_div_iff₀ hT_pos]
      have hnum : (1 : ℝ) ≤ z ^ 3 * (1 + z + z ^ 2) / (1 + z) := by
        rw [le_div_iff₀ (by positivity)]
        have hz3 : (9 / 10 : ℝ) ≤ z ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hz_lo 3
          linarith [this, (by norm_num : (9 / 10 : ℝ) ≤ (1000 / 1003 : ℝ) ^ 3)]
        have hzz : (29 / 10 : ℝ) ≤ 1 + z + z ^ 2 := by nlinarith [hz_lo]
        nlinarith [hz_lt1]
      linarith
    · dsimp [theta342]; rw [le_div_iff₀ hT_pos]
      have : 0 ≤ z ^ 4 / (1 + z) := by positivity
      linarith
  let eta : ℝ := (10 : ℝ) ^ (-26 : ℤ)
  have heta_pos : 0 < eta := by positivity
  let wt : Fin 3 → Fin 3 → ℝ := fun a b => theta342 t a * theta342 t b - eta * gamma a b
  have hwt_nn : ∀ a b : Fin 3, 0 ≤ wt a b := fun a b => by
    have ha := htheta_ge a
    have hb := htheta_ge b
    have h1 : (1 / 25 : ℝ) ≤ theta342 t a * theta342 t b := by nlinarith
    have h2 : eta * gamma a b ≤ 1 / 10000 := by
      have hab : gamma a b ≤ |gamma a b| := le_abs_self _
      calc eta * gamma a b ≤ eta * (10 : ℝ) ^ (22 : ℕ) :=
            mul_le_mul_of_nonneg_left (le_trans hab (hgamma_abs a b).le) heta_pos.le
        _ = 1 / 10000 := by dsimp [eta]; norm_num
    exact sub_nonneg.mpr (le_trans h2 (le_trans (by norm_num) h1))
  have hrow_sum : ∀ u0 u1 : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, wt a b * (W342 z u0 a * W342 z u1 b)) + eta * z ^ (L342Raw u0 u1) =
      v342 t ^ 2 := by
    intro u0 u1
    have hinv_T : ∑ a : Fin 3, ∑ b : Fin 3, gamma a b * (W342 z u0 a * W342 z u1 b) =
        z ^ (L342Raw u0 u1) := by
      have hexp : ∀ a b : Fin 3, gamma a b * (W342 z u0 a * W342 z u1 b) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            (W342 z u0 a * Winv a i) * (W342 z u1 b * Winv b j) * z ^ (L342Raw i j) := by
        intro a b; dsimp [gamma]; simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      simp_rw [hexp]
      have hinner : ∀ i j : Fin 3,
          (∑ a : Fin 3, ∑ b : Fin 3,
            (W342 z u0 a * Winv a i) * (W342 z u1 b * Winv b j) * z ^ (L342Raw i j)) =
          (∑ a : Fin 3, W342 z u0 a * Winv a i) * (∑ b : Fin 3, W342 z u1 b * Winv b j) *
            z ^ (L342Raw i j) := fun i j => by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
      have hcomm1 : (∑ a, ∑ b, ∑ i, ∑ j,
          (W342 z u0 a * Winv a i) * (W342 z u1 b * Winv b j) * z ^ (L342Raw i j)) =
          ∑ i, ∑ j, (∑ a, W342 z u0 a * Winv a i) * (∑ b, W342 z u1 b * Winv b j) *
            z ^ (L342Raw i j) := by
        calc _ = ∑ a, ∑ i, ∑ b, ∑ j,
                (W342 z u0 a * Winv a i) * (W342 z u1 b * Winv b j) * z ^ (L342Raw i j) :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = ∑ i, ∑ a, ∑ b, ∑ j,
                (W342 z u0 a * Winv a i) * (W342 z u1 b * Winv b j) * z ^ (L342Raw i j) :=
              Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ a, ∑ b,
                (W342 z u0 a * Winv a i) * (W342 z u1 b * Winv b j) * z ^ (L342Raw i j) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              calc _ = ∑ a, ∑ j, ∑ b,
                      (W342 z u0 a * Winv a i) * (W342 z u1 b * Winv b j) * z ^ (L342Raw i j) :=
                    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
                _ = _ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hinner i j))
      rw [hcomm1]
      have hWW : ∀ u k : Fin 3, ∑ a : Fin 3, W342 z u a * Winv a k = if u = k then 1 else 0 := by
        intro u k
        have heq : ∑ a : Fin 3, W342 z u a * Winv a k =
            (∑ a : Fin 3, W342 z u a * adjW342 z k a) / detW342 z := by
          simp only [Winv, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
        rw [heq, W342_adj_id z u k]; split_ifs <;> simp [div_self hdet_ne]
      simp_rw [hWW]
      rw [Finset.sum_eq_single u0 _ (fun h => False.elim (h (Finset.mem_univ _)))]
      · rw [Finset.sum_eq_single u1 _ (fun h => False.elim (h (Finset.mem_univ _)))]
        · simp
        · intro j _ hj; simp [hj.symm]
      · intro i _ hi; simp [hi.symm]
    have hth_prod : ∑ a : Fin 3, ∑ b : Fin 3,
        (theta342 t a * theta342 t b) * (W342 z u0 a * W342 z u1 b) = v342 t ^ 2 := by
      have h1 : ∀ a b : Fin 3, (theta342 t a * theta342 t b) * (W342 z u0 a * W342 z u1 b) =
          (W342 z u0 a * theta342 t a) * (W342 z u1 b * theta342 t b) := fun a b => by ring
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [W_theta342_eq_v ht_pos u0, W_theta342_eq_v ht_pos u1, sq]
    calc (∑ a, ∑ b, (theta342 t a * theta342 t b - eta * gamma a b) * (W342 z u0 a * W342 z u1 b)) +
          eta * z ^ (L342Raw u0 u1)
        = (∑ a, ∑ b, (theta342 t a * theta342 t b) * (W342 z u0 a * W342 z u1 b)) -
            eta * (∑ a, ∑ b, gamma a b * (W342 z u0 a * W342 z u1 b)) +
            eta * z ^ (L342Raw u0 u1) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      _ = v342 t ^ 2 := by rw [hth_prod, hinv_T]; ring
  have hgain_lb : (10 : ℝ) ^ (-16 : ℤ) <
      (∑ i : Fin 3, ∑ j : Fin 3, w342 t i * w342 t j * z ^ (L342Raw i j)) - v342 t ^ 2 := by
    rw [w342_joint_gain_eq ht_pos]
    have hz12 : (1 / 2 : ℝ) < z ^ 12 := by
      have := pow_le_pow_left₀ (by norm_num) hz_lo 12
      linarith [this, (by norm_num : (1 / 2 : ℝ) < (1000 / 1003 : ℝ) ^ 12)]
    have hw0_lb : (t - 1) / 6 ≤ w342 t 0 := by
      have hS_le3 : (t - 1) / (1 + z ^ 3) + t + 1 ≤ 3 := by
        have h1 : (t - 1) / (1 + z ^ 3) ≤ t - 1 :=
          div_le_self (by linarith) (le_add_of_nonneg_right (pow_nonneg hz_pos.le 3))
        linarith
      have h1z3 : 1 + z ^ 3 ≤ 2 := by have := pow_le_one₀ (n := 3) hz_pos.le hz_lt1.le; linarith
      dsimp [w342]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hmul : (t - 1) / (1 + z ^ 3) ≥ (t - 1) / 2 :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) h1z3
      nlinarith
    have htm1 : (1 / 20000 : ℝ) ≤ t - 1 := by linarith
    have hw0_sq : ((1 / 120000 : ℝ)) ^ 2 ≤ (w342 t 0) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h1z6 : (1 / 40000 : ℝ) ≤ 1 - z ^ 6 := by
      have heq : 1 - z ^ 6 = (1 - z) * (1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5) := by ring
      rw [heq]
      have hge1 : 1 ≤ 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 := by
        linarith [(by positivity : 0 ≤ z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5)]
      nlinarith [h1z_lo]
    have h1 : (1 / 2 : ℝ) * (1 / 120000) ^ 2 < z ^ 12 * (w342 t 0) ^ 2 := by nlinarith
    have hmul : (1 / 2 : ℝ) * (1 / 120000) ^ 2 * (1 / 40000) <
        z ^ 12 * (w342 t 0) ^ 2 * (1 - z ^ 6) := by nlinarith
    exact lt_trans (by norm_num) hmul
  obtain ⟨hv_ge_half, hv_le_1⟩ := table342_v_bounds ht1 ht_hi
  let tot : ℝ := (∑ a : Fin 3, ∑ b : Fin 3, wt a b) + eta
  have htot_id : tot * v342 t ^ 2 =
      v342 t ^ 2 - eta * ((∑ i : Fin 3, ∑ j : Fin 3, w342 t i * w342 t j * z ^ (L342Raw i j)) -
        v342 t ^ 2) := by
    have hw_row := Finset.sum_congr rfl (fun u0 (_ : u0 ∈ (Finset.univ : Finset (Fin 3))) =>
      Finset.sum_congr rfl (fun u1 (_ : u1 ∈ (Finset.univ : Finset (Fin 3))) =>
        congrArg (fun x => w342 t u0 * w342 t u1 * x) (hrow_sum u0 u1)))
    have hlhs_w : ∑ u0 : Fin 3, ∑ u1 : Fin 3, w342 t u0 * w342 t u1 * v342 t ^ 2 = v342 t ^ 2 := by
      have hw := w342_prob ht1.le
      calc _ = (∑ u0 : Fin 3, ∑ u1 : Fin 3, w342 t u0 * w342 t u1) * v342 t ^ 2 := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ u0 : Fin 3, w342 t u0 * ∑ u1 : Fin 3, w342 t u1) * v342 t ^ 2 := by
            simp_rw [Finset.mul_sum]
        _ = v342 t ^ 2 := by
            rw [Finset.sum_congr rfl (fun u0 _ => by rw [hw.2, mul_one]), hw.2, one_mul]
    have hsum_eq : ∑ u0 : Fin 3, ∑ u1 : Fin 3, w342 t u0 * w342 t u1 *
          ((∑ a : Fin 3, ∑ b : Fin 3, wt a b * (W342 z u0 a * W342 z u1 b)) +
            eta * z ^ (L342Raw u0 u1)) =
        (∑ a : Fin 3, ∑ b : Fin 3, wt a b * v342 t ^ 2) +
          eta * ∑ u0 : Fin 3, ∑ u1 : Fin 3, w342 t u0 * w342 t u1 * z ^ (L342Raw u0 u1) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · have h2 : ∀ a b : Fin 3,
            (∑ u0 : Fin 3, ∑ u1 : Fin 3, w342 t u0 * w342 t u1 *
              (wt a b * (W342 z u0 a * W342 z u1 b))) =
            wt a b * ((∑ u0, w342 t u0 * W342 z u0 a) * (∑ u1, w342 t u1 * W342 z u1 b)) := by
          intro a b
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun u0 _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun u1 _ => by ring)
        simp_rw [Finset.mul_sum]
        calc ∑ u0, ∑ u1, ∑ a, ∑ b, w342 t u0 * w342 t u1 *
                (wt a b * (W342 z u0 a * W342 z u1 b))
            = ∑ u0, ∑ a, ∑ u1, ∑ b, w342 t u0 * w342 t u1 *
                (wt a b * (W342 z u0 a * W342 z u1 b)) :=
              Finset.sum_congr rfl (fun u0 _ => Finset.sum_comm)
          _ = ∑ a, ∑ u0, ∑ u1, ∑ b, w342 t u0 * w342 t u1 *
                (wt a b * (W342 z u0 a * W342 z u1 b)) := Finset.sum_comm
          _ = ∑ a, ∑ b, ∑ u0, ∑ u1, w342 t u0 * w342 t u1 *
                (wt a b * (W342 z u0 a * W342 z u1 b)) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              calc ∑ u0, ∑ u1, ∑ b, w342 t u0 * w342 t u1 * (wt a b * (W342 z u0 a * W342 z u1 b))
                  = ∑ u0, ∑ b, ∑ u1, w342 t u0 * w342 t u1 *
                      (wt a b * (W342 z u0 a * W342 z u1 b)) :=
                    Finset.sum_congr rfl (fun u0 _ => Finset.sum_comm)
                _ = ∑ b, ∑ u0, ∑ u1, w342 t u0 * w342 t u1 *
                      (wt a b * (W342 z u0 a * W342 z u1 b)) := Finset.sum_comm
          _ = ∑ a, ∑ b,
              wt a b * ((∑ u0, w342 t u0 * W342 z u0 a) * (∑ u1, w342 t u1 * W342 z u1 b)) :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => h2 a b))
          _ = ∑ a, ∑ b, wt a b * v342 t ^ 2 := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
              rw [w342_W_eq_v ht_pos a, w342_W_eq_v ht_pos b, sq]
      · calc ∑ u0 : Fin 3, ∑ u1 : Fin 3, w342 t u0 * w342 t u1 * (eta * z ^ (L342Raw u0 u1))
            = ∑ u0 : Fin 3, ∑ u1 : Fin 3, eta * (w342 t u0 * w342 t u1 * z ^ (L342Raw u0 u1)) :=
              Finset.sum_congr rfl (fun u0 _ => Finset.sum_congr rfl (fun u1 _ => by ring))
          _ = ∑ u0 : Fin 3, eta * ∑ u1 : Fin 3, w342 t u0 * w342 t u1 * z ^ (L342Raw u0 u1) :=
              Finset.sum_congr rfl (fun u0 _ => (Finset.mul_sum _ _ _).symm)
          _ = eta * ∑ u0 : Fin 3, ∑ u1 : Fin 3, w342 t u0 * w342 t u1 * z ^ (L342Raw u0 u1) :=
              (Finset.mul_sum _ _ _).symm
    have hcalc : (∑ a : Fin 3, ∑ b : Fin 3, wt a b) * v342 t ^ 2 +
          eta * ∑ u0 : Fin 3, ∑ u1 : Fin 3, w342 t u0 * w342 t u1 * z ^ (L342Raw u0 u1) =
        v342 t ^ 2 := by
      have hr : ∑ a : Fin 3, ∑ b : Fin 3, wt a b * v342 t ^ 2 =
          (∑ a : Fin 3, ∑ b : Fin 3, wt a b) * v342 t ^ 2 := by simp_rw [← Finset.sum_mul]
      linarith [hsum_eq, hw_row, hlhs_w, hr]
    dsimp [tot]; linarith
  have htot_ub : tot ≤ 1 - (10 : ℝ) ^ (-42 : ℤ) := by
    have hv2_pos : 0 < v342 t ^ 2 := pow_pos (by linarith) 2
    have h1 : (10 : ℝ) ^ (-42 : ℤ) < eta *
        ((∑ i, ∑ j, w342 t i * w342 t j * z ^ (L342Raw i j)) - v342 t ^ 2) := by
      have he : (10 : ℝ) ^ (-42 : ℤ) = eta * (10 : ℝ) ^ (-16 : ℤ) := by dsimp [eta]; norm_num
      rw [he]
      exact mul_lt_mul_of_pos_left hgain_lb heta_pos
    have h2 : tot * v342 t ^ 2 < v342 t ^ 2 - (10 : ℝ) ^ (-42 : ℤ) := by linarith
    have h3 : (10 : ℝ) ^ (-42 : ℤ) ≤ (10 : ℝ) ^ (-42 : ℤ) / v342 t ^ 2 := by
      rw [le_div_iff₀ hv2_pos]
      have hv2_le1 : v342 t ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hv_le_1
      exact mul_le_of_le_one_right (by positivity) hv2_le1
    rw [← lt_div_iff₀ hv2_pos] at h2
    have h4 : (v342 t ^ 2 - (10 : ℝ) ^ (-42 : ℤ)) / v342 t ^ 2 =
        1 - (10 : ℝ) ^ (-42 : ℤ) / v342 t ^ 2 := by field_simp [hv2_pos.ne']
    rw [h4] at h2
    exact le_trans h2.le (sub_le_sub_left h3 1)
  exact ⟨wt, hwt_nn, hrow_sum, htot_ub⟩

private lemma table342_V2_gt_V1_sq {t : ℝ} (ht_lo : 20001 / 20000 ≤ t) (ht_hi : t ≤ 1003 / 1000) :
    V_b table342 1 ((H342 : ℝ) * log2 t) ^ 2 < V_b table342 2 ((H342 : ℝ) * log2 t) := by
  have ht1 : 1 < t := by linarith
  have ht_pos : 0 < t := by linarith
  let z : ℝ := t⁻¹
  have hH_pos : (0 : ℝ) < (H342 : ℝ) := Nat.cast_pos.mpr (by unfold H342; positivity)
  let s : ℝ := (H342 : ℝ) * log2 t
  have hs_nn : 0 ≤ s := mul_nonneg hH_pos.le (log2_nonneg ht1.le)
  have hpow_z : ∀ x : ℝ, (2 : ℝ) ^ (-s * (x / H342)) = z ^ x := fun x => by
    have heq : -s * (x / H342) = log2 t * (-x) := by dsimp [s]; field [hH_pos.ne']
    rw [heq, Real.rpow_mul (by norm_num), two_rpow_log2_eq ht_pos, Real.rpow_neg ht_pos.le,
      Real.inv_rpow ht_pos.le]
  let eta : ℝ := (10 : ℝ) ^ (-26 : ℤ)
  have heta_pos : 0 < eta := by positivity
  obtain ⟨wt, hwt_nn, hrow_sum, htot_ub⟩ := table342_matrix_gap ht_lo ht_hi
  obtain ⟨hv_ge_half, hv_le_1⟩ := table342_v_bounds ht1 ht_hi
  let tot : ℝ := (∑ a : Fin 3, ∑ b : Fin 3, wt a b) + eta
  have htot_pos : 0 < tot := by
    have h1 : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, wt a b :=
      Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hwt_nn a b))
    dsimp [tot]; linarith
  have hV2_lb : v342 t ^ 2 / (1 - (10 : ℝ) ^ (-42 : ℤ)) ≤ V_b table342 2 s := by
    refine le_csInf (ch03_outer_Vb_nonempty table342 2 s) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hbdd : BddAbove { w : ℝ | ∃ l : Word table342.X (2 : ℕ+).1 → ℝ,
        IsUpperVector table342 2 l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
      refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
      calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_nn) (hl.1 u)))
              (hP.1 u))
        _ = 1 := by simpa using hP.2
    let lA : Fin 3 → ℝ :=
      fun x => if x.1 = 0 then 12 / H342 else if x.1 = 1 then 6 / H342 else 9 / H342
    let lB : Fin 3 → ℝ :=
      fun x => if x.1 = 0 then 6 / H342 else if x.1 = 1 then 7 / H342 else 8 / H342
    let lC : Fin 3 → ℝ :=
      fun x => if x.1 = 0 then 6 / H342 else if x.1 = 1 then 9 / H342 else 6 / H342
    let lcol1 : Fin 3 → Fin 3 → ℝ := fun j x =>
      if j.1 = 0 then lA x else if j.1 = 1 then lB x else lC x
    have hlcol1 : ∀ j : Fin 3, IsUpperVector table342 1 (fun u => lcol1 j (u 0)) := fun j => by
      fin_cases j
      · convert table342_one_letter_strategy (1 / 4) (2 / 5) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) using 1
        ext u
        obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
        dsimp [lcol1]; rw [hx0]; fin_cases x0 <;> (dsimp [lA]; norm_num)
      · convert table342_one_letter_strategy (1 / 8) (7 / 15) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) using 1
        ext u
        obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
        dsimp [lcol1]; rw [hx0]; fin_cases x0 <;> (dsimp [lB]; norm_num)
      · convert table342_one_letter_strategy 0 (3 / 5) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) using 1
        ext u
        obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
        dsimp [lcol1]; rw [hx0]; fin_cases x0 <;> (dsimp [lC]; norm_num)
    let lprod : Fin 3 → Fin 3 → Word table342.X (2 : ℕ+).1 → ℝ := fun a b u =>
      lcol1 a (u 0) + lcol1 b (u 1)
    have hlprod_uv : ∀ a b : Fin 3, IsUpperVector table342 2 (lprod a b) := by
      intro a b
      have ha1 := (isUpperVector_one_iff table342 (lcol1 a)).mp (hlcol1 a)
      have hb1 := (isUpperVector_one_iff table342 (lcol1 b)).mp (hlcol1 b)
      have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by erw [pnat_two_val, Nat.cast_two]
      refine ⟨fun u => add_nonneg (ha1.1 (u 0)).1 (hb1.1 (u 1)).1,
        fun u => by rw [h2_eq]; linarith [(ha1.1 (u 0)).2, (hb1.1 (u 1)).2], fun μ hμ => ?_⟩
      rw [ch03_sum_fin2 pnat_two_val]
      have h0eq : (⟨0, by rw [pnat_two_val]; decide⟩ : Fin (2 : ℕ+).1) = 0 :=
        Fin.ext (by simp [pnat_two_val])
      have h1eq : (⟨1, by rw [pnat_two_val]; decide⟩ : Fin (2 : ℕ+).1) = 1 :=
        Fin.ext (by simp [pnat_two_val])
      rw [h0eq, h1eq]
      have hg0 := ha1.2 _ (marginal_isProbDist hμ 0)
      have hg1 := hb1.2 _ (marginal_isProbDist hμ 1)
      have hs0 : (∑ x : Fin table342.X, (∑ u, if u 0 = x then μ u else 0) * lcol1 a x) =
          ∑ u, μ u * lcol1 a (u 0) := by
        classical
        calc _ = ∑ x : Fin table342.X, ∑ u, if u 0 = x then μ u * lcol1 a x else 0 := by
              refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun u _ => by
                split_ifs with h
                · rcases h.symm with rfl; rfl
                · exact zero_mul _)
          _ = ∑ u, ∑ x : Fin table342.X, if u 0 = x then μ u * lcol1 a x else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun u _ => by simp)
      have hs1 : (∑ x : Fin table342.X, (∑ u, if u 1 = x then μ u else 0) * lcol1 b x) =
          ∑ u, μ u * lcol1 b (u 1) := by
        classical
        calc _ = ∑ x : Fin table342.X, ∑ u, if u 1 = x then μ u * lcol1 b x else 0 := by
              refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun u _ => by
                split_ifs with h
                · rcases h.symm with rfl; rfl
                · exact zero_mul _)
          _ = ∑ u, ∑ x : Fin table342.X, if u 1 = x then μ u * lcol1 b x else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun u _ => by simp)
      simp_rw [lprod, mul_add, Finset.sum_add_distrib]; linarith only [hg0, hg1, hs0, hs1]
    let lJ : Word table342.X (2 : ℕ+).1 → ℝ := fun u => (L342Raw (u 0) (u 1) : ℝ) / H342
    have hlJ : IsUpperVector table342 2 lJ := table342_joint_upperVector
    let Ea : Fin 3 → Fin 3 → ℝ := fun a b => ∑ u, P u * (2 : ℝ) ^ (-s * lprod a b u)
    let EJ : ℝ := ∑ u, P u * (2 : ℝ) ^ (-s * lJ u)
    have hE_ub : ∀ a b, Ea a b ≤ sSup { w : ℝ | ∃ l : Word table342.X (2 : ℕ+).1 → ℝ,
        IsUpperVector table342 2 l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := fun a b =>
      le_csSup hbdd ⟨lprod a b, hlprod_uv a b, rfl⟩
    have hEJ_ub : EJ ≤ sSup { w : ℝ | ∃ l : Word table342.X (2 : ℕ+).1 → ℝ,
        IsUpperVector table342 2 l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } :=
      le_csSup hbdd ⟨lJ, hlJ, rfl⟩
    have hsum_P : (∑ a : Fin 3, ∑ b : Fin 3, wt a b * Ea a b) + eta * EJ = v342 t ^ 2 := by
      have hterm : ∀ u : Word table342.X (2 : ℕ+).1,
          (∑ a : Fin 3, ∑ b : Fin 3, wt a b * (2 : ℝ) ^ (-s * lprod a b u)) +
            eta * (2 : ℝ) ^ (-s * lJ u) = v342 t ^ 2 := by
        intro u
        have hp_ab : ∀ a b : Fin 3, (2 : ℝ) ^ (-s * lprod a b u) =
            W342 z (u 0) a * W342 z (u 1) b := fun a b => by
          dsimp [lprod]
          have h1 : ∀ c x : Fin 3, (2 : ℝ) ^ (-s * lcol1 c x) = W342 z x c := fun c x => by
            fin_cases c <;> fin_cases x <;> dsimp [lcol1, lA, lB, lC, W342]
            all_goals (rw [hpow_z, ← Real.rpow_natCast]; norm_num)
          rw [mul_add, Real.rpow_add (by norm_num), h1 a (u 0), h1 b (u 1)]
        have hp_J : (2 : ℝ) ^ (-s * lJ u) = z ^ (L342Raw (u 0) (u 1)) := by
          dsimp [lJ]; rw [hpow_z, Real.rpow_natCast]
        simp_rw [hp_ab, hp_J]
        exact hrow_sum (u 0) (u 1)
      have hswap : (∑ a : Fin 3, ∑ b : Fin 3, wt a b * ∑ u : Word table342.X (2 : ℕ+).1,
            P u * (2 : ℝ) ^ (-s * lprod a b u)) =
          ∑ u : Word table342.X (2 : ℕ+).1, P u *
            ∑ a : Fin 3, ∑ b : Fin 3, wt a b * (2 : ℝ) ^ (-s * lprod a b u) := by
        calc (∑ a : Fin 3, ∑ b : Fin 3, wt a b * ∑ u : Word table342.X (2 : ℕ+).1,
                P u * (2 : ℝ) ^ (-s * lprod a b u))
            = ∑ a : Fin 3, ∑ b : Fin 3, ∑ u : Word table342.X (2 : ℕ+).1,
                wt a b * (P u * (2 : ℝ) ^ (-s * lprod a b u)) := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
              rw [Finset.mul_sum]
          _ = ∑ a : Fin 3, ∑ u : Word table342.X (2 : ℕ+).1, ∑ b : Fin 3,
                wt a b * (P u * (2 : ℝ) ^ (-s * lprod a b u)) :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = ∑ u : Word table342.X (2 : ℕ+).1, ∑ a : Fin 3, ∑ b : Fin 3,
                wt a b * (P u * (2 : ℝ) ^ (-s * lprod a b u)) := Finset.sum_comm
          _ = ∑ u : Word table342.X (2 : ℕ+).1, P u *
                ∑ a : Fin 3, ∑ b : Fin 3, wt a b * (2 : ℝ) ^ (-s * lprod a b u) := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun b _ => by ring)
      calc (∑ a, ∑ b, wt a b * ∑ u, P u * (2 : ℝ) ^ (-s * lprod a b u)) +
            eta * ∑ u, P u * (2 : ℝ) ^ (-s * lJ u)
          = (∑ u : Word table342.X (2 : ℕ+).1, P u *
                ∑ a : Fin 3, ∑ b : Fin 3, wt a b * (2 : ℝ) ^ (-s * lprod a b u)) +
              ∑ u : Word table342.X (2 : ℕ+).1, P u * (eta * (2 : ℝ) ^ (-s * lJ u)) := by
            rw [hswap, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl (fun u _ => by ring)
        _ = ∑ u, P u * ((∑ a, ∑ b, wt a b * (2 : ℝ) ^ (-s * lprod a b u)) +
              eta * (2 : ℝ) ^ (-s * lJ u)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun u _ => by ring)
        _ = ∑ u, P u * v342 t ^ 2 := Finset.sum_congr rfl (fun u _ => by rw [hterm u])
        _ = v342 t ^ 2 := by rw [← Finset.sum_mul, hP.2, one_mul]
    let S_sup := sSup { w : ℝ | ∃ l : Word table342.X 2 → ℝ, IsUpperVector table342 2 l ∧
      w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) }
    have hS_mul : v342 t ^ 2 ≤ tot * S_sup := by
      rw [← hsum_P]
      calc (∑ a, ∑ b, wt a b * Ea a b) + eta * EJ
          ≤ (∑ a, ∑ b, wt a b * S_sup) + eta * S_sup :=
            add_le_add (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
              mul_le_mul_of_nonneg_left (hE_ub a b) (hwt_nn a b))))
              (mul_le_mul_of_nonneg_left hEJ_ub heta_pos.le)
        _ = tot * S_sup := by dsimp [tot]; simp_rw [← Finset.sum_mul]; ring
    have hle1 : v342 t ^ 2 / tot ≤ S_sup := (div_le_iff₀ htot_pos).mpr (by linarith)
    exact le_trans (div_le_div_of_nonneg_left (by positivity) htot_pos htot_ub) hle1
  have hV1 := (table342_V1_bounds ht1 ht_hi).2
  have hgap : (v342 t + 6072 / (H342 : ℝ)) ^ 2 < v342 t ^ 2 / (1 - (10 : ℝ) ^ (-42 : ℤ)) := by
    have h_eps : (6072 / (H342 : ℝ)) ≤ (10 : ℝ) ^ (-46 : ℤ) := by
      unfold H342; norm_num
    have h_sq_diff : (v342 t + 6072 / (H342 : ℝ)) ^ 2 ≤ v342 t ^ 2 + 3 * (10 : ℝ) ^ (-46 : ℤ) := by
      have h1 : 0 ≤ 6072 / (H342 : ℝ) := by positivity
      have h2 : (6072 / (H342 : ℝ)) ^ 2 ≤ (10 : ℝ) ^ (-46 : ℤ) := by
        calc (6072 / (H342 : ℝ)) ^ 2 ≤ ((10 : ℝ) ^ (-46 : ℤ)) ^ 2 :=
              pow_le_pow_left₀ h1 h_eps 2
          _ ≤ (10 : ℝ) ^ (-46 : ℤ) := by norm_num
      nlinarith [hv_le_1, h_eps, h2]
    have hv2_ge : (1 / 4 : ℝ) < v342 t ^ 2 := by nlinarith [hv_ge_half]
    have hdenom : 0 < 1 - (10 : ℝ) ^ (-42 : ℤ) := by norm_num
    rw [lt_div_iff₀ hdenom]
    nlinarith [h_sq_diff, hv2_ge]
  have hV1_nn : 0 ≤ V_b table342 1 s := (V_b_pos table342 1 hs_nn).le
  have hV1_sq : V_b table342 1 s ^ 2 ≤ (v342 t + 6072 / (H342 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hV1_nn hV1 2
  exact lt_of_le_of_lt hV1_sq (lt_of_lt_of_le hgap hV2_lb)

private def v342Q (t : ℚ) : ℚ :=
  let z := t⁻¹
  let S := (t - 1) / (1 + z ^ 3) + t + 1
  z ^ 6 * (1 - (t / S) * (1 - z ^ 3))

private lemma v342_eq_cast (t : ℚ) (_ht : 0 < t) : v342 (t : ℝ) = (v342Q t : ℝ) := by
  dsimp [v342, v342Q]
  push_cast
  rfl

private lemma h6072_lt_2_150 : 6072 * 2 ^ 150 < H342 := by decide

private def num342Pos : ℕ := 4033171568216458729
private def den342Pos : ℕ := 4039189540810486000
private def num342Neg : ℕ :=
  2862358821571692661645837979900235205597015471297393158705129292814500220566012001
private def den342Neg : ℕ :=
  2863787495794896506693023225651123393479081408900068355866624000000000000000000000

private lemma pow_check_342_pos :
    fpBase * 1000 ^ 249 < powDn (natDivDn num342Pos den342Pos) 500 * 1003 ^ 249 := by
  decide

private lemma pow_check_342_neg :
    powUp (natDivUp num342Neg den342Neg) 500 * 1001 ^ 249 * 20001 <
      fpBase * 1000 ^ 249 * 20000 := by
  decide

private lemma v342_500_pos :
    let t_p : ℝ := 1003 / 1000
    1 < v342 t_p ^ 500 * t_p ^ 3749 := by
  intro t_p
  let r : ℚ := v342Q (1003 / 1000) * (1003 / 1000) ^ 7
  have hr_eq : r = (num342Pos : ℚ) / (den342Pos : ℚ) := by
    dsimp [r, v342Q, num342Pos, den342Pos]; norm_num
  have hdn := powDn_nat_spec (a := num342Pos) (b := den342Pos) (by decide) 500
  rw [← hr_eq] at hdn
  have hchk :
      (1 : ℚ) < ((powDn (natDivDn num342Pos den342Pos) 500 : ℚ) / fpBase) *
        (1003 / 1000) ^ 249 := by
    have hfp : (0 : ℚ) < fpBase := Nat.cast_pos.mpr fpBase_pos
    have hnat : (fpBase * 1000 ^ 249 : ℚ) <
        (powDn (natDivDn num342Pos den342Pos) 500 : ℚ) * 1003 ^ 249 := by
      exact_mod_cast pow_check_342_pos
    rw [div_pow, div_mul_div_comm, lt_div_iff₀ (by positivity)]
    linarith
  have hq : (1 : ℚ) < r ^ 500 * (1003 / 1000) ^ 249 :=
    lt_of_lt_of_le hchk (mul_le_mul_of_nonneg_right hdn (by positivity))
  have hR : (1 : ℝ) < (r : ℝ) ^ 500 * ((1003 / 1000 : ℚ) : ℝ) ^ 249 := by exact_mod_cast hq
  have heq : (r : ℝ) ^ 500 * ((1003 / 1000 : ℚ) : ℝ) ^ 249 = v342 t_p ^ 500 * t_p ^ 3749 := by
    have hv := v342_eq_cast (1003 / 1000) (by norm_num)
    have htp : t_p = ((1003 / 1000 : ℚ) : ℝ) := by norm_num [t_p]
    rw [htp, hv]
    dsimp [r]
    push_cast
    rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
  rwa [heq] at hR

private lemma v342Q_1001_val :
    v342Q (1001 / 1000) =
      2005509510507503000500000000000000000 / 2020598290593883980814500220566012001 := by
  dsimp [v342Q]; norm_num

private lemma v342_500_neg_6072 :
    let t_m : ℝ := 1001 / 1000
    let t_n : ℝ := 20001 / 20000
    (v342 t_m + 6072 / (H342 : ℝ)) ^ 500 * t_m ^ 3749 * t_n < 1 := by
  intro t_m t_n
  have h6072_eps : (6072 : ℝ) / (H342 : ℝ) < 1 / (2 : ℝ) ^ 150 := by
    have hq : (6072 * 2 ^ 150 : ℝ) < (H342 : ℝ) := by exact_mod_cast h6072_lt_2_150
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  let r : ℚ := (v342Q (1001 / 1000) + 1 / 2 ^ 150) * (1001 / 1000) ^ 7
  have hr_eq : r = (num342Neg : ℚ) / (den342Neg : ℚ) := by
    let vqn : ℕ := 2005509510507503000500000000000000000
    let vqd : ℕ := 2020598290593883980814500220566012001
    have hvq : v342Q (1001 / 1000) = (vqn : ℚ) / (vqd : ℚ) := by
      dsimp [vqn, vqd]; exact_mod_cast v342Q_1001_val
    dsimp [r]
    rw [hvq, div_pow, div_add_div _ _ (by positivity) (by positivity), mul_one,
      div_mul_div_comm, div_eq_div_iff (by positivity) (by dsimp [den342Neg]; positivity)]
    exact_mod_cast (by
      decide : (vqn * 2 ^ 150 + vqd) * 1001 ^ 7 * den342Neg =
        num342Neg * (vqd * 2 ^ 150 * 1000 ^ 7))
  have hup := powUp_nat_spec (a := num342Neg) (b := den342Neg) (by decide) 500
  rw [← hr_eq] at hup
  have hchk :
      ((powUp (natDivUp num342Neg den342Neg) 500 : ℚ) / fpBase) *
        (1001 / 1000) ^ 249 * (20001 / 20000) < 1 := by
    have hfp : (0 : ℚ) < fpBase := Nat.cast_pos.mpr fpBase_pos
    have hnat : ((powUp (natDivUp num342Neg den342Neg) 500 : ℚ) * 1001 ^ 249 * 20001) <
        (fpBase * 1000 ^ 249 * 20000 : ℚ) := by
      exact_mod_cast pow_check_342_neg
    rw [div_pow, div_mul_div_comm, div_mul_div_comm, div_lt_one (by positivity)]
    linarith
  have hq : r ^ 500 * (1001 / 1000) ^ 249 * (20001 / 20000) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hup (by positivity))
      (by positivity)) hchk
  have hR : (r : ℝ) ^ 500 * ((1001 / 1000 : ℚ) : ℝ) ^ 249 * ((20001 / 20000 : ℚ) : ℝ) < 1 := by
    exact_mod_cast hq
  have hv_tm : v342 t_m = (v342Q (1001 / 1000) : ℝ) := by
    have htm_cast : t_m = ((1001 / 1000 : ℚ) : ℝ) := by norm_num [t_m]
    rw [htm_cast]
    exact v342_eq_cast (1001 / 1000) (by norm_num)
  have htm_nn : 0 ≤ v342 t_m + 6072 / (H342 : ℝ) := by
    refine add_nonneg ?_ (by positivity)
    have hq_nn : (0 : ℚ) ≤ v342Q (1001 / 1000) := by rw [v342Q_1001_val]; positivity
    rw [hv_tm]; exact_mod_cast hq_nn
  have hmono : (v342 t_m + 6072 / (H342 : ℝ)) ^ 500 ≤
      (v342 t_m + 1 / (2 : ℝ) ^ 150) ^ 500 :=
    pow_le_pow_left₀ htm_nn (by linarith) 500
  have heq : (r : ℝ) ^ 500 * ((1001 / 1000 : ℚ) : ℝ) ^ 249 * ((20001 / 20000 : ℚ) : ℝ) =
      (v342 t_m + 1 / (2 : ℝ) ^ 150) ^ 500 * t_m ^ 3749 * t_n := by
    have htm_cast : t_m = ((1001 / 1000 : ℚ) : ℝ) := by norm_num [t_m]
    have htn_cast : t_n = ((20001 / 20000 : ℚ) : ℝ) := by norm_num [t_n]
    rw [hv_tm, htm_cast, htn_cast]
    dsimp [r]
    push_cast
    rw [mul_pow, ← pow_mul, mul_assoc (_ ^ 500), ← pow_add, show 7 * 500 + 249 = 3749 by decide]
  rw [heq] at hR
  have hmul : (v342 t_m + 6072 / (H342 : ℝ)) ^ 500 * t_m ^ 3749 * t_n ≤
      (v342 t_m + 1 / (2 : ℝ) ^ 150) ^ 500 * t_m ^ 3749 * t_n := by
    gcongr
  exact lt_of_le_of_lt hmul hR

private lemma v342_500_inequalities :
    let t_p : ℝ := 1003 / 1000
    let t_m : ℝ := 1001 / 1000
    let t_n : ℝ := 20001 / 20000
    1 < v342 t_p ^ 500 * t_p ^ 3749 ∧
    (v342 t_m + 6036 / (H342 : ℝ)) ^ 500 * t_m ^ 3749 * t_n < 1 ∧
    (v342 t_m + 6072 / (H342 : ℝ)) ^ 500 * t_m ^ 3749 * t_n < 1 := by
  intro t_p t_m t_n
  have h1 : 1 < v342 t_p ^ 500 * t_p ^ 3749 := v342_500_pos
  have h3 : (v342 t_m + 6072 / (H342 : ℝ)) ^ 500 * t_m ^ 3749 * t_n < 1 := v342_500_neg_6072
  have h2 : (v342 t_m + 6036 / (H342 : ℝ)) ^ 500 * t_m ^ 3749 * t_n < 1 := by
    have hle : v342 t_m + 6036 / (H342 : ℝ) ≤ v342 t_m + 6072 / (H342 : ℝ) := by gcongr; norm_num
    have hv_tm : v342 t_m = (v342Q (1001 / 1000) : ℝ) := by
      have htm_cast : t_m = ((1001 / 1000 : ℚ) : ℝ) := by norm_num [t_m]
      rw [htm_cast]
      exact v342_eq_cast (1001 / 1000) (by norm_num)
    have hnn : 0 ≤ v342 t_m + 6036 / (H342 : ℝ) := by
      refine add_nonneg ?_ (by positivity)
      have hq_nn : (0 : ℚ) ≤ v342Q (1001 / 1000) := by rw [v342Q_1001_val]; positivity
      rw [hv_tm]; exact_mod_cast hq_nn
    have hpow := pow_le_pow_left₀ hnn hle 500
    have hmul : (v342 t_m + 6036 / (H342 : ℝ)) ^ 500 * t_m ^ 3749 * t_n ≤
        (v342 t_m + 6072 / (H342 : ℝ)) ^ 500 * t_m ^ 3749 * t_n := by gcongr
    exact lt_of_le_of_lt hmul h3
  exact ⟨h1, h2, h3⟩

private lemma table342_lmid_upper :
    let l1 : Fin 3 → ℝ := fun x =>
      if x.1 = 0 then (6 : ℝ) / H342 else if x.1 = 1 then (15 / 2 : ℝ) / H342
      else (15 / 2 : ℝ) / H342
    IsUpperVector table342 2 (fun u : Word table342.X (2 : ℕ+).1 => l1 (u 0) + l1 (u 1)) := by
  intro l1
  have hl1 : IsUpperVector table342 1 (fun u : Word table342.X 1 => l1 (u 0)) := by
    convert table342_one_letter_strategy (1 / 16) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) using 1
    ext u
    obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
    rw [hx0]
    fin_cases x0 <;> (dsimp only [l1]; norm_num)
  have hm1 := (isUpperVector_one_iff table342 l1).mp hl1
  have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by exact_mod_cast pnat_two_val
  refine ⟨fun u => add_nonneg (hm1.1 (u 0)).1 (hm1.1 (u 1)).1,
    fun u => by rw [h2_eq]; linarith only [(hm1.1 (u 0)).2, (hm1.1 (u 1)).2], fun μ hμ => ?_⟩
  rw [ch03_sum_fin2 pnat_two_val]
  have h0eq : (⟨0, by rw [pnat_two_val]; decide⟩ : Fin (2 : ℕ+).1) = 0 :=
    Fin.ext (by simp [pnat_two_val])
  have h1eq : (⟨1, by rw [pnat_two_val]; decide⟩ : Fin (2 : ℕ+).1) = 1 :=
    Fin.ext (by simp [pnat_two_val])
  rw [h0eq, h1eq]
  have hg0 := hm1.2 _ (marginal_isProbDist hμ 0)
  have hg1 := hm1.2 _ (marginal_isProbDist hμ 1)
  have hs0 : (∑ x : Fin table342.X, (∑ u, if u 0 = x then μ u else 0) * l1 x) =
      ∑ u, μ u * l1 (u 0) := by
    classical
    calc _ = ∑ x : Fin table342.X, ∑ u, if u 0 = x then μ u * l1 x else 0 := by
          refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun u _ => by by_cases h : u 0 = x <;> simp [h])
      _ = ∑ u, ∑ x : Fin table342.X, if u 0 = x then μ u * l1 x else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun u _ => by simp)
  have hs1 : (∑ x : Fin table342.X, (∑ u, if u 1 = x then μ u else 0) * l1 x) =
      ∑ u, μ u * l1 (u 1) := by
    classical
    calc _ = ∑ x : Fin table342.X, ∑ u, if u 1 = x then μ u * l1 x else 0 := by
          refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun u _ => by by_cases h : u 1 = x <;> simp [h])
      _ = ∑ u, ∑ x : Fin table342.X, if u 1 = x then μ u * l1 x else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun u _ => by simp)
  simp_rw [mul_add, Finset.sum_add_distrib]
  linarith only [hg0, hg1, hs0, hs1]

private lemma table342_D_le_half : (D342 : ℝ) ≤ 1 / 2 := by
  have hH2 : (200 : ℕ) ≤ H342 := by
    unfold H342
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by norm_num : 3 ≤ 50))
  have hH2R : (200 : ℝ) ≤ H342 := by exact_mod_cast hH2
  dsimp [D342, d342]; push_cast
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith only [hH2R]

private lemma table342_f2_cont {sn sp : ℝ} (hsn_pos : 0 < sn) (hD0 : 0 ≤ D342) :
    ContinuousOn (fun s => (C_b table342 2 s - s * 2 * (D342 : ℝ)) / 2) (Set.Icc sn sp) := by
  rw [Metric.continuousOn_iff]
  intro s0 hs0 ε hε
  refine ⟨ε / 4, by linarith only [hε], fun s hs hdist => ?_⟩
  have hs0_nn : 0 ≤ s0 := le_trans hsn_pos.le hs0.1
  have hs_nn : 0 ≤ s := le_trans hsn_pos.le hs.1
  have hC_diff : |C_b table342 2 s - C_b table342 2 s0| ≤ 2 * |s - s0| := by
    rcases le_total s s0 with hle | hle
    · obtain ⟨h0, h1⟩ := C_b_mono_and_lipschitz table342 2 hs_nn hle
      erw [pnat_two_val, Nat.cast_two] at h1
      rw [abs_of_nonpos (by linarith only [h0]), abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith only [h1]
    · obtain ⟨h0, h1⟩ := C_b_mono_and_lipschitz table342 2 hs0_nn hle
      erw [pnat_two_val, Nat.cast_two] at h1
      rw [abs_of_nonneg (by linarith only [h0]), abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [h1]
  have hD_le1 : (D342 : ℝ) ≤ 1 / 2 := table342_D_le_half
  have hD_nn : 0 ≤ (D342 : ℝ) := Rat.cast_nonneg.mpr hD0
  have hf_diff :
      |(C_b table342 2 s - s * 2 * (D342 : ℝ)) / 2 -
        (C_b table342 2 s0 - s0 * 2 * (D342 : ℝ)) / 2| ≤ (3 / 2 : ℝ) * |s - s0| := by
    have heq :
        (C_b table342 2 s - s * 2 * (D342 : ℝ)) / 2 -
          (C_b table342 2 s0 - s0 * 2 * (D342 : ℝ)) / 2 =
        (C_b table342 2 s - C_b table342 2 s0) / 2 - (s - s0) * (D342 : ℝ) := by ring
    rw [heq]
    have h1 := abs_sub_le ((C_b table342 2 s - C_b table342 2 s0) / 2) 0 ((s - s0) * (D342 : ℝ))
    rw [sub_zero, zero_sub, abs_neg] at h1
    have h2 : |(C_b table342 2 s - C_b table342 2 s0) / 2| ≤ |s - s0| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hC_diff]
    have h3 : |(s - s0) * (D342 : ℝ)| ≤ (1 / 2 : ℝ) * |s - s0| := by
      rw [abs_mul, abs_of_nonneg hD_nn, mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hD_le1 (abs_nonneg _)
    linarith only [h1, h2, h3]
  rw [Real.dist_eq] at hdist ⊢
  linarith only [hf_diff, hdist, hε]

/-- The `3 × 4 × 2` minimal-action separation theorem (§11.3):
`R_J ≤ R_2/2 < R_1` at `H = 10^50`, `d = 3749/500`, without expanding 500th powers of `H`. -/
theorem witness_3x4x2_minimal_action :
    let t_p : ℝ := 1003 / 1000
    let t_m : ℝ := 1001 / 1000
    let t_n : ℝ := 20001 / 20000
    (v342 t_m + 6036 / (H342 : ℝ)) ^ 500 * t_m ^ 3749 * t_n < 1 ∧
    (∀ t : ℝ, t_n ≤ t → t ≤ t_p →
      V_b table342 1 ((H342 : ℝ) * log2 t) ^ 2 < V_b table342 2 ((H342 : ℝ) * log2 t)) ∧
    R_J table342 D342 (by norm_num [D342, d342, H342]) ≤
      R_b table342 2 D342 / 2 ∧
    R_b table342 2 D342 / 2 < R_b table342 1 D342 := by
  intro t_p t_m t_n
  have hH_pos : (0 : ℝ) < (H342 : ℝ) := Nat.cast_pos.mpr (by unfold H342; positivity)
  have hD_pos : 0 < D342 := by unfold D342 d342 H342; positivity
  have hD0 : 0 ≤ D342 := hD_pos.le
  obtain ⟨hpos_500, hneg_6036, hneg_6072⟩ := v342_500_inequalities
  have hV2_int : ∀ t : ℝ, t_n ≤ t → t ≤ t_p →
      V_b table342 1 ((H342 : ℝ) * log2 t) ^ 2 < V_b table342 2 ((H342 : ℝ) * log2 t) :=
    fun t hlo hhi => table342_V2_gt_V1_sq hlo hhi
  have hRJ_le : R_J table342 D342 hD0 ≤ R_b table342 2 D342 / 2 :=
    R_J_le_R_b_div table342 2 hD_pos
  have hR1_gt : log2 t_n / 500 < R_b table342 1 D342 := by
    let sm : ℝ := (H342 : ℝ) * log2 t_m
    have hsm_nn : 0 ≤ sm := mul_nonneg hH_pos.le (log2_nonneg (by norm_num [t_m]))
    have hV1_ub := (table342_V1_bounds (by norm_num [t_m] : 1 < t_m)
      (by norm_num [t_m] : t_m ≤ 1003 / 1000)).2
    have hpow_neg : (V_b table342 1 sm) ^ 500 * t_m ^ 3749 * t_n < 1 := by
      have hV1_nn : 0 ≤ V_b table342 1 sm := (V_b_pos table342 1 hsm_nn).le
      have hpow := pow_le_pow_left₀ hV1_nn hV1_ub 500
      have hmul : V_b table342 1 sm ^ 500 * t_m ^ 3749 * t_n ≤
          (v342 t_m + 6072 / (H342 : ℝ)) ^ 500 * t_m ^ 3749 * t_n := by gcongr
      exact lt_of_le_of_lt hmul hneg_6072
    have hlog := log2_le_log2 (by
      have hV1_pos : 0 < V_b table342 1 sm := V_b_pos table342 1 hsm_nn
      positivity) hpow_neg.le
    have hlog_lt : log2 ((V_b table342 1 sm) ^ 500 * t_m ^ 3749 * t_n) < 0 := by
      unfold log2
      exact div_neg_of_neg_of_pos (Real.log_neg (by
        have hV1_pos : 0 < V_b table342 1 sm := V_b_pos table342 1 hsm_nn
        positivity) hpow_neg) log_two_pos
    rw [log2_mul_add (by have := V_b_pos table342 1 hsm_nn; positivity) (by norm_num [t_n]),
      log2_mul_add (pow_pos (V_b_pos table342 1 hsm_nn) 500) (by norm_num [t_m]),
      log2_pow_eq (V_b_pos table342 1 hsm_nn) 500,
      log2_pow_eq (by norm_num [t_m]) 3749] at hlog_lt
    simp only [Nat.cast_ofNat] at hlog_lt
    have hD_eq : (D342 : ℝ) = 3749 / (500 * (H342 : ℝ)) := by
      dsimp [D342, d342]; push_cast; rw [div_div]
    have hobj_gt : log2 t_n / 500 < C_b table342 1 sm - sm * ((1 : ℕ+) : ℕ) * (D342 : ℝ) := by
      have h1_coe : (((1 : ℕ+) : ℕ) : ℝ) = 1 := by exact_mod_cast (by decide : ((1 : ℕ+) : ℕ) = 1)
      have hcancel : sm * ((1 : ℕ+) : ℕ) * (D342 : ℝ) = 3749 * log2 t_m / 500 := by
        rw [h1_coe, mul_one, hD_eq]; dsimp [sm]; field_simp [hH_pos.ne']
      rw [hcancel]
      unfold C_b
      linarith only [hlog_lt]
    have hR1_mem : C_b table342 1 sm - sm * ((1 : ℕ+) : ℕ) * (D342 : ℝ) ≤
        R_b table342 1 D342 :=
      le_csSup (R_b_set_bddAbove table342 1 hD0) ⟨sm, hsm_nn, rfl⟩
    linarith
  have hobj2_le_zero : ∀ {s : ℝ}, (H342 : ℝ) * log2 t_p ≤ s →
      C_b table342 2 s - s * ((2 : ℕ+) : ℕ) * (D342 : ℝ) ≤ 0 := by
    intro s hs_ge
    let sp : ℝ := (H342 : ℝ) * log2 t_p
    have hsp_pos : 0 < sp := mul_pos hH_pos (by
      unfold log2; exact div_pos (Real.log_pos (by norm_num [t_p])) log_two_pos)
    have hv_tp_pos : 0 < v342 t_p := by
      have htp : t_p = ((1003 / 1000 : ℚ) : ℝ) := by norm_num [t_p]
      rw [htp, v342_eq_cast (1003 / 1000) (by norm_num)]; dsimp [v342Q]; norm_num
    have hV1_sp := (table342_V1_bounds (by norm_num [t_p] : 1 < t_p) le_rfl).1
    have hV2_sp : v342 t_p ^ 2 ≤ V_b table342 2 sp := by
      have h1 : V_b table342 1 sp ^ 2 ≤ V_b table342 2 sp :=
        (hV2_int t_p (by norm_num [t_n, t_p]) le_rfl).le
      exact le_trans (pow_le_pow_left₀ hv_tp_pos.le hV1_sp 2) h1
    have hC2_sp : C_b table342 2 sp ≤ 2 * (-log2 (v342 t_p)) := by
      unfold C_b
      have hlog := log2_le_log2 (pow_pos hv_tp_pos 2) hV2_sp
      rw [log2_pow_eq hv_tp_pos 2, Nat.cast_two] at hlog
      linarith
    have hobj_sp : C_b table342 2 sp - sp * ((2 : ℕ+) : ℕ) * (D342 : ℝ) < 0 := by
      have hlog_pos := Real.log_pos hpos_500
      have hlog2_pos : 0 < log2 (v342 t_p ^ 500 * t_p ^ 3749) :=
        div_pos hlog_pos log_two_pos
      rw [log2_mul_add (pow_pos hv_tp_pos 500) (by norm_num [t_p]),
        log2_pow_eq hv_tp_pos 500,
        log2_pow_eq (by norm_num [t_p]) 3749] at hlog2_pos
      simp only [Nat.cast_ofNat] at hlog2_pos
      have hD_eq : (D342 : ℝ) = 3749 / (500 * (H342 : ℝ)) := by
        dsimp [D342, d342]; push_cast; rw [div_div]
      have h2_coe : (((2 : ℕ+) : ℕ) : ℝ) = 2 := by exact_mod_cast (by decide : ((2 : ℕ+) : ℕ) = 2)
      have hcancel : sp * ((2 : ℕ+) : ℕ) * (D342 : ℝ) = 2 * (3749 * log2 t_p / 500) := by
        rw [h2_coe, hD_eq]; dsimp [sp]; field [hH_pos.ne']
      rw [hcancel]
      linarith only [hlog2_pos, hC2_sp]
    have hV2_rpow : V_b table342 2 sp ^ (s / sp) ≤ V_b table342 2 s :=
      V_b_rpow_le table342 hsp_pos hs_ge
    have hC2_le : C_b table342 2 s ≤ (s / sp) * C_b table342 2 sp := by
      unfold C_b
      have hlog := log2_le_log2 (Real.rpow_pos_of_pos (V_b_pos table342 2 hsp_pos.le) _) hV2_rpow
      rw [log2_rpow_eq (V_b_pos table342 2 hsp_pos.le)] at hlog
      linarith
    have hs_nn : 0 ≤ s := le_trans hsp_pos.le hs_ge
    have hmul : C_b table342 2 s - s * ((2 : ℕ+) : ℕ) * (D342 : ℝ) ≤
        (s / sp) * (C_b table342 2 sp - sp * ((2 : ℕ+) : ℕ) * (D342 : ℝ)) := by
      have h1 : (s / sp) * (sp * ((2 : ℕ+) : ℕ) * (D342 : ℝ)) =
          s * ((2 : ℕ+) : ℕ) * (D342 : ℝ) := by
        field_simp [hsp_pos.ne']
      linarith
    exact le_trans hmul
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs_nn hsp_pos.le) hobj_sp.le)
  have hobj2_lo : ∀ {s : ℝ}, 0 ≤ s → s ≤ (H342 : ℝ) * log2 t_n →
      (C_b table342 2 s - s * ((2 : ℕ+) : ℕ) * (D342 : ℝ)) / 2 ≤ log2 t_n / 500 := by
    intro s hs hs_le
    let lmid : Word table342.X (2 : ℕ+).1 → ℝ := fun u =>
      (if (u 0).1 = 0 then (6 : ℝ) / H342 else if (u 0).1 = 1 then (15 / 2 : ℝ) / H342
        else (15 / 2 : ℝ) / H342) +
      (if (u 1).1 = 0 then (6 : ℝ) / H342 else if (u 1).1 = 1 then (15 / 2 : ℝ) / H342
        else (15 / 2 : ℝ) / H342)
    have hmax_le : ∀ u : Word table342.X (2 : ℕ+).1, lmid u ≤ 15 / (H342 : ℝ) := fun u => by
      dsimp [lmid]
      have h0 : (if (u 0).1 = 0 then (6 : ℝ) / H342 else if (u 0).1 = 1 then (15 / 2 : ℝ) / H342
          else (15 / 2 : ℝ) / H342) ≤ (15 / 2 : ℝ) / H342 := by
        obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
        rw [hx0]
        fin_cases x0 <;> dsimp only <;>
          first | exact le_rfl | exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
      have h1 : (if (u 1).1 = 0 then (6 : ℝ) / H342 else if (u 1).1 = 1 then (15 / 2 : ℝ) / H342
          else (15 / 2 : ℝ) / H342) ≤ (15 / 2 : ℝ) / H342 := by
        obtain ⟨x1, hx1⟩ : ∃ x1 : Fin 3, u 1 = x1 := ⟨u 1, rfl⟩
        rw [hx1]
        fin_cases x1 <;> dsimp only <;>
          first | exact le_rfl | exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
      have hadd : (15 / 2 : ℝ) / H342 + (15 / 2 : ℝ) / H342 = 15 / H342 := by ring
      linarith only [h0, h1, hadd]
    have hlmid2 : IsUpperVector table342 2 lmid := table342_lmid_upper
    have hV2_lb : (2 : ℝ) ^ (-s * (15 / (H342 : ℝ))) ≤ V_b table342 2 s := by
      refine le_csInf (ch03_outer_Vb_nonempty table342 2 s) ?_
      rintro _ ⟨P, hP, rfl⟩
      have hbdd : BddAbove { w : ℝ | ∃ l : Word table342.X (2 : ℕ+).1 → ℝ,
          IsUpperVector table342 2 l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
        refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
        calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
              Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u)))
                (hP.1 u))
          _ = 1 := by simpa using hP.2
      calc (2 : ℝ) ^ (-s * (15 / (H342 : ℝ)))
          = ∑ u : Word table342.X (2 : ℕ+).1, P u * (2 : ℝ) ^ (-s * (15 / (H342 : ℝ))) := by
            rw [← Finset.sum_mul, hP.2, one_mul]
        _ ≤ ∑ u : Word table342.X (2 : ℕ+).1, P u * (2 : ℝ) ^ (-s * lmid u) :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonpos_left (hmax_le u) (neg_nonpos.mpr hs)))
              (hP.1 u))
        _ ≤ _ := le_csSup hbdd ⟨lmid, hlmid2, rfl⟩
    have hC2_ub : C_b table342 2 s ≤ s * (15 / (H342 : ℝ)) := by
      unfold C_b
      have hlog := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hV2_lb
      rw [log2_two_rpow] at hlog
      linarith only [hlog]
    have hD_eq : (D342 : ℝ) = 3749 / (500 * (H342 : ℝ)) := by
      dsimp [D342, d342]; push_cast; rw [div_div]
    have h2_coe : (((2 : ℕ+) : ℕ) : ℝ) = 2 := by exact_mod_cast (by decide : ((2 : ℕ+) : ℕ) = 2)
    have hdiff : s * (15 / (H342 : ℝ)) - s * ((2 : ℕ+) : ℕ) * (D342 : ℝ) =
        (s / (500 * (H342 : ℝ))) * 2 := by
      rw [hD_eq, h2_coe]; field [hH_pos.ne']
    have hle_tn : (s / (500 * (H342 : ℝ))) * 2 / 2 ≤ log2 t_n / 500 := by
      have : s / (H342 : ℝ) ≤ log2 t_n := (div_le_iff₀ hH_pos).mpr (by linarith only [hs_le])
      have hdiv : (s / (500 * (H342 : ℝ))) * 2 / 2 = (s / (H342 : ℝ)) / 500 := by ring
      linarith only [this, hdiv]
    linarith only [hC2_ub, hdiff, hle_tn]
  have hR2_strict : R_b table342 2 D342 / 2 < R_b table342 1 D342 := by
    let sn : ℝ := (H342 : ℝ) * log2 t_n
    let sp : ℝ := (H342 : ℝ) * log2 t_p
    have hsn_pos : 0 < sn := mul_pos hH_pos (by
      unfold log2; exact div_pos (Real.log_pos (by norm_num [t_n])) log_two_pos)
    have hsn_le_sp : sn ≤ sp := mul_le_mul_of_nonneg_left
      (log2_le_log2 (by norm_num [t_n]) (by norm_num [t_n, t_p])) hH_pos.le
    let f2 : ℝ → ℝ := fun s => (C_b table342 2 s - s * 2 * (D342 : ℝ)) / 2
    have hf2_cont : ContinuousOn f2 (Set.Icc sn sp) := table342_f2_cont hsn_pos hD0
    obtain ⟨sStar, hsStar_mem, hsStar_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hsn_le_sp) hf2_cont
    let tStar : ℝ := (2 : ℝ) ^ (sStar / (H342 : ℝ))
    have htStar_lo : t_n ≤ tStar := by
      have hle : log2 t_n ≤ sStar / (H342 : ℝ) := (le_div_iff₀ hH_pos).mpr (by
        dsimp [sn] at hsStar_mem; linarith only [hsStar_mem.1])
      calc t_n = (2 : ℝ) ^ log2 t_n := (two_rpow_log2_eq (by norm_num [t_n])).symm
        _ ≤ tStar := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    have htStar_hi : tStar ≤ t_p := by
      have hle : sStar / (H342 : ℝ) ≤ log2 t_p := (div_le_iff₀ hH_pos).mpr (by
        dsimp [sp] at hsStar_mem; linarith only [hsStar_mem.2])
      calc tStar ≤ (2 : ℝ) ^ log2 t_p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
        _ = t_p := two_rpow_log2_eq (by norm_num [t_p])
    have hsStar_eq : (H342 : ℝ) * log2 tStar = sStar := by
      dsimp [tStar]; rw [log2_two_rpow]; field_simp [hH_pos.ne']
    have hV2_star := hV2_int tStar htStar_lo htStar_hi
    rw [hsStar_eq] at hV2_star
    have hsStar_nn : 0 ≤ sStar := le_trans hsn_pos.le hsStar_mem.1
    have hf2_lt_1 : f2 sStar < C_b table342 1 sStar - sStar * ((1 : ℕ+) : ℕ) * (D342 : ℝ) := by
      have hlog : log2 (V_b table342 1 sStar ^ 2) < log2 (V_b table342 2 sStar) := by
        unfold log2
        exact div_lt_div_of_pos_right (Real.log_lt_log (pow_pos (V_b_pos table342 1 hsStar_nn) 2)
          hV2_star) log_two_pos
      rw [log2_pow_eq (V_b_pos table342 1 hsStar_nn) 2, Nat.cast_two] at hlog
      have h1_coe : (((1 : ℕ+) : ℕ) : ℝ) = 1 := by exact_mod_cast (by decide : ((1 : ℕ+) : ℕ) = 1)
      rw [h1_coe, mul_one]
      dsimp [f2]; unfold C_b
      linarith only [hlog]
    have hf2_lt_R1 : f2 sStar < R_b table342 1 D342 :=
      lt_of_lt_of_le hf2_lt_1 (le_csSup (R_b_set_bddAbove table342 1 hD0) ⟨sStar, hsStar_nn, rfl⟩)
    let M : ℝ := max (log2 t_n / 500) (f2 sStar)
    have hM_lt : M < R_b table342 1 D342 := max_lt hR1_gt hf2_lt_R1
    have h2_coe : (((2 : ℕ+) : ℕ) : ℝ) = 2 := by exact_mod_cast (by decide : ((2 : ℕ+) : ℕ) = 2)
    have hR2_le_M : R_b table342 2 D342 / 2 ≤ M := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      refine csSup_le (R_b_set_nonempty table342 2 D342) ?_
      rintro _ ⟨s, hs, rfl⟩
      have hf2_le_M : f2 s ≤ M := by
        by_cases h1 : s ≤ sn
        · exact le_trans (hobj2_lo hs h1) (le_max_left _ _)
        · push Not at h1
          by_cases h2 : sp ≤ s
          · have h0 : f2 s ≤ 0 := by
              have := hobj2_le_zero h2
              rw [h2_coe] at this; dsimp [f2]; linarith only [this]
            have htn_pos : 0 ≤ log2 t_n / 500 := by
              have := log2_nonneg (by norm_num [t_n] : (1 : ℝ) ≤ t_n); linarith only [this]
            exact le_trans h0 (le_trans htn_pos (le_max_left _ _))
          · push Not at h2
            exact le_trans (hsStar_max ⟨h1.le, h2.le⟩) (le_max_right _ _)
      erw [h2_coe]
      dsimp only [f2] at hf2_le_M
      linarith only [hf2_le_M]
    exact lt_of_le_of_lt hR2_le_M hM_lt
  exact ⟨hneg_6036, hV2_int, hRJ_le, hR2_strict⟩

/-- Input-deletion subtable of `table342` dropping input `k : Fin 3` (§11.3). -/
def dropInput342 (k : Fin 3) : LossTable where
  X := 2
  Q := 4
  A := 2
  hX := by decide
  hQ := by decide
  hA := by decide
  c x q a :=
    let orig : Fin 3 := if x.1 < k.1 then ⟨x.1, by omega⟩ else ⟨x.1 + 1, by omega⟩
    table342.c orig q a
  h_bounds x q a := table342.h_bounds _ q a
  h_row_min x q :=
    table342.h_row_min
      (if x.1 < k.1 then (⟨x.1, by omega⟩ : Fin 3) else (⟨x.1 + 1, by omega⟩ : Fin 3)) q

/-- Proper input-deletion minimality of `table342`: all three 2-input subtables are additive
(`k = 0` has positive rate `R_J = R_C = R_L > 0`, while `k = 1, 2` have zero rate) (§11.3). -/
theorem table342_deletions_additive :
    let hD0 : 0 ≤ D342 := by norm_num [D342, d342, H342]
    let _hD_pos : 0 < D342 := by norm_num [D342, d342, H342]
    let _hD1 : D342 ≤ 1 := by norm_num [D342, d342, H342]
    (∀ k : Fin 3, R_J (dropInput342 k) D342 hD0 = R_C (dropInput342 k) D342 hD0 ∧
      R_C (dropInput342 k) D342 hD0 = R_L (dropInput342 k) D342 hD0) ∧
    0 < R_J (dropInput342 0) D342 hD0 ∧
    R_L (dropInput342 1) D342 hD0 = 0 ∧
    R_L (dropInput342 2) D342 hD0 = 0 := by
  intro hD0 hD_pos hD1
  classical
  have hk0_add : R_J (dropInput342 0) D342 hD0 = R_C (dropInput342 0) D342 hD0 ∧
      R_C (dropInput342 0) D342 hD0 = R_L (dropInput342 0) D342 hD0 := by
    refine essential_single_question_additive (dropInput342 0) ⟨1, by decide⟩ (fun q hq => ?_)
      D342 hD_pos hD1
    fin_cases q
    · refine ⟨⟨0, by decide⟩, fun x => ?_⟩
      fin_cases x <;> simp [dropInput342, table342, rawLoss342]
    · exact False.elim (hq rfl)
    · refine ⟨⟨0, by decide⟩, fun x => ?_⟩
      fin_cases x <;> simp [dropInput342, table342, rawLoss342]
    · refine ⟨⟨1, by decide⟩, fun x => ?_⟩
      fin_cases x <;> simp [dropInput342, table342, rawLoss342]
  have hk0_pos : 0 < R_J (dropInput342 0) D342 hD0 := by
    have hH_pos : (0 : ℝ) < H342 := Nat.cast_pos.mpr (by unfold H342; positivity)
    let h15 : ℝ := 15 / H342
    have hh15 : 0 < h15 := by positivity
    have hedge_irrefl : ∀ i : Fin 2, decide (i ≠ i) = false := fun i => by simp
    let H_g := indepHypergraph (fun i j : Fin 2 => decide (i ≠ j)) hedge_irrefl
    have hfrac2 : fracCover H_g = 2 := by
      apply le_antisymm
      · let z : Finset (Fin 2) → ℝ := fun S => if S = {0} ∨ S = {1} then 1 else 0
        have hz : IsFracCover H_g z := by
          refine ⟨fun S => by dsimp [z]; split_ifs <;> norm_num, fun S hS => ?_, fun x => ?_⟩
          · dsimp [z]; split_ifs with hor
            · exfalso; apply hS
              rcases hor with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun a ha b hb => by simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
            · rfl
          · have h0_mem : ({0} : Finset (Fin 2)) ∈ H_g.edges :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => by
                simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
            have h1_mem : ({1} : Finset (Fin 2)) ∈ H_g.edges :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => by
                simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
            fin_cases x
            · exact le_trans (by norm_num [z])
                (Finset.single_le_sum (f := fun S => if (0 : Fin 2) ∈ S then z S else 0)
                  (fun S _ => by dsimp [z]; split_ifs <;> norm_num) h0_mem)
            · exact le_trans (by norm_num [z])
                (Finset.single_le_sum (f := fun S => if (1 : Fin 2) ∈ S then z S else 0)
                  (fun S _ => by dsimp [z]; split_ifs <;> norm_num) h1_mem)
        have hz_sum : ∑ S ∈ H_g.edges, z S = 2 := by
          have h0_mem : ({0} : Finset (Fin 2)) ∈ H_g.edges :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => by
              simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
          have h1_mem : ({1} : Finset (Fin 2)) ∈ H_g.edges :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => by
              simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
          have hsub : ({{0}, {1}} : Finset (Finset (Fin 2))) ⊆ H_g.edges := by
            intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
            rcases hS with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair (by decide)]; simp [z]; norm_num
          · intro S _ hSnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hSnot
            simp [z, hSnot.1, hSnot.2]
        rw [← hz_sum]
        exact csInf_le ⟨0, fun v ⟨z', hz', hv⟩ => hv ▸ Finset.sum_nonneg (fun S _ => hz'.1 S)⟩
          ⟨z, hz, rfl⟩
      · let w : Fin 2 → ℝ := fun _ => 1 / 2
        have hw : IsProbDist w := ⟨fun _ => by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
        have hmaxW : ∀ S ∈ H_g.edges, ∑ x ∈ S, w x ≤ 1 / 2 := by
          intro S hS
          have hS_ind := (Finset.mem_filter.mp hS).2
          have hcard : S.card ≤ 1 := by
            by_contra hgt; push Not at hgt
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
            have he := hS_ind a ha b hb; simp [hab] at he
          calc ∑ x ∈ S, w x = (S.card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * (1 / 2) := by gcongr; exact_mod_cast hcard
            _ = 1 / 2 := one_mul _
        have hne : H_g.edges.Nonempty := by
          obtain ⟨F0, hF0, _⟩ := H_g.covers_all ⟨0, by decide⟩
          exact ⟨F0, hF0⟩
        obtain ⟨_, hweak⟩ := fracCover_weak_duality (by decide : 0 < 2) H_g w hw
        have hmax_le : H_g.edges.sup' hne (fun F => ∑ x ∈ F, w x) ≤ 1 / 2 :=
          Finset.sup'_le _ _ (fun F hF => hmaxW F hF)
        have hdiv_le : 1 / (1 / 2 : ℝ) ≤ fracCover H_g := by
          have hfc_nn : 0 ≤ fracCover H_g := by linarith [fracCover_ge_one (by decide : 0 < 2) H_g]
          have hmul_le : fracCover H_g * H_g.edges.sup' hne (fun F => ∑ x ∈ F, w x) ≤
              fracCover H_g * (1 / 2) :=
            mul_le_mul_of_nonneg_left hmax_le hfc_nn
          have hdiv : 1 ≤ fracCover H_g * (1 / 2) := le_trans hweak hmul_le
          linarith
        linarith
    have hspec : SinglePriceConflictSpec (dropInput342 0) h15 2 :=
      { edge := fun i j => decide (i ≠ j)
        hsymm := fun i j => by simp [ne_comm]
        hirrefl := hedge_irrefl
        ht_eq := hfrac2.symm
        ht_ge2 := le_rfl
        hpair := fun x₁ x₂ hx => ⟨⟨1, by decide⟩, fun a => by
          have hne : x₁.1 ≠ x₂.1 := fun h => absurd (Fin.ext h) (of_decide_eq_true hx)
          fin_cases x₁ <;> fin_cases x₂ <;> fin_cases a
          all_goals dsimp [dropInput342, table342, rawLoss342, h15] at hne ⊢
          all_goals first
            | exact False.elim (hne rfl)
            | norm_num⟩
        his_zero := fun S hS q => by
          fin_cases q
          · refine ⟨⟨0, by decide⟩,
              fun x _ => by fin_cases x <;> simp [dropInput342, table342, rawLoss342],
              fun x => by
                fin_cases x
                · dsimp [dropInput342, table342, rawLoss342, h15]; push_cast
                  refine div_le_div_of_nonneg_right ?_ hH_pos.le; norm_num
                · dsimp [dropInput342, table342, rawLoss342, h15]; push_cast
                  refine div_le_div_of_nonneg_right ?_ hH_pos.le; norm_num⟩
          · by_cases h0 : (⟨0, by decide⟩ : Fin (dropInput342 0).X) ∈ S
            · refine ⟨⟨1, by decide⟩, fun x hx => ?_, fun x => ?_⟩
              · have hx0 : x = ⟨0, by decide⟩ := by
                  by_contra hne; have := hS ⟨0, by decide⟩ h0 x hx; simp [Ne.symm hne] at this
                simp [hx0, dropInput342, table342, rawLoss342]
              · fin_cases x
                · dsimp [dropInput342, table342, rawLoss342, h15]; push_cast
                  refine div_le_div_of_nonneg_right ?_ hH_pos.le; norm_num
                · dsimp [dropInput342, table342, rawLoss342, h15]; push_cast
                  refine div_le_div_of_nonneg_right ?_ hH_pos.le; norm_num
            · refine ⟨⟨0, by decide⟩, fun x hx => ?_, fun x => ?_⟩
              · have hx1 : x = ⟨1, by decide⟩ := by
                  have hlt : x.1 < 2 := by simpa [dropInput342] using x.2
                  by_cases h0x : x.1 = 0
                  · have hx0 : x = ⟨0, by decide⟩ := Fin.ext h0x
                    rw [← hx0] at h0
                    exact False.elim (h0 hx)
                  · have h1_val : ((⟨1, by decide⟩ : Fin (dropInput342 0).X) : ℕ) = 1 := rfl
                    rw [Fin.ext_iff, h1_val]; omega
                simp [hx1, dropInput342, table342, rawLoss342]
              · fin_cases x
                · dsimp [dropInput342, table342, rawLoss342, h15]; push_cast
                  refine div_le_div_of_nonneg_right ?_ hH_pos.le; norm_num
                · dsimp [dropInput342, table342, rawLoss342, h15]; push_cast
                  refine div_le_div_of_nonneg_right ?_ hH_pos.le; norm_num
          · refine ⟨⟨0, by decide⟩,
              fun x _ => by fin_cases x <;> simp [dropInput342, table342, rawLoss342],
              fun x => by
                fin_cases x
                · dsimp [dropInput342, table342, rawLoss342, h15]; push_cast
                  refine div_le_div_of_nonneg_right ?_ hH_pos.le; norm_num
                · dsimp [dropInput342, table342, rawLoss342, h15]; push_cast
                  refine div_le_div_of_nonneg_right ?_ hH_pos.le; norm_num⟩
          · refine ⟨⟨1, by decide⟩,
              fun x _ => by fin_cases x <;> simp [dropInput342, table342, rawLoss342],
              fun x => by
                fin_cases x
                · dsimp [dropInput342, table342, rawLoss342, h15]; push_cast
                  refine div_le_div_of_nonneg_right ?_ hH_pos.le; norm_num
                · dsimp [dropInput342, table342, rawLoss342, h15]; push_cast
                  refine div_le_div_of_nonneg_right ?_ hH_pos.le; norm_num⟩
        hunif_half := fun q => by
          fin_cases q
          · refine ⟨fun a => if a = (⟨0, by decide⟩ : Fin (dropInput342 0).A) then 1 else 0,
              isProbDist_dirac (⟨0, by decide⟩ : Fin (dropInput342 0).A),
              fun x => by
                fin_cases x <;>
                  (rw [ch03_sum_fin2 (rfl : (dropInput342 0).A = 2)]
                   refine le_trans (le_of_eq ?_) (by dsimp [h15]; positivity)
                   simp [dropInput342, table342, rawLoss342])⟩
          · refine ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by
              rw [ch03_sum_fin2 (rfl : (dropInput342 0).A = 2)]; norm_num⟩,
              fun x => by
                fin_cases x <;>
                  (rw [ch03_sum_fin2 (rfl : (dropInput342 0).A = 2)]
                   simp [dropInput342, table342, rawLoss342, h15]
                   field_simp [hH_pos.ne']; norm_num)⟩
          · refine ⟨fun a => if a = (⟨0, by decide⟩ : Fin (dropInput342 0).A) then 1 else 0,
              isProbDist_dirac (⟨0, by decide⟩ : Fin (dropInput342 0).A),
              fun x => by
                fin_cases x <;>
                  (rw [ch03_sum_fin2 (rfl : (dropInput342 0).A = 2)]
                   refine le_trans (le_of_eq ?_) (by dsimp [h15]; positivity)
                   simp [dropInput342, table342, rawLoss342])⟩
          · refine ⟨fun a => if a = (⟨1, by decide⟩ : Fin (dropInput342 0).A) then 1 else 0,
              isProbDist_dirac (⟨1, by decide⟩ : Fin (dropInput342 0).A),
              fun x => by
                fin_cases x <;>
                  (rw [ch03_sum_fin2 (rfl : (dropInput342 0).A = 2)]
                   refine le_trans (le_of_eq ?_) (by dsimp [h15]; positivity)
                   simp [dropInput342, table342, rawLoss342])⟩ }
    obtain ⟨hRJ_RC, hRC_Ft⟩ := theorem_G_exact_formula (dropInput342 0) h15 hh15 2 hspec D342 hD0
      hD1
    have hδ_eq : (D342 : ℝ) / h15 = 3749 / 7500 := by
      dsimp [h15, D342, d342]; push_cast; field_simp [hH_pos.ne']; norm_num
    have hFt_eq : F_t 2 ((D342 : ℝ) / h15) = 1 - binEntropy (3749 / 7500 : ℝ) := by
      rw [hδ_eq]; dsimp [F_t]
      simp only [show ¬ ((3749 / 7500 : ℝ) ≤ 0) by norm_num,
        show (3749 / 7500 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
      rw [show (2 - 1 : ℝ) = 1 by norm_num, log2_two, log2_one]; ring
    have hbin_lt1 : binEntropy (3749 / 7500 : ℝ) < 1 := by
      unfold binEntropy shannonEntropy
      rw [Fintype.sum_bool]
      have hf0 : (if (false : Bool) then (3749 / 7500 : ℝ) else 1 - 3749 / 7500) =
          1 - 3749 / 7500 := rfl
      simp only [hf0]
      simp only [show (3749 / 7500 : ℝ) ≠ 0 by norm_num,
        show (1 - 3749 / 7500 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
      have hsub : 1 - (-((3749 / 7500 : ℝ) * log2 (3749 / 7500) +
          (1 - 3749 / 7500 : ℝ) * log2 (1 - 3749 / 7500))) =
          (3749 / 7500 : ℝ) * log2 (3749 / 3750) + (3751 / 7500 : ℝ) * log2 (3751 / 3750) := by
        have heq1 : (3749 / 7500 : ℝ) = (3749 / 3750) / 2 := by norm_num
        have heq2' : (1 - 3749 / 7500 : ℝ) = 3751 / 7500 := by norm_num
        have heq2 : (3751 / 7500 : ℝ) = (3751 / 3750) / 2 := by norm_num
        rw [heq2',
          show log2 (3749 / 7500) = log2 (3749 / 3750) - 1 by
            rw [heq1, log2_div_sub (by norm_num) (by norm_num), log2_two],
          show log2 (3751 / 7500) = log2 (3751 / 3750) - 1 by
            rw [heq2, log2_div_sub (by norm_num) (by norm_num), log2_two]]
        ring
      have hlog_pos1 : 0 < (3749 / 7500 : ℝ) * Real.log (3749 / 3750) +
          (3751 / 7500 : ℝ) * Real.log (3751 / 3750) := by
        have hl1 : Real.log (3750 / 3749 : ℝ) < 3750 / 3749 - 1 :=
          Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
        have hl2 : Real.log (3750 / 3751 : ℝ) < 3750 / 3751 - 1 :=
          Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
        have hi1 : Real.log (3749 / 3750 : ℝ) = -Real.log (3750 / 3749 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        have hi2 : Real.log (3751 / 3750 : ℝ) = -Real.log (3750 / 3751 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        rw [hi1, hi2]
        nlinarith
      have hpos_div : 0 < ((3749 / 7500 : ℝ) * Real.log (3749 / 3750) +
          (3751 / 7500 : ℝ) * Real.log (3751 / 3750)) / Real.log 2 :=
        div_pos hlog_pos1 log_two_pos
      have hdiv_eq : ((3749 / 7500 : ℝ) * Real.log (3749 / 3750) +
          (3751 / 7500 : ℝ) * Real.log (3751 / 3750)) / Real.log 2 =
          (3749 / 7500 : ℝ) * log2 (3749 / 3750) + (3751 / 7500 : ℝ) * log2 (3751 / 3750) := by
        unfold log2; ring
      linarith
    rw [hRJ_RC, hRC_Ft, hFt_eq]
    linarith
  have hk1_zero : R_L (dropInput342 1) D342 hD0 = 0 := by
    have hK1 : K_L (dropInput342 1) 1 D342 hD0 = 1 := by
      apply le_antisymm _ (K_L_ge_one _ 1 D342 hD0)
      have hfeas : HasLCoverSize (dropInput342 1) 1 D342 1 := by
        refine ⟨le_rfl, fun _ => Finset.univ, fun u => ⟨0, Finset.mem_univ u⟩, fun _ => ?_⟩
        let dec : LDecoder (dropInput342 1) 1 := fun _ q =>
          if q.1 = 0 then diracSimplex (dropInput342 1).hA ⟨1, by decide⟩
          else diracSimplex (dropInput342 1).hA ⟨0, by decide⟩
        refine ⟨dec, fun u _ q => ?_⟩
        rw [ch03_sum_fin1 pnat_one_val, ch03_sum_fin2 (rfl : (dropInput342 1).A = 2)]
        have h1_eq : ((1 : ℕ+).1 : ℝ) = 1 := by erw [pnat_one_val, Nat.cast_one]
        rw [h1_eq, one_mul]
        have hu : u 0 = ⟨0, by decide⟩ ∨ u 0 = ⟨1, by decide⟩ := by
          have hlt : (u 0).1 < 2 := by simpa [dropInput342] using (u 0).2
          rcases (by omega : (u 0).1 = 0 ∨ (u 0).1 = 1) with h | h <;> simp [Fin.ext_iff, h]
        have hq : q 0 = ⟨0, by decide⟩ ∨ q 0 = ⟨1, by decide⟩ ∨
            q 0 = ⟨2, by decide⟩ ∨ q 0 = ⟨3, by decide⟩ := by
          have hlt : (q 0).1 < 4 := by simpa [dropInput342] using (q 0).2
          rcases (by omega : (q 0).1 = 0 ∨ (q 0).1 = 1 ∨ (q 0).1 = 2 ∨ (q 0).1 = 3) with
            h | h | h | h <;> simp [Fin.ext_iff, h]
        have hH_pos : (0 : ℝ) < H342 := Nat.cast_pos.mpr (by unfold H342; positivity)
        have hlhs : (dec 0 (q 0)).probs ⟨0, by decide⟩ *
              ((dropInput342 1).c (u 0) (q 0) ⟨0, by decide⟩ : ℝ) +
            (dec 0 (q 0)).probs ⟨1, by decide⟩ *
              ((dropInput342 1).c (u 0) (q 0) ⟨1, by decide⟩ : ℝ) =
            if ((u 0).1 = 0 ∧ (q 0).1 = 2) ∨ ((u 0).1 = 1 ∧ (q 0).1 = 3)
            then (6 : ℝ) / H342 else 0 := by
          rcases hu with hu0 | hu1 <;> rcases hq with hq0 | hq1 | hq2 | hq3 <;>
            simp [dec, diracSimplex, dropInput342, table342, rawLoss342, *]
        rw [hlhs]
        split_ifs
        · dsimp [D342, d342]; push_cast; rw [div_div]
          exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
        · exact Rat.cast_nonneg.mpr hD0
      exact Nat.find_min' (exists_exact_L_cover (dropInput342 1) 1 D342 hD0)
        ⟨Nat.one_le_pow _ _ (dropInput342 1).hX, hfeas⟩
    apply le_antisymm _ (R_L_nonneg _ D342 hD0)
    have hle := ciInf_le (⟨0, by
      rintro _ ⟨b, rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_L_ge_one (dropInput342 1) b D342 hD0))
        (Nat.cast_nonneg _)⟩ : BddBelow (Set.range fun b : ℕ+ =>
          log2 (K_L (dropInput342 1) b D342 hD0 : ℝ) / (b.1 : ℝ))) 1
    change R_L (dropInput342 1) D342 hD0 ≤ _ at hle
    rw [hK1, Nat.cast_one, log2_one, zero_div] at hle
    exact hle
  have hk2_zero : R_L (dropInput342 2) D342 hD0 = 0 := by
    have hK1 : K_L (dropInput342 2) 1 D342 hD0 = 1 := by
      apply le_antisymm _ (K_L_ge_one _ 1 D342 hD0)
      have hfeas : HasLCoverSize (dropInput342 2) 1 D342 1 := by
        refine ⟨le_rfl, fun _ => Finset.univ, fun u => ⟨0, Finset.mem_univ u⟩, fun _ => ?_⟩
        let mixE : Simplex (dropInput342 2).A (dropInput342 2).hA :=
          ⟨fun a => if a.1 = 0 then 1 / 7 else 6 / 7,
            fun a => by fin_cases a <;> norm_num, by
              rw [ch03_sum_fin2 (rfl : (dropInput342 2).A = 2)]; norm_num⟩
        let dec : LDecoder (dropInput342 2) 1 := fun _ q =>
          if q.1 = 0 then mixE
          else if q.1 = 1 then diracSimplex (dropInput342 2).hA ⟨1, by decide⟩
          else diracSimplex (dropInput342 2).hA ⟨0, by decide⟩
        refine ⟨dec, fun u _ q => ?_⟩
        rw [ch03_sum_fin1 pnat_one_val, ch03_sum_fin2 (rfl : (dropInput342 2).A = 2)]
        have h1_eq : ((1 : ℕ+).1 : ℝ) = 1 := by erw [pnat_one_val, Nat.cast_one]
        rw [h1_eq, one_mul]
        have hu : u 0 = ⟨0, by decide⟩ ∨ u 0 = ⟨1, by decide⟩ := by
          have hlt : (u 0).1 < 2 := by simpa [dropInput342] using (u 0).2
          rcases (by omega : (u 0).1 = 0 ∨ (u 0).1 = 1) with h | h <;> simp [Fin.ext_iff, h]
        have hq : q 0 = ⟨0, by decide⟩ ∨ q 0 = ⟨1, by decide⟩ ∨
            q 0 = ⟨2, by decide⟩ ∨ q 0 = ⟨3, by decide⟩ := by
          have hlt : (q 0).1 < 4 := by simpa [dropInput342] using (q 0).2
          rcases (by omega : (q 0).1 = 0 ∨ (q 0).1 = 1 ∨ (q 0).1 = 2 ∨ (q 0).1 = 3) with
            h | h | h | h <;> simp [Fin.ext_iff, h]
        have hH_pos : (0 : ℝ) < H342 := Nat.cast_pos.mpr (by unfold H342; positivity)
        rcases hu with hu0 | hu1 <;> rcases hq with hq0 | hq1 | hq2 | hq3
        · have hlhs : (dec 0 (q 0)).probs ⟨0, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨0, by decide⟩ : ℝ) +
              (dec 0 (q 0)).probs ⟨1, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨1, by decide⟩ : ℝ) =
              (1 / 7 : ℝ) * (48 / H342) := by
            simp [dec, mixE, diracSimplex, dropInput342, table342, rawLoss342, hu0, hq0]
          rw [hlhs, ← mul_div_assoc]; dsimp [D342, d342]; push_cast; rw [div_div]
          exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
        · have hlhs : (dec 0 (q 0)).probs ⟨0, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨0, by decide⟩ : ℝ) +
              (dec 0 (q 0)).probs ⟨1, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨1, by decide⟩ : ℝ) = 0 := by
            simp [dec, mixE, diracSimplex, dropInput342, table342, rawLoss342, hu0, hq1]
          rw [hlhs]; exact Rat.cast_nonneg.mpr hD0
        · have hlhs : (dec 0 (q 0)).probs ⟨0, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨0, by decide⟩ : ℝ) +
              (dec 0 (q 0)).probs ⟨1, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨1, by decide⟩ : ℝ) = 6 / H342 := by
            simp [dec, mixE, diracSimplex, dropInput342, table342, rawLoss342, hu0, hq2]
          rw [hlhs]; dsimp [D342, d342]; push_cast; rw [div_div]
          exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
        · have hlhs : (dec 0 (q 0)).probs ⟨0, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨0, by decide⟩ : ℝ) +
              (dec 0 (q 0)).probs ⟨1, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨1, by decide⟩ : ℝ) = 0 := by
            simp [dec, mixE, diracSimplex, dropInput342, table342, rawLoss342, hu0, hq3]
          rw [hlhs]; exact Rat.cast_nonneg.mpr hD0
        · have hlhs : (dec 0 (q 0)).probs ⟨0, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨0, by decide⟩ : ℝ) +
              (dec 0 (q 0)).probs ⟨1, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨1, by decide⟩ : ℝ) =
              (6 / 7 : ℝ) * (8 / H342) := by
            simp [dec, mixE, diracSimplex, dropInput342, table342, rawLoss342, hu1, hq0]
          rw [hlhs, ← mul_div_assoc]; dsimp [D342, d342]; push_cast; rw [div_div]
          exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
        · have hlhs : (dec 0 (q 0)).probs ⟨0, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨0, by decide⟩ : ℝ) +
              (dec 0 (q 0)).probs ⟨1, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨1, by decide⟩ : ℝ) = 0 := by
            simp [dec, mixE, diracSimplex, dropInput342, table342, rawLoss342, hu1, hq1]
          rw [hlhs]; exact Rat.cast_nonneg.mpr hD0
        · have hlhs : (dec 0 (q 0)).probs ⟨0, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨0, by decide⟩ : ℝ) +
              (dec 0 (q 0)).probs ⟨1, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨1, by decide⟩ : ℝ) = 0 := by
            simp [dec, mixE, diracSimplex, dropInput342, table342, rawLoss342, hu1, hq2]
          rw [hlhs]; exact Rat.cast_nonneg.mpr hD0
        · have hlhs : (dec 0 (q 0)).probs ⟨0, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨0, by decide⟩ : ℝ) +
              (dec 0 (q 0)).probs ⟨1, by decide⟩ *
              ((dropInput342 2).c (u 0) (q 0) ⟨1, by decide⟩ : ℝ) = 6 / H342 := by
            simp [dec, mixE, diracSimplex, dropInput342, table342, rawLoss342, hu1, hq3]
          rw [hlhs]; dsimp [D342, d342]; push_cast; rw [div_div]
          exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
      exact Nat.find_min' (exists_exact_L_cover (dropInput342 2) 1 D342 hD0)
        ⟨Nat.one_le_pow _ _ (dropInput342 2).hX, hfeas⟩
    apply le_antisymm _ (R_L_nonneg _ D342 hD0)
    have hle := ciInf_le (⟨0, by
      rintro _ ⟨b, rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_L_ge_one (dropInput342 2) b D342 hD0))
        (Nat.cast_nonneg _)⟩ : BddBelow (Set.range fun b : ℕ+ =>
          log2 (K_L (dropInput342 2) b D342 hD0 : ℝ) / (b.1 : ℝ))) 1
    change R_L (dropInput342 2) D342 hD0 ≤ _ at hle
    rw [hK1, Nat.cast_one, log2_one, zero_div] at hle
    exact hle
  have hk_all : ∀ k : Fin 3, R_J (dropInput342 k) D342 hD0 = R_C (dropInput342 k) D342 hD0 ∧
      R_C (dropInput342 k) D342 hD0 = R_L (dropInput342 k) D342 hD0 := by
    intro k; fin_cases k
    · exact hk0_add
    · change R_J (dropInput342 1) D342 hD0 = R_C (dropInput342 1) D342 hD0 ∧
        R_C (dropInput342 1) D342 hD0 = R_L (dropInput342 1) D342 hD0
      have h1 := R_J_nonneg (dropInput342 1) D342 hD0
      have h2 : R_J (dropInput342 1) D342 hD0 ≤ R_C (dropInput342 1) D342 hD0 :=
        ciInf_mono ⟨0, by
          rintro _ ⟨b, rfl⟩
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one _ b D342 hD0))
            (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
          (log2_le_log2 (by exact_mod_cast K_J_ge_one _ b D342 hD0)
            (by exact_mod_cast K_J_le_K_C _ b D342 hD0)) (Nat.cast_nonneg _))
      have h3 : R_C (dropInput342 1) D342 hD0 ≤ R_L (dropInput342 1) D342 hD0 :=
        ciInf_mono ⟨0, by
          rintro _ ⟨b, rfl⟩
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_C_ge_one _ b D342 hD0))
            (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
          (log2_le_log2 (by exact_mod_cast K_C_ge_one _ b D342 hD0)
            (by exact_mod_cast K_C_le_K_L _ b D342 hD0)) (Nat.cast_nonneg _))
      rw [hk1_zero] at h3
      have h4 := R_C_nonneg (dropInput342 1) D342 hD0
      exact ⟨by linarith, by linarith⟩
    · change R_J (dropInput342 2) D342 hD0 = R_C (dropInput342 2) D342 hD0 ∧
        R_C (dropInput342 2) D342 hD0 = R_L (dropInput342 2) D342 hD0
      have h1 := R_J_nonneg (dropInput342 2) D342 hD0
      have h2 : R_J (dropInput342 2) D342 hD0 ≤ R_C (dropInput342 2) D342 hD0 :=
        ciInf_mono ⟨0, by
          rintro _ ⟨b, rfl⟩
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one _ b D342 hD0))
            (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
          (log2_le_log2 (by exact_mod_cast K_J_ge_one _ b D342 hD0)
            (by exact_mod_cast K_J_le_K_C _ b D342 hD0)) (Nat.cast_nonneg _))
      have h3 : R_C (dropInput342 2) D342 hD0 ≤ R_L (dropInput342 2) D342 hD0 :=
        ciInf_mono ⟨0, by
          rintro _ ⟨b, rfl⟩
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_C_ge_one _ b D342 hD0))
            (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
          (log2_le_log2 (by exact_mod_cast K_C_ge_one _ b D342 hD0)
            (by exact_mod_cast K_C_le_K_L _ b D342 hD0)) (Nat.cast_nonneg _))
      rw [hk2_zero] at h3
      have h4 := R_C_nonneg (dropInput342 2) D342 hD0
      exact ⟨by linarith, by linarith⟩
  exact ⟨hk_all, hk0_pos, hk1_zero, hk2_zero⟩

end Witness3x4x2




/-! ## Section 8: `3 × 2 × 3` Minimal-Question Witness (`H = 10^16`, `d = 991/100`, §11.5) -/

section Witness3x2x3

def H323 : ℕ := 10 ^ 16

def d323 : ℚ := 991 / 100

def D323 : ℚ := d323 / H323

def rawLoss323 (x q a : ℕ) : ℕ :=
  if q = 0 then
    if a = 0 then (if x = 0 then 9 else 0) else (if x = 0 then 0 else H323)
  else
    if a = 0 then (if x = 0 then 18 else if x = 1 then 0 else 15)
    else if a = 1 then (if x = 0 then 0 else if x = 1 then 12 else 9)
    else (if x = 1 then H323 else 0)

/-- The `3 × 2 × 3` doubly deletion-minimal witness table normalized by `H = 10^16` (§11.5). -/
def table323 : LossTable where
  X := 3
  Q := 2
  A := 3
  hX := by decide
  hQ := by decide
  hA := by decide
  c x q a := (rawLoss323 x.1 q.1 a.1 : ℚ) / H323
  h_bounds x q a := by
    have hH : 18 ≤ H323 := by norm_num [H323]
    have hH_pos : (0 : ℚ) < H323 := by norm_num [H323]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hH_pos]
    dsimp [rawLoss323]
    split_ifs <;> exact_mod_cast (by omega : _ ≤ H323)
  h_row_min x q := by
    fin_cases x <;> fin_cases q
    · exact ⟨1, by simp [rawLoss323]⟩
    · exact ⟨1, by simp [rawLoss323]⟩
    · exact ⟨0, by simp [rawLoss323]⟩
    · exact ⟨0, by simp [rawLoss323]⟩
    · exact ⟨0, by simp [rawLoss323]⟩
    · exact ⟨2, by simp [rawLoss323]⟩

private lemma table323_one_letter_strategy (a : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    let l : Fin 3 → ℝ := fun x =>
      if x.1 = 0 then (max 9 (18 * a) : ℝ) / H323
      else if x.1 = 1 then (12 - 12 * a : ℝ) / H323
      else (9 + 6 * a : ℝ) / H323
    IsUpperVector table323 1 (fun u : Word table323.X 1 => l (u 0)) := by
  intro l
  change IsUpperVector table323 1
    (fun u : Word table323.X 1 => (fun x : Fin table323.X => l x) (u 0))
  rw [isUpperVector_one_iff table323 (fun x : Fin table323.X => l x)]
  change (∀ x : Fin 3, 0 ≤ l x ∧ l x ≤ 1) ∧
    ∀ p : Fin 3 → ℝ, IsProbDist p → g table323 p ≤ ∑ x : Fin 3, p x * l x
  have hH : (18 : ℝ) ≤ H323 := by norm_num [H323]
  have hH_pos : (0 : ℝ) < H323 := Nat.cast_pos.mpr (by unfold H323; positivity)
  have ha0R : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have ha1R : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  refine ⟨fun x => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · fin_cases x <;> dsimp [l]
    · positivity
    · exact div_nonneg (by nlinarith) hH_pos.le
    · positivity
  · fin_cases x <;> dsimp [l] <;> rw [div_le_one hH_pos]
    · simp only [max_le_iff]; constructor <;> nlinarith
    · nlinarith
    · nlinarith
  · refine Finset.sup'_le (fin_univ_nonempty table323.hQ) _ (fun q _ => ?_)
    fin_cases q
    · calc h_q table323 p ⟨0, by decide⟩
          ≤ ∑ x : Fin 3, p x * (table323.c x ⟨0, by decide⟩ ⟨0, by decide⟩ : ℝ) :=
            Finset.inf'_le _ (Finset.mem_univ (⟨0, by decide⟩ : Fin table323.A))
        _ = p 0 * (9 / H323) := by
            rw [Fin.sum_univ_three]
            simp [table323, rawLoss323]
        _ ≤ ∑ x : Fin 3, p x * l x := by
            rw [Fin.sum_univ_three]
            have h0 : (9 : ℝ) / H323 ≤ l 0 := div_le_div_of_nonneg_right (le_max_left _ _) hH_pos.le
            have h1 : 0 ≤ p 1 * l 1 := mul_nonneg (hp.1 1) (div_nonneg (by nlinarith) hH_pos.le)
            have h2 : 0 ≤ p 2 * l 2 := mul_nonneg (hp.1 2) (by dsimp [l]; positivity)
            nlinarith [hp.1 0]
    · calc h_q table323 p ⟨1, by decide⟩
          ≤ a * ∑ x, p x * (table323.c x ⟨1, by decide⟩ ⟨0, by decide⟩ : ℝ) +
              (1 - a) * ∑ x, p x * (table323.c x ⟨1, by decide⟩ ⟨1, by decide⟩ : ℝ) := by
            have h0 : h_q table323 p ⟨1, by decide⟩ ≤
                ∑ x, p x * (table323.c x ⟨1, by decide⟩ ⟨0, by decide⟩ : ℝ) :=
              Finset.inf'_le _ (Finset.mem_univ _)
            have h1 : h_q table323 p ⟨1, by decide⟩ ≤
                ∑ x, p x * (table323.c x ⟨1, by decide⟩ ⟨1, by decide⟩ : ℝ) :=
              Finset.inf'_le _ (Finset.mem_univ _)
            have hm0 := mul_le_mul_of_nonneg_left h0 ha0R
            have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha1R)
            exact le_trans (le_of_eq (by ring)) (add_le_add hm0 hm1)
        _ = p 0 * ((18 * (a : ℝ)) / H323) + p 1 * ((12 - 12 * (a : ℝ)) / H323) +
              p 2 * ((9 + 6 * (a : ℝ)) / H323) := by
            rw [Fin.sum_univ_three, Fin.sum_univ_three]
            dsimp [table323, rawLoss323]
            norm_num
            ring
        _ ≤ ∑ x : Fin 3, p x * l x := by
            rw [Fin.sum_univ_three]
            have h0 : (18 * (a : ℝ)) / H323 ≤ l 0 :=
              div_le_div_of_nonneg_right (le_max_right _ _) hH_pos.le
            have h1 : (12 - 12 * (a : ℝ)) / H323 = l 1 := rfl
            have h2 : (9 + 6 * (a : ℝ)) / H323 = l 2 := rfl
            rw [← h1, ← h2]
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (hp.1 0)) le_rfl) le_rfl

private def L323Raw : Fin 3 → Fin 3 → ℕ :=
  ![![21, 13, 22], ![13, 24, 21], ![22, 21, 18]]

private def pairedU323 (x : ℕ) : ℕ := if x = 0 then 9 else 0

private def pairedW323 (qoth x : ℕ) : ℕ :=
  if qoth = 0 then (if x = 0 then 12 else if x = 1 then 4 else 13)
  else (if x = 0 then 0 else if x = 1 then 12 else 9)

private def checkJoint323 : Bool :=
  (List.range 2).all fun q0 =>
    (List.range 2).all fun q1 =>
      (List.range 3).all fun x0 =>
        (List.range 3).all fun x1 =>
          let c0 := if q0 = 0 then pairedU323 x0 else pairedW323 q1 x0
          let c1 := if q1 = 0 then pairedU323 x1 else pairedW323 q0 x1
          decide (c0 + c1 ≤ match x0, x1 with
            | 0, 0 => 21 | 0, 1 => 13 | 0, 2 => 22
            | 1, 0 => 13 | 1, 1 => 24 | 1, 2 => 21
            | 2, 0 => 22 | 2, 1 => 21 | _, _ => 18)

private lemma joint323_ok : checkJoint323 = true := by decide

private lemma table323_joint_upperVector :
    let lL : Word table323.X 2 → ℝ := fun u => (L323Raw (u 0) (u 1) : ℝ) / H323
    IsUpperVector table323 2 lL := by
  intro lL
  have hH_pos : (0 : ℝ) < H323 := Nat.cast_pos.mpr (by unfold H323; positivity)
  let decL : JDecoder table323 2 := fun q pos =>
    let qme := if pos.1 = 0 then q 0 else q 1
    let qoth := if pos.1 = 0 then q 1 else q 0
    if qme.1 = 0 then diracSimplex table323.hA ⟨0, by decide⟩
    else
      let p : ℝ := if qoth.1 = 0 then 2 / 3 else 0
      ⟨fun a => if a.1 = 0 then p else if a.1 = 1 then 1 - p else 0,
        fun a => by dsimp [p]; split_ifs <;> norm_num,
        by rw [ch03_sum_fin3 (rfl : table323.A = 3)]; simp⟩
  have hdec1 : ∀ (qme qoth : Fin 2) (x : Fin 3),
      (∑ a : Fin 3, (decL (fun pos => if pos.1 = 0 then qme else qoth) 0).probs a *
        (table323.c x qme a : ℝ)) =
      ((if qme.1 = 0 then pairedU323 x.1 else pairedW323 qoth.1 x.1 : ℕ) : ℝ) / H323 := by
    intro qme qoth x
    have hqme : qme = 0 ∨ qme = 1 := by fin_cases qme <;> simp
    have hqoth : qoth = 0 ∨ qoth = 1 := by fin_cases qoth <;> simp
    have hc : ∀ (x' : Fin 3) (q' : Fin 2) (a' : Fin 3),
        (table323.c x' q' a' : ℝ) = (rawLoss323 x'.1 q'.1 a'.1 : ℝ) / H323 :=
      fun x' q' a' => by dsimp [table323]; push_cast; rfl
    rw [Fin.sum_univ_three]
    simp_rw [hc]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    rcases hqme with rfl | rfl <;> rcases hqoth with rfl | rfl
    · have hdec00 : decL (fun pos => if pos.1 = 0 then (0 : Fin 2) else (0 : Fin 2)) 0 =
          diracSimplex table323.hA ⟨0, by decide⟩ := by simp [decL]
      have hp0 : (decL (fun pos => if pos.1 = 0 then (0 : Fin 2) else (0 : Fin 2)) 0).probs
          (0 : Fin 3) = 1 := by
        rw [hdec00]; dsimp only [diracSimplex]; split_ifs with h
        · rfl
        · exact absurd rfl h
      have hp1 : (decL (fun pos => if pos.1 = 0 then (0 : Fin 2) else (0 : Fin 2)) 0).probs
          (1 : Fin 3) = 0 := by
        rw [hdec00]; dsimp only [diracSimplex]; split_ifs with h
        · exact absurd (congrArg Fin.val h) (by decide)
        · rfl
      have hp2 : (decL (fun pos => if pos.1 = 0 then (0 : Fin 2) else (0 : Fin 2)) 0).probs
          (2 : Fin 3) = 0 := by
        rw [hdec00]; dsimp only [diracSimplex]; split_ifs with h
        · exact absurd (congrArg Fin.val h) (by decide)
        · rfl
      have hnat : rawLoss323 x.1 0 0 = pairedU323 x.1 := by fin_cases x <;> decide
      rw [hp0, hp1, hp2, one_mul, zero_mul, zero_mul, add_zero, add_zero, ← hnat]
      simp
    · have hdec01 : decL (fun pos => if pos.1 = 0 then (0 : Fin 2) else (1 : Fin 2)) 0 =
          diracSimplex table323.hA ⟨0, by decide⟩ := by simp [decL]
      have hp0 : (decL (fun pos => if pos.1 = 0 then (0 : Fin 2) else (1 : Fin 2)) 0).probs
          (0 : Fin 3) = 1 := by
        rw [hdec01]; dsimp only [diracSimplex]; split_ifs with h
        · rfl
        · exact absurd rfl h
      have hp1 : (decL (fun pos => if pos.1 = 0 then (0 : Fin 2) else (1 : Fin 2)) 0).probs
          (1 : Fin 3) = 0 := by
        rw [hdec01]; dsimp only [diracSimplex]; split_ifs with h
        · exact absurd (congrArg Fin.val h) (by decide)
        · rfl
      have hp2 : (decL (fun pos => if pos.1 = 0 then (0 : Fin 2) else (1 : Fin 2)) 0).probs
          (2 : Fin 3) = 0 := by
        rw [hdec01]; dsimp only [diracSimplex]; split_ifs with h
        · exact absurd (congrArg Fin.val h) (by decide)
        · rfl
      have hnat : rawLoss323 x.1 0 0 = pairedU323 x.1 := by fin_cases x <;> decide
      rw [hp0, hp1, hp2, one_mul, zero_mul, zero_mul, add_zero, add_zero, ← hnat]
      simp
    · have hp0 : (decL (fun pos => if pos.1 = 0 then (1 : Fin 2) else (0 : Fin 2)) 0).probs
          (0 : Fin 3) = 2 / 3 := by simp [decL]
      have hp1 : (decL (fun pos => if pos.1 = 0 then (1 : Fin 2) else (0 : Fin 2)) 0).probs
          (1 : Fin 3) = 1 / 3 := by
        suffices (1 - 2 / 3 : ℝ) = 1 / 3 by simpa [decL] using this
        norm_num
      have hp2 : (decL (fun pos => if pos.1 = 0 then (1 : Fin 2) else (0 : Fin 2)) 0).probs
          (2 : Fin 3) = 0 := by simp [decL]
      have hnat : 2 * rawLoss323 x.1 1 0 + rawLoss323 x.1 1 1 = 3 * pairedW323 0 x.1 := by
        fin_cases x <;> decide
      have hnatR : (2 * (rawLoss323 x.1 1 0 : ℝ) + (rawLoss323 x.1 1 1 : ℝ)) =
          3 * (pairedW323 0 x.1 : ℝ) := by exact_mod_cast hnat
      have hrhs : (if (1 : Fin 2).1 = 0 then pairedU323 x.1 else pairedW323 (0 : Fin 2).1 x.1) =
          pairedW323 0 x.1 := rfl
      rw [hp0, hp1, hp2, zero_mul, add_zero, hrhs]
      simp only [Fin.isValue, Fin.val_one]
      field_simp [hH_pos.ne']; linarith only [hnatR]
    · have hp0 : (decL (fun pos => if pos.1 = 0 then (1 : Fin 2) else (1 : Fin 2)) 0).probs
          (0 : Fin 3) = 0 := by simp [decL]
      have hp1 : (decL (fun pos => if pos.1 = 0 then (1 : Fin 2) else (1 : Fin 2)) 0).probs
          (1 : Fin 3) = 1 := by simp [decL]
      have hp2 : (decL (fun pos => if pos.1 = 0 then (1 : Fin 2) else (1 : Fin 2)) 0).probs
          (2 : Fin 3) = 0 := by simp [decL]
      have hnat : rawLoss323 x.1 1 1 = pairedW323 1 x.1 := by fin_cases x <;> decide
      rw [hp0, hp1, hp2, zero_mul, one_mul, zero_mul, zero_add, add_zero]
      simp only [Fin.isValue, Fin.val_one, hnat]
      simp
  have hdec2 : ∀ (q : Fin 2 → Fin 2) (u : Word 3 2),
      (∑ pos : Fin 2, ∑ a : Fin 3, (decL q pos).probs a * (table323.c (u pos) (q pos) a : ℝ)) ≤
      lL u := by
    intro q u
    have hok := joint323_ok
    simp only [checkJoint323, List.all_eq_true, List.mem_range] at hok
    have hnat := of_decide_eq_true (hok (q 0).1 (q 0).2 (q 1).1 (q 1).2 (u 0).1 (u 0).2
      (u 1).1 (u 1).2)
    have hp0 : (∑ a : Fin 3, (decL q 0).probs a * (table323.c (u 0) (q 0) a : ℝ)) =
        ((if (q 0).1 = 0 then pairedU323 (u 0).1 else pairedW323 (q 1).1 (u 0).1 : ℕ) : ℝ) /
          H323 := by
      have hq_eq : (fun pos : Fin 2 => if pos.1 = 0 then q 0 else q 1) = q :=
        funext fun pos => by fin_cases pos <;> rfl
      have h := hdec1 (q 0) (q 1) (u 0)
      erw [hq_eq] at h
      exact h
    have hp1 : (∑ a : Fin 3, (decL q 1).probs a * (table323.c (u 1) (q 1) a : ℝ)) =
        ((if (q 1).1 = 0 then pairedU323 (u 1).1 else pairedW323 (q 0).1 (u 1).1 : ℕ) : ℝ) /
          H323 := by
      have hdec_eq : decL q 1 = decL (fun pos : Fin 2 => if pos.1 = 0 then q 1 else q 0) 0 := rfl
      rw [hdec_eq]
      exact hdec1 (q 1) (q 0) (u 1)
    have hL_eq : L323Raw (u 0) (u 1) =
        match (u 0).1, (u 1).1 with
        | 0, 0 => 21 | 0, 1 => 13 | 0, 2 => 22
        | 1, 0 => 13 | 1, 1 => 24 | 1, 2 => 21
        | 2, 0 => 22 | 2, 1 => 21 | _, _ => 18 := by
      obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
      obtain ⟨x1, hx1⟩ : ∃ x1 : Fin 3, u 1 = x1 := ⟨u 1, rfl⟩
      rw [hx0, hx1]
      fin_cases x0 <;> fin_cases x1 <;> rfl
    rw [Fin.sum_univ_two, hp0, hp1, ← add_div]
    dsimp [lL]; rw [hL_eq]
    refine div_le_div_of_nonneg_right ?_ hH_pos.le
    exact_mod_cast hnat
  refine ⟨fun u => by dsimp [lL]; positivity, fun u => ?_, fun μ hμ => ?_⟩
  · have h24 : L323Raw (u 0) (u 1) ≤ 24 := by
      obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
      obtain ⟨x1, hx1⟩ : ∃ x1 : Fin 3, u 1 = x1 := ⟨u 1, rfl⟩
      rw [hx0, hx1]
      fin_cases x0 <;> fin_cases x1 <;> decide
    have hH24 : (24 : ℝ) ≤ 2 * H323 := by norm_num [H323]
    dsimp [lL]; rw [div_le_iff₀ hH_pos]
    have hR : (L323Raw (u 0) (u 1) : ℝ) ≤ 24 := by exact_mod_cast h24
    have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by erw [pnat_two_val, Nat.cast_two]
    rw [h2_eq]
    linarith
  · let m_pos : Fin 2 → Fin table323.X → ℝ := fun pos x =>
      ∑ u : Word table323.X (2 : ℕ+).1, if u pos = x then μ u else 0
    have hqBest_ex : ∀ pos : Fin 2, ∃ q0 : Fin table323.Q,
        g table323 (m_pos pos) = h_q table323 (m_pos pos) q0 := fun pos => by
      obtain ⟨q0, _, hq0⟩ := Finset.univ.exists_mem_eq_sup' (fin_univ_nonempty table323.hQ)
        (fun q => h_q table323 (m_pos pos) q)
      exact ⟨q0, hq0⟩
    choose qBest hqBest using hqBest_ex
    calc ∑ pos : Fin 2, g table323 (m_pos pos)
        = ∑ pos : Fin 2, h_q table323 (m_pos pos) (qBest pos) :=
          Finset.sum_congr rfl (fun pos _ => hqBest pos)
      _ ≤ ∑ pos : Fin 2, ∑ act : Fin table323.A, (decL qBest pos).probs act *
            ∑ x : Fin table323.X, m_pos pos x * (table323.c x (qBest pos) act : ℝ) := by
          refine Finset.sum_le_sum (fun pos _ => ?_)
          calc h_q table323 (m_pos pos) (qBest pos) =
                  ∑ act : Fin table323.A, (decL qBest pos).probs act *
                    h_q table323 (m_pos pos) (qBest pos) := by
                rw [← Finset.sum_mul, (decL qBest pos).sum_one, one_mul]
            _ ≤ _ := Finset.sum_le_sum (fun act _ => mul_le_mul_of_nonneg_left
                (Finset.inf'_le _ (Finset.mem_univ act)) ((decL qBest pos).nonneg act))
      _ = ∑ u : Word table323.X 2, μ u * ∑ pos : Fin 2, ∑ act : Fin table323.A,
            (decL qBest pos).probs act * (table323.c (u pos) (qBest pos) act : ℝ) := by
          have hswap : ∀ pos : Fin 2, ∀ act : Fin table323.A,
              ∑ x : Fin table323.X, m_pos pos x * (table323.c x (qBest pos) act : ℝ) =
              ∑ u : Word table323.X 2, μ u * (table323.c (u pos) (qBest pos) act : ℝ) :=
              fun pos act => by
            calc ∑ x : Fin table323.X, m_pos pos x * (table323.c x (qBest pos) act : ℝ)
                = ∑ x, ∑ u, if u pos = x then μ u * (table323.c x (qBest pos) act : ℝ) else 0 := by
                  refine Finset.sum_congr rfl (fun x _ => ?_)
                  dsimp [m_pos]; rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl (fun u _ => by by_cases h : u pos = x <;> simp [h])
              _ = ∑ u, ∑ x, if u pos = x then μ u * (table323.c x (qBest pos) act : ℝ) else 0 :=
                  Finset.sum_comm
              _ = ∑ u, μ u * (table323.c (u pos) (qBest pos) act : ℝ) :=
                  Finset.sum_congr rfl (fun u _ => by simp)
          have hlhs_eq : ∑ pos : Fin 2, ∑ act : Fin table323.A, (decL qBest pos).probs act *
                ∑ x : Fin table323.X, m_pos pos x * (table323.c x (qBest pos) act : ℝ) =
              ∑ pos : Fin 2, ∑ act : Fin table323.A, ∑ u : Word table323.X 2,
                (decL qBest pos).probs act * (μ u * (table323.c (u pos) (qBest pos) act : ℝ)) := by
            simp_rw [hswap, Finset.mul_sum]
          rw [hlhs_eq]
          rw [Finset.sum_congr rfl (fun pos _ => Finset.sum_comm), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun pos _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun act _ => by ring)
      _ ≤ ∑ u : Word table323.X 2, μ u * lL u := Finset.sum_le_sum (fun u _ =>
          mul_le_mul_of_nonneg_left (hdec2 qBest u) (hμ.1 u))

private noncomputable def w323 (t : ℝ) : Fin 3 → ℝ :=
  let z := t⁻¹
  let p := z ^ 3
  let S := (1 - p) / p ^ 2 + p / (1 + p) + 1
  ![((1 - p) / p ^ 2) / S, (p / (1 + p)) / S, 1 / S]

private noncomputable def theta323 (t : ℝ) : Fin 3 → ℝ :=
  let z := t⁻¹
  let p := z ^ 3
  let b := p ^ 3 / ((1 + p + p ^ 2) * (1 + 2 * p ^ 3))
  ![b, p ^ 2 * b, 1 - b - p ^ 2 * b]

noncomputable def v323 (t : ℝ) : ℝ :=
  let z := t⁻¹
  let p := z ^ 3
  p ^ 3 - p ^ 6 * (1 - p) / (1 + 2 * p ^ 3)

private noncomputable def M323 (z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![z ^ 18, z ^ 9, z ^ 9], ![1, z ^ 6, z ^ 12], ![z ^ 15, z ^ 12, z ^ 9]]

private lemma w323_S_eq {t : ℝ} (ht : t ≠ 0) (ht3 : t ^ 3 + 1 ≠ 0) :
    let z := t⁻¹
    let p := z ^ 3
    (1 - p) / p ^ 2 + p / (1 + p) + 1 = (t ^ 9 + 2) / (t ^ 3 + 1) := by
  intro z p
  have h1 : 1 + p = (t ^ 3 + 1) / t ^ 3 := by
    dsimp only [p, z]
    rw [eq_div_iff (pow_ne_zero 3 ht), add_mul, one_mul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 3 ht), add_comm]
  have hp_eq : p = 1 / t ^ 3 := by dsimp only [p, z]; rw [inv_pow, one_div]
  rw [h1, hp_eq]
  field_simp [ht, ht3]
  ring

private lemma w323_elems_eq {t : ℝ} (ht : t ≠ 0) (ht3 : t ^ 3 + 1 ≠ 0) (ht9 : t ^ 9 + 2 ≠ 0) :
    w323 t 0 = (t ^ 9 - t ^ 3) / (t ^ 9 + 2) ∧
    w323 t 1 = 1 / (t ^ 9 + 2) ∧
    w323 t 2 = (t ^ 3 + 1) / (t ^ 9 + 2) := by
  have hS := w323_S_eq ht ht3
  have h1 : 1 + (t⁻¹ : ℝ) ^ 3 = (t ^ 3 + 1) / t ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 ht), add_mul, one_mul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 3 ht), add_comm]
  have hp_eq : (t⁻¹ : ℝ) ^ 3 = 1 / t ^ 3 := by rw [inv_pow, one_div]
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [w323, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · rw [hS, hp_eq]; field_simp [ht, ht3, ht9]; ring
  · rw [hS, h1, hp_eq]; field_simp [ht, ht3, ht9]
  · change 1 / _ = _
    rw [hS, one_div_div]

private lemma v323_eq_frac {t : ℝ} (ht : t ≠ 0) (ht9 : t ^ 9 + 2 ≠ 0) :
    v323 t = (t ^ 12 + t ^ 3 + 1) / (t ^ 12 * (t ^ 9 + 2)) := by
  have hden : 1 + 2 * ((t⁻¹ : ℝ) ^ 3) ^ 3 = (t ^ 9 + 2) / t ^ 9 := by
    rw [eq_div_iff (pow_ne_zero 9 ht), add_mul, one_mul, mul_assoc, ← pow_mul,
      show 3 * 3 = 9 by decide, inv_pow, inv_mul_cancel₀ (pow_ne_zero 9 ht), mul_one, add_comm]
  have hp_eq : (t⁻¹ : ℝ) ^ 3 = 1 / t ^ 3 := by rw [inv_pow, one_div]
  dsimp only [v323]
  rw [hden, hp_eq]
  field_simp [ht, ht9]
  ring

private lemma w323_prob {t : ℝ} (ht_lo : 1 ≤ t) (_ht_hi : t ≤ 41 / 40) : IsProbDist (w323 t) := by
  let z := t⁻¹
  let p := z ^ 3
  have ht_pos : 0 < t := by linarith
  have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_le1 : z ≤ 1 := inv_le_one_of_one_le₀ ht_lo
  have hp_pos : 0 < p := pow_pos hz_pos 3
  have hp_le1 : p ≤ 1 := pow_le_one₀ hz_pos.le hz_le1
  have hS_pos : 0 < (1 - p) / p ^ 2 + p / (1 + p) + 1 := by
    have h1 : 0 ≤ (1 - p) / p ^ 2 := div_nonneg (sub_nonneg.mpr hp_le1) (pow_nonneg hp_pos.le 2)
    have h2 : 0 ≤ p / (1 + p) := by positivity
    linarith
  refine ⟨fun i => by
    fin_cases i <;> dsimp [w323]
    · exact div_nonneg
        (div_nonneg (sub_nonneg.mpr hp_le1) (pow_nonneg hp_pos.le 2)) hS_pos.le
    · positivity
    · positivity, ?_⟩
  have hht3 : t ^ 3 + 1 ≠ 0 := by positivity
  have hht9 : t ^ 9 + 2 ≠ 0 := by positivity
  obtain ⟨hw0, hw1, hw2⟩ := w323_elems_eq ht_pos.ne' hht3 hht9
  rw [Fin.sum_univ_three, hw0, hw1, hw2, ← add_div, ← add_div, div_eq_one_iff_eq hht9]
  ring

private lemma theta323_bounds {t : ℝ} (ht_lo : 1 ≤ t) (ht_hi : t ≤ 41 / 40) :
    IsProbDist (theta323 t) ∧ ∀ i : Fin 3, (3 / 40 : ℝ) < theta323 t i := by
  let z := t⁻¹
  let p := z ^ 3
  have ht_pos : 0 < t := by linarith
  have hz_ge : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [inv_eq_one_div, le_div_iff₀ ht_pos]; linarith [ht_hi]
  have hz_le1 : z ≤ 1 := inv_le_one_of_one_le₀ ht_lo
  have hp_ge : (40 / 41 : ℝ) ^ 3 ≤ p := pow_le_pow_left₀ (by norm_num) hz_ge 3
  have hp_le1 : p ≤ 1 := pow_le_one₀ (by linarith) hz_le1
  have hz15_gt : (9 / 10 : ℝ) * (3 / 4 : ℝ) < z ^ 15 := by
    have := pow_le_pow_left₀ (by norm_num) hz_ge 15
    linarith [this, (by norm_num : (9 / 10 : ℝ) * (3 / 4 : ℝ) < (40 / 41 : ℝ) ^ 15)]
  have hden_le9 : (1 + p + p ^ 2) * (1 + 2 * p ^ 3) ≤ 9 := by
    have h1 : 1 + p + p ^ 2 ≤ 3 := by nlinarith
    have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ (by linarith : 0 ≤ p) hp_le1
    have h2 : 1 + 2 * p ^ 3 ≤ 3 := by linarith only [hp3]
    nlinarith only [h1, h2, (by positivity : 0 ≤ 1 + p + p ^ 2),
      (by positivity : 0 ≤ 1 + 2 * p ^ 3)]
  have hden_pos : 0 < (1 + p + p ^ 2) * (1 + 2 * p ^ 3) := by positivity
  let b := p ^ 3 / ((1 + p + p ^ 2) * (1 + 2 * p ^ 3))
  have hb_gt : (3 / 40 : ℝ) < b := by
    have hp3_eq : p ^ 3 = z ^ 9 := by dsimp [p]; ring
    have hp5_eq : p ^ 5 = z ^ 15 := by dsimp [p]; ring
    have hz15_le_z9 : z ^ 15 ≤ z ^ 9 := pow_le_pow_of_le_one (by linarith) hz_le1 (by decide)
    have hz15_lb : (27 / 40 : ℝ) < z ^ 15 := by linarith
    have h9 : (27 / 40 : ℝ) < p ^ 3 := by linarith
    dsimp [b]
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hp2b_gt : (3 / 40 : ℝ) < p ^ 2 * b := by
    have hp5_eq : p ^ 2 * p ^ 3 = z ^ 15 := by dsimp [p]; ring
    have hnum : (27 / 40 : ℝ) < p ^ 2 * p ^ 3 := by linarith
    calc (3 / 40 : ℝ) < (p ^ 2 * p ^ 3) / 9 := by linarith
      _ ≤ (p ^ 2 * p ^ 3) / ((1 + p + p ^ 2) * (1 + 2 * p ^ 3)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le9
      _ = p ^ 2 * b := by dsimp [b]; ring
  have hb_le_third : b ≤ 1 / 3 := by
    have h1 : 1 ≤ 1 + 2 * p ^ 3 := le_add_of_nonneg_right (by positivity)
    have h2 : p ^ 3 ≤ 1 := pow_le_one₀ (by linarith) hp_le1
    have h3 : 3 * p ^ 3 ≤ (1 + p + p ^ 2) * (1 + 2 * p ^ 3) := by
      have hp1 : p ^ 3 ≤ p ^ 2 := by nlinarith
      have hp0 : p ^ 3 ≤ p := by nlinarith
      nlinarith
    dsimp [b]; rw [div_le_iff₀ hden_pos]; linarith
  have h1mb_gt : (3 / 40 : ℝ) < 1 - b - p ^ 2 * b := by
    have hp2_le1 : p ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hp_le1
    have hb_nn : 0 ≤ b := by positivity
    have : p ^ 2 * b ≤ b := mul_le_of_le_one_left hb_nn hp2_le1
    linarith
  refine ⟨⟨fun i => by fin_cases i <;> dsimp [theta323] <;> linarith, by
    rw [Fin.sum_univ_three]; dsimp [theta323]; ring⟩, fun i => by
    fin_cases i <;> dsimp [theta323] <;> assumption⟩

private lemma w323_M_eq_v {t : ℝ} (ht : 0 < t) :
    ∀ j : Fin 3, ∑ i : Fin 3, w323 t i * M323 t⁻¹ i j = v323 t := by
  intro j
  have h1t3 : t ^ 3 + 1 ≠ 0 := by positivity
  have h2t9 : t ^ 9 + 2 ≠ 0 := by positivity
  obtain ⟨hw0, hw1, hw2⟩ := w323_elems_eq ht.ne' h1t3 h2t9
  have hv := v323_eq_frac ht.ne' h2t9
  rw [Fin.sum_univ_three]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals
    simp only [M323, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [hw0, hw1, hw2, hv]
    simp_rw [inv_eq_one_div]
    field_simp [ht.ne', h2t9]; ring

private lemma M_theta323_eq_v {t : ℝ} (ht : 0 < t) :
    ∀ i : Fin 3, ∑ j : Fin 3, M323 t⁻¹ i j * theta323 t j = v323 t := by
  intro i
  have hden : (1 + (t⁻¹) ^ 3 + ((t⁻¹) ^ 3) ^ 2) * (1 + 2 * ((t⁻¹) ^ 3) ^ 3) ≠ 0 := by positivity
  have h1p' : 1 + t⁻¹ ^ 3 ≠ 0 := by positivity
  have hden1 : 1 + t ^ 3 + t ^ 6 ≠ 0 := by positivity
  have hden2 : 2 + t ^ 9 ≠ 0 := by positivity
  rw [Fin.sum_univ_three]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals
    dsimp only [M323, theta323, v323]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    field_simp [ht.ne', hden, h1p', hden1, hden2]; ring

private lemma table323_l_prime_v_le {t : ℝ} (ht_pos : 0 < t) (hz_le1 : t⁻¹ ≤ 1)
    (hw : IsProbDist (w323 t)) (l' : Fin 3 → ℝ) (hl0 : 9 ≤ l' 0) (hl2 : 9 ≤ l' 2)
    (hl1 : 0 ≤ l' 1) (h01 : 36 ≤ 2 * l' 0 + 3 * l' 1) (h12 : 30 ≤ l' 1 + 2 * l' 2) :
    ∑ x : Fin 3, w323 t x * (t⁻¹) ^ (l' x) ≤ v323 t := by
  let z : ℝ := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos
  let vA : Fin 3 → ℝ := fun x => if x.1 = 0 then 18 else if x.1 = 1 then 0 else 15
  let vB : Fin 3 → ℝ := fun x => if x.1 = 0 then 9 else if x.1 = 1 then 6 else 12
  let vC : Fin 3 → ℝ := fun x => if x.1 = 0 then 9 else if x.1 = 1 then 12 else 9
  have hA_v : ∑ x : Fin 3, w323 t x * z ^ (vA x) = v323 t := by
    have h1 := w323_M_eq_v ht_pos 0
    rw [Fin.sum_univ_three] at h1 ⊢
    simpa [vA, M323, z, Real.rpow_natCast] using h1
  have hB_v : ∑ x : Fin 3, w323 t x * z ^ (vB x) = v323 t := by
    have h1 := w323_M_eq_v ht_pos 1
    rw [Fin.sum_univ_three] at h1 ⊢
    simpa [vB, M323, z, Real.rpow_natCast] using h1
  have hC_v : ∑ x : Fin 3, w323 t x * z ^ (vC x) = v323 t := by
    have h1 := w323_M_eq_v ht_pos 2
    rw [Fin.sum_univ_three] at h1 ⊢
    simpa [vC, M323, z, Real.rpow_natCast] using h1
  have hconv := rpow_base_convexOn hz_pos
  by_cases h1_12 : 12 ≤ l' 1
  · refine le_trans (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le1 (by
          fin_cases x <;> (dsimp [vC]; linarith only [hl0, hl2, h1_12]))) (hw.1 x))) hC_v.le
  · push Not at h1_12
    by_cases h1_6 : 6 ≤ l' 1
    · let lam : ℝ := (12 - l' 1) / 6
      have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith only [h1_12]
      have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith only [h1_6]
      have hcomb : ∀ x : Fin 3, (1 - lam) * vC x + lam * vB x ≤ l' x := by
        intro x; fin_cases x
        · dsimp [lam, vC, vB]; linarith only [hl0]
        · dsimp [lam, vC, vB]; linarith only [h1_6, h1_12]
        · dsimp [lam, vC, vB]; linarith only [h12]
      calc ∑ x : Fin 3, w323 t x * z ^ (l' x)
          ≤ ∑ x : Fin 3, w323 t x * ((1 - lam) * z ^ (vC x) + lam * z ^ (vB x)) := by
            refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hw.1 x))
            have h1 := Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le1 (hcomb x)
            have h2 := hconv.2 (Set.mem_univ (vC x)) (Set.mem_univ (vB x))
              (sub_nonneg.mpr hlam1) hlam0 (by ring)
            simp only [smul_eq_mul] at h2
            exact le_trans h1 h2
        _ = (1 - lam) * v323 t + lam * v323 t := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have hL : ∑ x, w323 t x * ((1 - lam) * z ^ (vC x)) = (1 - lam) * v323 t := by
              calc _ = (1 - lam) * ∑ x, w323 t x * z ^ (vC x) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
                _ = (1 - lam) * v323 t := by rw [hC_v]
            have hR : ∑ x, w323 t x * (lam * z ^ (vB x)) = lam * v323 t := by
              calc _ = lam * ∑ x, w323 t x * z ^ (vB x) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
                _ = lam * v323 t := by rw [hB_v]
            rw [hL, hR]
        _ = v323 t := by ring
    · push Not at h1_6
      let lam : ℝ := l' 1 / 6
      have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith only [hl1]
      have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith only [h1_6]
      have hcomb : ∀ x : Fin 3, (1 - lam) * vA x + lam * vB x ≤ l' x := by
        intro x; fin_cases x
        · dsimp [lam, vA, vB]; linarith only [h01]
        · dsimp [lam, vA, vB]; linarith only [hl1, h1_6]
        · dsimp [lam, vA, vB]; linarith only [h12, hl2, h1_6]
      calc ∑ x : Fin 3, w323 t x * z ^ (l' x)
          ≤ ∑ x : Fin 3, w323 t x * ((1 - lam) * z ^ (vA x) + lam * z ^ (vB x)) := by
            refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hw.1 x))
            have h1 := Real.rpow_le_rpow_of_exponent_ge hz_pos hz_le1 (hcomb x)
            have h2 := hconv.2 (Set.mem_univ (vA x)) (Set.mem_univ (vB x))
              (sub_nonneg.mpr hlam1) hlam0 (by ring)
            simp only [smul_eq_mul] at h2
            exact le_trans h1 h2
        _ = (1 - lam) * v323 t + lam * v323 t := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have hL : ∑ x, w323 t x * ((1 - lam) * z ^ (vA x)) = (1 - lam) * v323 t := by
              calc _ = (1 - lam) * ∑ x, w323 t x * z ^ (vA x) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
                _ = (1 - lam) * v323 t := by rw [hA_v]
            have hR : ∑ x, w323 t x * (lam * z ^ (vB x)) = lam * v323 t := by
              calc _ = lam * ∑ x, w323 t x * z ^ (vB x) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
                _ = lam * v323 t := by rw [hB_v]
            rw [hL, hR]
        _ = v323 t := by ring

private lemma table323_V1_bounds {t : ℝ} (ht_lo : 1 < t) (ht_hi : t ≤ 41 / 40) :
    v323 t ≤ V_b table323 1 ((H323 : ℝ) * log2 t) ∧
    V_b table323 1 ((H323 : ℝ) * log2 t) ≤ v323 t + 90 / (H323 : ℝ) := by
  have ht_pos : 0 < t := by linarith
  let z : ℝ := t⁻¹
  let p : ℝ := z ^ 3
  have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_lt1 : z < 1 := inv_lt_one_of_one_lt₀ ht_lo
  have hz_ge : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [inv_eq_one_div, le_div_iff₀ ht_pos]; linarith [ht_hi]
  have hp_pos : 0 < p := pow_pos hz_pos 3
  have hp_lt1 : p < 1 := pow_lt_one₀ hz_pos.le hz_lt1 (by decide)
  have hp_ge : (40 / 41 : ℝ) ^ 3 ≤ p := pow_le_pow_left₀ (by norm_num) hz_ge 3
  have hH_pos : (0 : ℝ) < (H323 : ℝ) := Nat.cast_pos.mpr (by unfold H323; positivity)
  let s : ℝ := (H323 : ℝ) * log2 t
  have hs_nn : 0 ≤ s := mul_nonneg hH_pos.le (log2_nonneg ht_lo.le)
  have hpow_z : ∀ x : ℝ, (2 : ℝ) ^ (-s * (x / H323)) = z ^ x := fun x => by
    have heq : -s * (x / H323) = log2 t * (-x) := by dsimp [s]; field [hH_pos.ne']
    rw [heq, Real.rpow_mul (by norm_num), two_rpow_log2_eq ht_pos, Real.rpow_neg ht_pos.le,
      Real.inv_rpow ht_pos.le]
  let lA : Fin 3 → ℝ := fun x => if x.1 = 0 then 18 / H323 else if x.1 = 1 then 0 else 15 / H323
  let lB : Fin 3 → ℝ :=
    fun x => if x.1 = 0 then 9 / H323 else if x.1 = 1 then 6 / H323 else 12 / H323
  let lC : Fin 3 → ℝ :=
    fun x => if x.1 = 0 then 9 / H323 else if x.1 = 1 then 12 / H323 else 9 / H323
  have hlA : IsUpperVector table323 1 (fun u => lA (u 0)) := by
    convert table323_one_letter_strategy 1 (by norm_num) (by norm_num) using 1
    ext u
    obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
    rw [hx0]; fin_cases x0 <;> (dsimp [lA]; norm_num)
  have hlB : IsUpperVector table323 1 (fun u => lB (u 0)) := by
    convert table323_one_letter_strategy (1 / 2) (by norm_num) (by norm_num) using 1
    ext u
    obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
    rw [hx0]; fin_cases x0 <;> (dsimp [lB]; norm_num)
  have hlC : IsUpperVector table323 1 (fun u => lC (u 0)) := by
    convert table323_one_letter_strategy 0 (by norm_num) (by norm_num) using 1
    ext u
    obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
    rw [hx0]; fin_cases x0 <;> (dsimp [lC]; norm_num)
  let e1 : Word table323.X 1 ≃ Fin 3 :=
    { toFun := fun u => u 0, invFun := fun x _ => x,
      left_inv := fun u => by ext i; rw [Subsingleton.elim i 0], right_inv := fun _ => rfl }
  have hlb : v323 t ≤ V_b table323 1 s := by
    refine le_csInf (ch03_outer_Vb_nonempty table323 1 s) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hbdd : BddAbove { w : ℝ | ∃ l : Word table323.X 1 → ℝ, IsUpperVector table323 1 l ∧
        w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
      refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
      calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_nn) (hl.1 u)))
              (hP.1 u))
        _ = 1 := by simpa using hP.2
    let lcol : Fin 3 → Word table323.X 1 → ℝ := fun j u =>
      if j.1 = 0 then lA (u 0) else if j.1 = 1 then lB (u 0) else lC (u 0)
    have hlcol_uv : ∀ j, IsUpperVector table323 1 (lcol j) := fun j => by
      fin_cases j <;> [exact hlA; exact hlB; exact hlC]
    have hpt_M : ∀ u : Word table323.X 1,
        (∑ j : Fin 3, theta323 t j * (2 : ℝ) ^ (-s * lcol j u)) = v323 t := by
      intro u
      have hterm : ∀ j : Fin 3, (2 : ℝ) ^ (-s * lcol j u) = M323 z (u 0) j := fun j => by
        obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
        dsimp [lcol]; rw [hx0]
        fin_cases x0 <;> fin_cases j
        all_goals dsimp [lA, lB, lC, M323]
        all_goals first
          | simp only [mul_zero, Real.rpow_zero]
          | (rw [hpow_z, ← Real.rpow_natCast]; norm_num)
      simp_rw [hterm, mul_comm (theta323 t _)]
      exact M_theta323_eq_v ht_pos (u 0)
    have havg : v323 t = ∑ j : Fin 3, theta323 t j *
        ∑ u : Word table323.X 1, P u * (2 : ℝ) ^ (-s * lcol j u) := by
      calc v323 t = ∑ u, P u * v323 t := by rw [← Finset.sum_mul, hP.2, one_mul]
        _ = ∑ u, P u * ∑ j, theta323 t j * (2 : ℝ) ^ (-s * lcol j u) :=
            Finset.sum_congr rfl (fun u _ => by rw [hpt_M u])
        _ = ∑ j, theta323 t j * ∑ u, P u * (2 : ℝ) ^ (-s * lcol j u) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun u _ => by ring))
    have hth := (theta323_bounds ht_lo.le ht_hi).1
    by_contra hlt; push Not at hlt
    have hall : ∀ j : Fin 3, ∑ u, P u * (2 : ℝ) ^ (-s * lcol j u) < v323 t := fun j =>
      lt_of_le_of_lt (le_csSup hbdd ⟨lcol j, hlcol_uv j, rfl⟩) hlt
    have hex_pos : ∃ j0, 0 < theta323 t j0 := by
      by_contra h0; push Not at h0
      have : ∑ j, theta323 t j ≤ 0 := Finset.sum_nonpos (fun j _ => h0 j)
      linarith [hth.2]
    obtain ⟨j0, hj0⟩ := hex_pos
    have hsum_lt : ∑ j : Fin 3, theta323 t j * ∑ u, P u * (2 : ℝ) ^ (-s * lcol j u) < v323 t := by
      calc _ < ∑ j, theta323 t j * v323 t := Finset.sum_lt_sum (fun j _ =>
              mul_le_mul_of_nonneg_left (hall j).le (hth.1 j))
            ⟨j0, Finset.mem_univ j0, mul_lt_mul_of_pos_left (hall j0) hj0⟩
        _ = v323 t := by rw [← Finset.sum_mul, hth.2, one_mul]
    exact lt_irrefl _ (havg ▸ hsum_lt)
  have hub : V_b table323 1 s ≤ v323 t + 90 / (H323 : ℝ) := by
    have hw := w323_prob ht_lo.le ht_hi
    let Pw : Word table323.X 1 → ℝ := fun u => w323 t (u 0)
    have hPw : IsProbDist Pw := ⟨fun u => hw.1 _, by
      have hs_eq : (∑ x : Word table323.X 1, Pw x) = ∑ x : Fin 3, w323 t x := by
        erw [← Equiv.sum_comp e1.symm]
      exact hs_eq.trans hw.2⟩
    refine le_trans (csInf_le ⟨0, by
      rintro v ⟨P', hP', rfl⟩
      exact le_trans (Finset.sum_nonneg (fun u _ =>
        mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))
        (le_csSup ⟨1, by
          rintro w ⟨l, hl, rfl⟩
          calc ∑ u, P' u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P' u * 1 :=
                Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                  (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_nn) (hl.1 u)))
                  (hP'.1 u))
            _ = 1 := by simpa using hP'.2⟩
          ⟨fun _ => 1,
            by simpa only [pnat_one_val, Nat.cast_one] using const_upperVector table323 1,
            rfl⟩)⟩ ⟨Pw, hPw, rfl⟩) ?_
    refine csSup_le (ch03_inner_Vb_nonempty table323 1 s Pw) ?_
    rintro _ ⟨l, hl, rfl⟩
    let lr : Fin 3 → ℝ := fun x => (H323 : ℝ) * l (fun _ => x)
    have hlr_nn : ∀ x, 0 ≤ lr x := fun x => mul_nonneg hH_pos.le (hl.1 _)
    have hl_eq : ∀ u : Word table323.X 1, (2 : ℝ) ^ (-s * l u) = z ^ (lr (u 0)) := fun u => by
      have hu : l u = lr (u 0) / H323 := by
        have hu0 : l u = l (e1.symm (u 0)) := congrArg l (e1.symm_apply_apply u).symm
        dsimp [lr, e1]
        rw [hu0]
        exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
      rw [hu, hpow_z]
    erw [← Equiv.sum_comp e1.symm]
    have hsum_rew : (∑ x : Fin 3, Pw (e1.symm x) * (2 : ℝ) ^ (-s * l (e1.symm x))) =
        ∑ x : Fin 3, w323 t x * z ^ (lr x) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hl_eq]; rfl
    rw [hsum_rew]
    have hw1_ge : (3 / 10 : ℝ) ≤ w323 t 1 := by
      have hp_num : (48 / 100 : ℝ) ≤ p / (1 + p) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hp_lb : (924 / 1000 : ℝ) ≤ p := by
          linarith [hp_ge, (by norm_num : (924 / 1000 : ℝ) ≤ (40 / 41 : ℝ) ^ 3)]
        nlinarith
      have h_1mp : (1 - p) / p ^ 2 ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hp_lb : (924 / 1000 : ℝ) ≤ p := by
          linarith [hp_ge, (by norm_num : (924 / 1000 : ℝ) ≤ (40 / 41 : ℝ) ^ 3)]
        nlinarith
      have hS_ub : (1 - p) / p ^ 2 + p / (1 + p) + 1 ≤ 8 / 5 := by
        have hp_half : p / (1 + p) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hS_pos : 0 < (1 - p) / p ^ 2 + p / (1 + p) + 1 := by positivity
      dsimp [w323]
      rw [le_div_iff₀ hS_pos]
      nlinarith
    have hw2_ge_w1 : w323 t 1 ≤ w323 t 2 := by
      dsimp [w323]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [div_le_one (by positivity)]; linarith [hp_pos]
    have hw2_ge : (3 / 10 : ℝ) ≤ w323 t 2 := le_trans hw1_ge hw2_ge_w1
    have hv_ge_z10 : z ^ 10 ≤ v323 t := by
      have hid : (1 + 2 * z ^ 9) - z ^ 9 * (1 + z + z ^ 2) =
          (1 - z ^ 9) + z ^ 9 * (2 - z - z ^ 2) := by ring
      have h1z9 : 0 ≤ 1 - z ^ 9 := sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)
      have h2zz : 0 ≤ 2 - z - z ^ 2 := by nlinarith [hz_pos, hz_lt1]
      have hden : 0 < 1 + 2 * z ^ 9 := by positivity
      have hineq : z ^ 9 * (1 - z ^ 3) / (1 + 2 * z ^ 9) ≤ 1 - z := by
        rw [div_le_iff₀ hden]
        have hfac : z ^ 9 * (1 - z ^ 3) = (1 - z) * (z ^ 9 * (1 + z + z ^ 2)) := by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith only [hid, h1z9, h2zz, pow_nonneg hz_pos.le 9]) (by linarith only [hz_lt1])
      have hmul : z ^ 10 ≤ z ^ 9 * (1 - z ^ 9 * (1 - z ^ 3) / (1 + 2 * z ^ 9)) := by
        have : z ^ 10 = z ^ 9 * z := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hz_pos.le 9)
      have hv_eq : v323 t = z ^ 9 * (1 - z ^ 9 * (1 - z ^ 3) / (1 + 2 * z ^ 9)) := by
        dsimp [v323, p]; ring
      linarith
    have hz10_lb : 1 - 10 * (t - 1) ≤ z ^ 10 := by
      have h1_sub : 1 - (t - 1) ≤ z := by
        dsimp [z]
        rw [← sub_nonneg, show t⁻¹ - (1 - (t - 1)) = (t - 1) ^ 2 / t by
          field_simp [ht_pos.ne']; ring]
        exact div_nonneg (sq_nonneg _) ht_pos.le
      have hbern := one_add_mul_le_pow (by linarith [ht_hi] : (-2 : ℝ) ≤ -(t - 1)) 10
      calc 1 - 10 * (t - 1) = 1 + (10 : ℕ) * (-(t - 1)) := by push_cast; ring
        _ ≤ (1 + -(t - 1)) ^ 10 := hbern
        _ = (1 - (t - 1)) ^ 10 := by ring_nf
        _ ≤ z ^ 10 := pow_le_pow_left₀ (by linarith) h1_sub 10
    have h200 : (100 / 3 : ℝ) * (t - 1) ≤ 1 - z ^ 200 := by
      have ht200 : 1 + 200 * (t - 1) ≤ t ^ 200 := by
        have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t - 1) 200
        simpa [add_sub_cancel] using h
      have hinv200 : z ^ 200 ≤ (1 + 200 * (t - 1))⁻¹ := by
        dsimp [z]; rw [inv_pow]; exact inv_anti₀ (by linarith) ht200
      have h16 : 1 + 200 * (t - 1) ≤ 6 := by linarith
      have hfrac : (100 / 3 : ℝ) * (t - 1) ≤ 1 - (1 + 200 * (t - 1))⁻¹ := by
        have hpos : 0 < 1 + 200 * (t - 1) := by linarith
        rw [le_sub_iff_add_le, ← sub_nonneg]
        have heq : 1 - ((100 / 3 : ℝ) * (t - 1) + (1 + 200 * (t - 1))⁻¹) =
            (500 / 3 - 20000 / 3 * (t - 1)) * (t - 1) / (1 + 200 * (t - 1)) := by
          field_simp [hpos.ne']; ring
        rw [heq]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hpos.le
      linarith
    by_cases hbig12 : 200 < lr 1 ∨ 200 < lr 2
    · have hdz : ∀ x, z ^ (lr x) ≤ 1 := fun x => Real.rpow_le_one hz_pos.le hz_lt1.le (hlr_nn x)
      have hle_tail : ∑ x : Fin 3, w323 t x * z ^ (lr x) ≤ 1 - 10 * (t - 1) := by
        rcases hbig12 with hb1 | hb2
        · have hz200 : z ^ (lr 1) ≤ z ^ 200 := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le
              (by rw [Nat.cast_ofNat]; linarith)
          calc ∑ x : Fin 3, w323 t x * z ^ (lr x)
              = w323 t 0 * z ^ (lr 0) + w323 t 1 * z ^ (lr 1) + w323 t 2 * z ^ (lr 2) := by
                rw [Fin.sum_univ_three]
            _ ≤ w323 t 0 * 1 + w323 t 1 * z ^ 200 + w323 t 2 * 1 := by
                have h0 := mul_le_mul_of_nonneg_left (hdz 0) (hw.1 0)
                have h1 := mul_le_mul_of_nonneg_left hz200 (hw.1 1)
                have h2 := mul_le_mul_of_nonneg_left (hdz 2) (hw.1 2)
                linarith
            _ = 1 - w323 t 1 * (1 - z ^ 200) := by
                have hs := hw.2; rw [Fin.sum_univ_three] at hs; linarith
            _ ≤ 1 - (3 / 10) * ((100 / 3) * (t - 1)) := by
                have := mul_le_mul hw1_ge h200 (by linarith) (hw.1 1)
                linarith
            _ = 1 - 10 * (t - 1) := by ring
        · have hz200 : z ^ (lr 2) ≤ z ^ 200 := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le
              (by rw [Nat.cast_ofNat]; linarith)
          calc ∑ x : Fin 3, w323 t x * z ^ (lr x)
              = w323 t 0 * z ^ (lr 0) + w323 t 1 * z ^ (lr 1) + w323 t 2 * z ^ (lr 2) := by
                rw [Fin.sum_univ_three]
            _ ≤ w323 t 0 * 1 + w323 t 1 * 1 + w323 t 2 * z ^ 200 := by
                have h0 := mul_le_mul_of_nonneg_left (hdz 0) (hw.1 0)
                have h1 := mul_le_mul_of_nonneg_left (hdz 1) (hw.1 1)
                have h2 := mul_le_mul_of_nonneg_left hz200 (hw.1 2)
                linarith
            _ = 1 - w323 t 2 * (1 - z ^ 200) := by
                have hs := hw.2; rw [Fin.sum_univ_three] at hs; linarith
            _ ≤ 1 - (3 / 10) * ((100 / 3) * (t - 1)) := by
                have := mul_le_mul hw2_ge h200 (by linarith) (hw.1 2)
                linarith
            _ = 1 - 10 * (t - 1) := by ring
      linarith [hle_tail, hz10_lb, hv_ge_z10, (by positivity : (0 : ℝ) ≤ 90 / (H323 : ℝ))]
    · push Not at hbig12
      have hl1 : (∀ x, 0 ≤ l (fun _ => x) ∧ l (fun _ => x) ≤ 1) ∧
          ∀ p : Fin 3 → ℝ, IsProbDist p → g table323 p ≤ ∑ x : Fin 3, p x * l (fun _ => x) :=
        (isUpperVector_one_iff table323 (fun x => l (fun _ => x))).mp (by
          have : Subsingleton (Fin (1 : ℕ+).1) := by erw [pnat_one_val]; infer_instance
          convert hl using 1
          ext u; congr 1; ext r
          exact congrArg Fin.val (congrArg u (Subsingleton.elim _ r)))
      have h9H : (9 : ℝ) ≤ H323 := by norm_num [H323]
      have h9H_nn : (0 : ℝ) ≤ 9 / (H323 : ℝ) := by positivity
      have hguard2 : 9 - 1881 / (H323 : ℝ) ≤ lr 2 := by
        let pW : Fin 3 → ℝ := fun x =>
          if x.1 = 0 then 0 else if x.1 = 1 then 9 / (H323 : ℝ) else 1 - 9 / (H323 : ℝ)
        have hpW : IsProbDist pW := ⟨fun x => by
          fin_cases x <;> dsimp [pW] <;> [exact le_rfl; positivity;
            (rw [sub_nonneg]; exact div_le_one_of_le₀ h9H (by positivity))],
          by rw [Fin.sum_univ_three]; simp [pW]⟩
        have hq1 : (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
            h_q table323 pW ⟨1, by decide⟩ := by
          refine Finset.le_inf' (fin_univ_nonempty table323.hA) _ (fun a _ => ?_)
          rw [ch03_sum_fin3 (rfl : table323.X = 3)]
          fin_cases a
          · suffices (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤ (1 - 9 / (H323 : ℝ)) * (15 / H323) by
              simpa [pW, table323, rawLoss323] using this
            field_simp [hH_pos.ne']; linarith only [h9H]
          · suffices (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
                9 / (H323 : ℝ) * (12 / H323) + (1 - 9 / (H323 : ℝ)) * (9 / H323) by
              simpa [pW, table323, rawLoss323] using this
            field_simp [hH_pos.ne']; linarith only []
          · suffices (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
                9 / (H323 : ℝ) * ((H323 : ℝ) / H323) by
              simpa [pW, table323, rawLoss323] using this
            field_simp [hH_pos.ne']; linarith only []
        have hle := le_trans hq1 (le_trans (Finset.le_sup' (fun q => h_q table323 pW q)
          (Finset.mem_univ (⟨1, by decide⟩ : Fin table323.Q))) (hl1.2 pW hpW))
        have hle_sum : (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
            9 / (H323 : ℝ) * l (fun _ => (1 : Fin 3)) +
              (1 - 9 / (H323 : ℝ)) * l (fun _ => (2 : Fin 3)) := by
          rw [Fin.sum_univ_three] at hle; simpa [pW] using hle
        have hl1_eq : l (fun _ => (1 : Fin 3)) = lr 1 / (H323 : ℝ) := by
          dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
        have hl2_eq : l (fun _ => (2 : Fin 3)) = lr 2 / (H323 : ℝ) := by
          dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
        rw [hl1_eq, hl2_eq] at hle_sum
        have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
        have hmul : (9 / (H323 : ℝ)) * lr 1 + (1 - 9 / (H323 : ℝ)) * lr 2 ≥
            9 * (1 - 9 / (H323 : ℝ)) := by
          field_simp [hH_pos.ne'] at hle' ⊢; linarith only [hle']
        have h1 : (9 / (H323 : ℝ)) * lr 1 ≤ (9 / (H323 : ℝ)) * 200 :=
          mul_le_mul_of_nonneg_left hbig12.1 h9H_nn
        have h2 : (1 - 9 / (H323 : ℝ)) * lr 2 ≤ lr 2 := by nlinarith only [h9H_nn, hlr_nn 2]
        have hconst : 9 * (1 - 9 / (H323 : ℝ)) - (9 / (H323 : ℝ)) * 200 =
            9 - 1881 / (H323 : ℝ) := by ring
        linarith only [hmul, h1, h2, hconst]
      have hguard0 : 9 - 1881 / (H323 : ℝ) ≤ lr 0 := by
        by_cases h9 : 9 ≤ lr 0
        · linarith only [h9, (by positivity : (0 : ℝ) ≤ 1881 / (H323 : ℝ))]
        · push Not at h9
          let pU : Fin 3 → ℝ := fun x =>
            if x.1 = 0 then 1 - 9 / (H323 : ℝ) else if x.1 = 1 then 9 / (H323 : ℝ) else 0
          have hpU : IsProbDist pU := ⟨fun x => by
            fin_cases x <;> dsimp [pU] <;>
              [(rw [sub_nonneg]; exact div_le_one_of_le₀ h9H (by positivity));
                positivity; exact le_rfl],
            by rw [Fin.sum_univ_three]; simp [pU]⟩
          have hq0 : (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
              h_q table323 pU ⟨0, by decide⟩ := by
            refine Finset.le_inf' (fin_univ_nonempty table323.hA) _ (fun a _ => ?_)
            rw [ch03_sum_fin3 (rfl : table323.X = 3)]
            fin_cases a
            · suffices (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤ (1 - 9 / (H323 : ℝ)) * (9 / H323) by
                simpa [pU, table323, rawLoss323] using this
              exact le_of_eq (by ring)
            · suffices (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
                  9 / (H323 : ℝ) * ((H323 : ℝ) / H323) by
                simpa [pU, table323, rawLoss323] using this
              field_simp [hH_pos.ne']; linarith only []
            · suffices (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
                  9 / (H323 : ℝ) * ((H323 : ℝ) / H323) by
                simpa [pU, table323, rawLoss323] using this
              field_simp [hH_pos.ne']; linarith only []
          have hle := le_trans hq0 (le_trans (Finset.le_sup' (fun q => h_q table323 pU q)
            (Finset.mem_univ (⟨0, by decide⟩ : Fin table323.Q))) (hl1.2 pU hpU))
          have hle_sum : (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
              (1 - 9 / (H323 : ℝ)) * l (fun _ => (0 : Fin 3)) +
                9 / (H323 : ℝ) * l (fun _ => (1 : Fin 3)) := by
            rw [Fin.sum_univ_three] at hle; simpa [pU] using hle
          have hl0_eq : l (fun _ => (0 : Fin 3)) = lr 0 / (H323 : ℝ) := by
            dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
          have hl1_eq : l (fun _ => (1 : Fin 3)) = lr 1 / (H323 : ℝ) := by
            dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
          rw [hl0_eq, hl1_eq] at hle_sum
          have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
          have hmul : (1 - 9 / (H323 : ℝ)) * lr 0 + (9 / (H323 : ℝ)) * lr 1 ≥
              9 * (1 - 9 / (H323 : ℝ)) := by
            field_simp [hH_pos.ne'] at hle' ⊢; linarith only [hle']
          have h1 : (9 / (H323 : ℝ)) * lr 1 ≤ (9 / (H323 : ℝ)) * 200 :=
            mul_le_mul_of_nonneg_left hbig12.1 h9H_nn
          have h2 : (1 - 9 / (H323 : ℝ)) * lr 0 ≤ lr 0 := by nlinarith only [h9H_nn, hlr_nn 0]
          have hconst : 9 * (1 - 9 / (H323 : ℝ)) - (9 / (H323 : ℝ)) * 200 =
              9 - 1881 / (H323 : ℝ) := by ring
          linarith only [hmul, h1, h2, hconst]
      have hedge01 : 36 ≤ 2 * lr 0 + 3 * lr 1 := by
        let p01 : Fin 3 → ℝ := fun x => if x.1 = 0 then 2 / 5 else if x.1 = 1 then 3 / 5 else 0
        have hp01 : IsProbDist p01 := ⟨fun x => by fin_cases x <;> norm_num [p01], by
          rw [Fin.sum_univ_three]; norm_num [p01]⟩
        have hq1 : (36 / 5 : ℝ) / H323 ≤ h_q table323 p01 ⟨1, by decide⟩ := by
          refine Finset.le_inf' (fin_univ_nonempty table323.hA) _ (fun a _ => ?_)
          rw [ch03_sum_fin3 (rfl : table323.X = 3)]
          fin_cases a
          · suffices (36 / 5 : ℝ) / H323 ≤ 2 / 5 * (18 / H323) by
              simpa [p01, table323, rawLoss323] using this
            exact le_of_eq (by ring)
          · suffices (36 / 5 : ℝ) / H323 ≤ 3 / 5 * (12 / H323) by
              simpa [p01, table323, rawLoss323] using this
            exact le_of_eq (by ring)
          · suffices (36 / 5 : ℝ) / H323 ≤ 3 / 5 * ((H323 : ℝ) / H323) by
              simpa [p01, table323, rawLoss323] using this
            have h18H : (18 : ℝ) ≤ H323 := by norm_num [H323]
            field_simp [hH_pos.ne']; linarith only [h18H]
        have hle := le_trans hq1 (le_trans (Finset.le_sup' (fun q => h_q table323 p01 q)
          (Finset.mem_univ (⟨1, by decide⟩ : Fin table323.Q))) (hl1.2 p01 hp01))
        have hle_sum : (36 / 5 : ℝ) / H323 ≤
            2 / 5 * l (fun _ => (0 : Fin 3)) + 3 / 5 * l (fun _ => (1 : Fin 3)) := by
          rw [Fin.sum_univ_three] at hle; simpa [p01] using hle
        have hl0_eq : l (fun _ => (0 : Fin 3)) = lr 0 / (H323 : ℝ) := by
          dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
        have hl1_eq : l (fun _ => (1 : Fin 3)) = lr 1 / (H323 : ℝ) := by
          dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
        rw [hl0_eq, hl1_eq] at hle_sum
        have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
        field_simp [hH_pos.ne'] at hle'
        linarith only [hle']
      have hedge12 : 30 ≤ lr 1 + 2 * lr 2 := by
        let p12 : Fin 3 → ℝ := fun x => if x.1 = 0 then 0 else if x.1 = 1 then 1 / 3 else 2 / 3
        have hp12 : IsProbDist p12 := ⟨fun x => by fin_cases x <;> norm_num [p12], by
          rw [Fin.sum_univ_three]; norm_num [p12]⟩
        have hq1 : (10 : ℝ) / H323 ≤ h_q table323 p12 ⟨1, by decide⟩ := by
          refine Finset.le_inf' (fin_univ_nonempty table323.hA) _ (fun a _ => ?_)
          rw [ch03_sum_fin3 (rfl : table323.X = 3)]
          fin_cases a
          · suffices (10 : ℝ) / H323 ≤ 2 / 3 * (15 / H323) by
              simpa [p12, table323, rawLoss323] using this
            exact le_of_eq (by ring)
          · suffices (10 : ℝ) / H323 ≤ 1 / 3 * (12 / H323) + 2 / 3 * (9 / H323) by
              simpa [p12, table323, rawLoss323] using this
            exact le_of_eq (by ring)
          · suffices (10 : ℝ) / H323 ≤ 1 / 3 * ((H323 : ℝ) / H323) by
              simpa [p12, table323, rawLoss323] using this
            have h30H : (30 : ℝ) ≤ H323 := by norm_num [H323]
            field_simp [hH_pos.ne']; linarith only [h30H]
        have hle := le_trans hq1 (le_trans (Finset.le_sup' (fun q => h_q table323 p12 q)
          (Finset.mem_univ (⟨1, by decide⟩ : Fin table323.Q))) (hl1.2 p12 hp12))
        have hle_sum : (10 : ℝ) / H323 ≤
            1 / 3 * l (fun _ => (1 : Fin 3)) + 2 / 3 * l (fun _ => (2 : Fin 3)) := by
          rw [Fin.sum_univ_three] at hle; simpa [p12] using hle
        have hl1_eq : l (fun _ => (1 : Fin 3)) = lr 1 / (H323 : ℝ) := by
          dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
        have hl2_eq : l (fun _ => (2 : Fin 3)) = lr 2 / (H323 : ℝ) := by
          dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
        rw [hl1_eq, hl2_eq] at hle_sum
        have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
        field_simp [hH_pos.ne'] at hle'
        linarith only [hle']
      let l' : Fin 3 → ℝ := fun x => if x.1 = 1 then lr 1 else max (lr x) 9
      have hl'_diff : ∀ x, l' x - lr x ≤ 1881 / (H323 : ℝ) := fun x => by
        fin_cases x <;> dsimp [l']
        · rw [sub_le_iff_le_add]
          exact max_le (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1881) hH_pos.le])
            (by linarith [hguard0])
        · linarith [(by positivity : (0 : ℝ) ≤ 1881 / (H323 : ℝ))]
        · rw [sub_le_iff_le_add]
          exact max_le (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1881) hH_pos.le])
            (by linarith [hguard2])
      have hstep_log : ∀ x, z ^ (lr x) - z ^ (l' x) ≤ 90 / (H323 : ℝ) := fun x => by
        have hle_exp : z ^ (lr x) - z ^ (l' x) = z ^ (lr x) * (1 - z ^ (l' x - lr x)) := by
          rw [mul_sub, mul_one, ← Real.rpow_add hz_pos, add_sub_cancel]
        have h1exp : 1 - z ^ (l' x - lr x) ≤ (l' x - lr x) * Real.log t := by
          have heq : z ^ (l' x - lr x) = Real.exp (-((l' x - lr x) * Real.log t)) := by
            rw [Real.rpow_def_of_pos hz_pos]; congr 1; dsimp [z]; rw [Real.log_inv]; ring
          rw [heq]; linarith [Real.add_one_le_exp (-((l' x - lr x) * Real.log t))]
        have hlogt : Real.log t ≤ 1 / 40 := by
          have h := Real.log_le_sub_one_of_pos ht_pos
          linarith [ht_hi]
        have hz_le1 : z ^ (lr x) ≤ 1 := Real.rpow_le_one hz_pos.le hz_lt1.le (hlr_nn x)
        have hdiff_nn : 0 ≤ l' x - lr x := by
          fin_cases x <;> dsimp [l'] <;>
            simp only [sub_self, le_rfl, sub_nonneg, le_max_left]
        have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht_lo.le
        calc z ^ (lr x) - z ^ (l' x) ≤ 1 * ((l' x - lr x) * Real.log t) := by
              rw [hle_exp]
              exact mul_le_mul hz_le1 h1exp
                (sub_nonneg.mpr (Real.rpow_le_one hz_pos.le hz_lt1.le hdiff_nn)) zero_le_one
          _ ≤ (1881 / (H323 : ℝ)) * (1 / 40) := by
              rw [one_mul]; exact mul_le_mul (hl'_diff x) hlogt hlogt_nn (by positivity)
          _ ≤ 90 / (H323 : ℝ) := by
              have heq' : (1881 / (H323 : ℝ)) * (1 / 40) = (1881 / 40 : ℝ) / (H323 : ℝ) := by ring
              rw [heq']
              exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
      have hl'0_ge9 : 9 ≤ l' 0 := le_max_right _ _
      have hl'2_ge9 : 9 ≤ l' 2 := le_max_right _ _
      have hl'1_nn : 0 ≤ l' 1 := hlr_nn 1
      have hl'1_eq : l' 1 = lr 1 := rfl
      have hl'_01 : 36 ≤ 2 * l' 0 + 3 * l' 1 := by
        have : lr 0 ≤ l' 0 := le_max_left _ _
        linarith only [hedge01, this, hl'1_eq]
      have hl'_12 : 30 ≤ l' 1 + 2 * l' 2 := by
        have : lr 2 ≤ l' 2 := le_max_left _ _
        linarith only [hedge12, this, hl'1_eq]
      have hl'_v : ∑ x : Fin 3, w323 t x * z ^ (l' x) ≤ v323 t :=
        table323_l_prime_v_le ht_pos hz_lt1.le hw l' hl'0_ge9 hl'2_ge9 hl'1_nn hl'_01 hl'_12
      calc ∑ x : Fin 3, w323 t x * z ^ (lr x)
          ≤ ∑ x : Fin 3, w323 t x * (z ^ (l' x) + 90 / (H323 : ℝ)) := by
            refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hw.1 x))
            linarith only [hstep_log x]
        _ = (∑ x : Fin 3, w323 t x * z ^ (l' x)) + 90 / (H323 : ℝ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul]
        _ ≤ v323 t + 90 / (H323 : ℝ) := by linarith only [hl'_v]
  exact ⟨hlb, hub⟩

private noncomputable def adjM323 (z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j =>
    let a := (i.1 + 1) % 3
    let b := (i.1 + 2) % 3
    let c := (j.1 + 1) % 3
    let d := (j.1 + 2) % 3
    M323 z ⟨a, Nat.mod_lt _ (by decide)⟩ ⟨c, Nat.mod_lt _ (by decide)⟩ *
      M323 z ⟨b, Nat.mod_lt _ (by decide)⟩ ⟨d, Nat.mod_lt _ (by decide)⟩ -
    M323 z ⟨a, Nat.mod_lt _ (by decide)⟩ ⟨d, Nat.mod_lt _ (by decide)⟩ *
      M323 z ⟨b, Nat.mod_lt _ (by decide)⟩ ⟨c, Nat.mod_lt _ (by decide)⟩

private noncomputable def pref323 (z : ℝ) : ℝ :=
  z ^ 18 * (z ^ 2 + z + 1) ^ 2 * (z ^ 6 + z ^ 3 + 1) * (z ^ 12 + z ^ 9 + 1)

private noncomputable def detM323 (z : ℝ) : ℝ :=
  -pref323 z * (1 - z) ^ 2

private lemma M323_adj_id (z : ℝ) (i k : Fin 3) :
    ∑ j : Fin 3, M323 z i j * adjM323 z k j = if i = k then detM323 z else 0 := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases k
  all_goals simp [M323, adjM323, detM323, pref323]
  all_goals ring

private lemma w323_joint_gain_eq {t : ℝ} (ht : 0 < t) :
    let z := t⁻¹
    let poly := 2 * z ^ 10 + 2 * z ^ 8 + 2 * z ^ 7 + z ^ 6 + z ^ 5 - z ^ 3 - 2 * z ^ 2 - z - 1
    (∑ i : Fin 3, ∑ j : Fin 3, w323 t i * w323 t j * z ^ (L323Raw i j)) - v323 t ^ 2 =
    z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) /
      (2 * z ^ 9 + 1) ^ 2 * poly := by
  intro z poly
  have h1t3 : t ^ 3 + 1 ≠ 0 := by positivity
  have h2t9 : t ^ 9 + 2 ≠ 0 := by positivity
  obtain ⟨hw0, hw1, hw2⟩ := w323_elems_eq ht.ne' h1t3 h2t9
  have hv := v323_eq_frac ht.ne' h2t9
  simp only [Fin.sum_univ_three, L323Raw, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
  dsimp [poly, z]
  rw [hw0, hw1, hw2, hv]
  simp_rw [inv_eq_one_div]
  field_simp [ht.ne', h2t9]
  ring

private lemma abs_zpow_sub_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {a b : ℕ} (hab : a ≤ b + 21)
    (hba : b ≤ a + 21) : |z ^ a - z ^ b| ≤ 21 * (1 - z) := by
  have h1 : ∀ m n : ℕ, m ≤ n → n ≤ m + 21 → z ^ m - z ^ n ≤ 21 * (1 - z) := by
    intro m n hmn hnm
    have hpow : z ^ m - z ^ n = z ^ m * (1 - z ^ (n - m)) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hmn]
    have hm1 : z ^ m ≤ 1 := pow_le_one₀ hz0 hz1
    have h21 : 1 - z ^ (n - m) ≤ 21 * (1 - z) := by
      have hsub := one_sub_pow_le_mul hz0 hz1 (n - m)
      have hnm' : ((n - m : ℕ) : ℝ) ≤ 21 := by exact_mod_cast (by omega : n - m ≤ 21)
      nlinarith [sub_nonneg.mpr hz1]
    rw [hpow]
    calc z ^ m * (1 - z ^ (n - m)) ≤ 1 * (1 - z ^ (n - m)) :=
          mul_le_mul_of_nonneg_right hm1 (sub_nonneg.mpr (pow_le_one₀ hz0 hz1))
      _ ≤ 21 * (1 - z) := by linarith
  rw [abs_le]
  rcases le_total a b with hle | hle
  · have hpos : 0 ≤ z ^ a - z ^ b := sub_nonneg.mpr (pow_le_pow_of_le_one hz0 hz1 hle)
    constructor
    · linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 21) (sub_nonneg.mpr hz1)]
    · exact h1 a b hle hba
  · have hneg : z ^ a - z ^ b ≤ 0 := sub_nonpos.mpr (pow_le_pow_of_le_one hz0 hz1 hle)
    constructor
    · linarith [h1 b a hle hab]
    · linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 21) (sub_nonneg.mpr hz1)]

private lemma table323_v_bounds {t : ℝ} (ht_lo : 251 / 250 ≤ t) (ht_hi : t ≤ 41 / 40) :
    (1 / 2 : ℝ) < v323 t ^ 2 ∧ 0 < v323 t ∧ v323 t ≤ 1 := by
  have ht1 : 1 < t := by linarith
  have ht_pos : 0 < t := by linarith
  let z : ℝ := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_lt1 : z < 1 := inv_lt_one_of_one_lt₀ ht1
  have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [inv_eq_one_div, le_div_iff₀ ht_pos]; linarith [ht_hi]
  have hv_sq_gt_half : (1 / 2 : ℝ) < v323 t ^ 2 := by
    have hz10_ge : (40 / 41 : ℝ) ^ 10 ≤ z ^ 10 := pow_le_pow_left₀ (by norm_num) hz_lo 10
    have hv_ge : z ^ 10 ≤ v323 t := by
      have h1z9 : 0 ≤ 1 - z ^ 9 := sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)
      have h2zz : 0 ≤ 2 - z - z ^ 2 := by nlinarith [hz_pos, hz_lt1]
      have hden : 0 < 1 + 2 * z ^ 9 := by positivity
      have hineq : z ^ 9 * (1 - z ^ 3) / (1 + 2 * z ^ 9) ≤ 1 - z := by
        rw [div_le_iff₀ hden]
        have hfac : z ^ 9 * (1 - z ^ 3) = (1 - z) * (z ^ 9 * (1 + z + z ^ 2)) := by ring
        rw [hfac]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have hmul : z ^ 10 ≤ z ^ 9 * (1 - z ^ 9 * (1 - z ^ 3) / (1 + 2 * z ^ 9)) := by
        rw [show z ^ 10 = z ^ 9 * z by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hv_eq : v323 t = z ^ 9 * (1 - z ^ 9 * (1 - z ^ 3) / (1 + 2 * z ^ 9)) := by
        dsimp [v323]; ring
      linarith
    have h20 : (1 / 2 : ℝ) < (40 / 41 : ℝ) ^ 20 := by norm_num
    have hsq : ((40 / 41 : ℝ) ^ 10) ^ 2 ≤ v323 t ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith [hsq, (by norm_num : ((40 / 41 : ℝ) ^ 10) ^ 2 = (40 / 41 : ℝ) ^ 20)]
  have hv_le1 : v323 t ≤ 1 := by
    dsimp [v323]
    have hp1 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
    have hp9 : (z ^ 3) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hp1
    have h0 : 0 ≤ (z ^ 3) ^ 6 * (1 - z ^ 3) / (1 + 2 * (z ^ 3) ^ 3) :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hp1)) (by positivity)
    linarith
  have hv_pos : 0 < v323 t := by
    by_contra hle; push Not at hle
    have h1 : v323 t ^ 2 ≤ 1 := by
      have : -1 ≤ v323 t := by
        dsimp [v323]
        have hz3_nn : 0 ≤ z ^ 3 := by positivity
        have hz9_nn : 0 ≤ (z ^ 3) ^ 3 := by positivity
        have hp1 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
        have hnum : (z ^ 3) ^ 6 * (1 - z ^ 3) ≤ 1 := by
          calc (z ^ 3) ^ 6 * (1 - z ^ 3)
              ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (by positivity) hp1)
                  (by linarith [hz3_nn]) (sub_nonneg.mpr hp1) zero_le_one
            _ = 1 := one_mul 1
        have hden : 1 ≤ 1 + 2 * (z ^ 3) ^ 3 := le_add_of_nonneg_right (by positivity)
        have hdiv : (z ^ 3) ^ 6 * (1 - z ^ 3) / (1 + 2 * (z ^ 3) ^ 3) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        linarith [hz9_nn]
      nlinarith
    have h1z9 : 0 ≤ 1 - z ^ 9 := sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)
    have h2zz : 0 ≤ 2 - z - z ^ 2 := by nlinarith [hz_pos, hz_lt1]
    have hden : 0 < 1 + 2 * z ^ 9 := by positivity
    have hineq : z ^ 9 * (1 - z ^ 3) / (1 + 2 * z ^ 9) ≤ 1 - z := by
      rw [div_le_iff₀ hden]
      have hfac : z ^ 9 * (1 - z ^ 3) = (1 - z) * (z ^ 9 * (1 + z + z ^ 2)) := by ring
      rw [hfac]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have hv_eq : v323 t = z ^ 9 * (1 - z ^ 9 * (1 - z ^ 3) / (1 + 2 * z ^ 9)) := by
      dsimp [v323]; ring
    have hz10_pos : 0 < z ^ 10 := pow_pos hz_pos 10
    nlinarith [pow_pos hz_pos 9]
  exact ⟨hv_sq_gt_half, hv_pos, hv_le1⟩

private lemma adjM323_abs_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (i j : Fin 3) :
    |adjM323 z i j| ≤ 21 * (1 - z) := by
  have hM : ∀ a b : Fin 3, M323 z a b = match a.1, b.1 with
      | 0, 0 => z ^ 18 | 0, 1 => z ^ 9 | 0, 2 => z ^ 9
      | 1, 0 => 1 | 1, 1 => z ^ 6 | 1, 2 => z ^ 12
      | 2, 0 => z ^ 15 | 2, 1 => z ^ 12 | _, _ => z ^ 9 := fun a b => by
    fin_cases a <;> fin_cases b <;> rfl
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · have heq : adjM323 z 0 0 = z ^ 15 - z ^ 24 := by
      dsimp only [adjM323]; rw [hM, hM, hM, hM]
      change z ^ 6 * z ^ 9 - z ^ 12 * z ^ 12 = z ^ 15 - z ^ 24; ring
    rw [heq]; exact abs_zpow_sub_le hz0 hz1 (by decide) (by decide)
  · have heq : adjM323 z 0 1 = z ^ 27 - z ^ 9 := by
      dsimp only [adjM323]; rw [hM, hM, hM, hM]
      change z ^ 12 * z ^ 15 - 1 * z ^ 9 = z ^ 27 - z ^ 9; ring
    rw [heq]; exact abs_zpow_sub_le hz0 hz1 (by decide) (by decide)
  · have heq : adjM323 z 0 2 = z ^ 12 - z ^ 21 := by
      dsimp only [adjM323]; rw [hM, hM, hM, hM]
      change 1 * z ^ 12 - z ^ 6 * z ^ 15 = z ^ 12 - z ^ 21; ring
    rw [heq]; exact abs_zpow_sub_le hz0 hz1 (by decide) (by decide)
  · have heq : adjM323 z 1 0 = z ^ 21 - z ^ 18 := by
      dsimp only [adjM323]; rw [hM, hM, hM, hM]
      change z ^ 12 * z ^ 9 - z ^ 9 * z ^ 9 = z ^ 21 - z ^ 18; ring
    rw [heq]; exact abs_zpow_sub_le hz0 hz1 (by decide) (by decide)
  · have heq : adjM323 z 1 1 = z ^ 27 - z ^ 24 := by
      dsimp only [adjM323]; rw [hM, hM, hM, hM]
      change z ^ 9 * z ^ 18 - z ^ 15 * z ^ 9 = z ^ 27 - z ^ 24; ring
    rw [heq]; exact abs_zpow_sub_le hz0 hz1 (by decide) (by decide)
  · have heq : adjM323 z 1 2 = z ^ 24 - z ^ 30 := by
      dsimp only [adjM323]; rw [hM, hM, hM, hM]
      change z ^ 15 * z ^ 9 - z ^ 12 * z ^ 18 = z ^ 24 - z ^ 30; ring
    rw [heq]; exact abs_zpow_sub_le hz0 hz1 (by decide) (by decide)
  · have heq : adjM323 z 2 0 = z ^ 21 - z ^ 15 := by
      dsimp only [adjM323]; rw [hM, hM, hM, hM]
      change z ^ 9 * z ^ 12 - z ^ 9 * z ^ 6 = z ^ 21 - z ^ 15; ring
    rw [heq]; exact abs_zpow_sub_le hz0 hz1 (by decide) (by decide)
  · have heq : adjM323 z 2 1 = z ^ 9 - z ^ 30 := by
      dsimp only [adjM323]; rw [hM, hM, hM, hM]
      change z ^ 9 * 1 - z ^ 18 * z ^ 12 = z ^ 9 - z ^ 30; ring
    rw [heq]; exact abs_zpow_sub_le hz0 hz1 (by decide) (by decide)
  · have heq : adjM323 z 2 2 = z ^ 24 - z ^ 9 := by
      dsimp only [adjM323]; rw [hM, hM, hM, hM]
      change z ^ 18 * z ^ 6 - z ^ 9 * 1 = z ^ 24 - z ^ 9; ring
    rw [heq]; exact abs_zpow_sub_le hz0 hz1 (by decide) (by decide)

private lemma table323_gain_lb {t : ℝ} (ht_lo : 251 / 250 ≤ t) (ht_hi : t ≤ 41 / 40) :
    (1 / (2 * 10 ^ 7) : ℝ) <
      (∑ i : Fin 3, ∑ j : Fin 3, w323 t i * w323 t j * t⁻¹ ^ (L323Raw i j)) - v323 t ^ 2 := by
  have ht1 : 1 < t := by linarith only [ht_lo]
  have ht_pos : 0 < t := by linarith only [ht1]
  let z : ℝ := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_lt1 : z < 1 := inv_lt_one_of_one_lt₀ ht1
  have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [inv_eq_one_div, le_div_iff₀ ht_pos]; linarith only [ht_hi]
  have h1z_lo : (1 / 251 : ℝ) ≤ 1 - z := by
    have hz_hi : z ≤ 250 / 251 := by
      dsimp [z]; rw [inv_eq_one_div, div_le_iff₀ ht_pos]; linarith only [ht_lo]
    linarith only [hz_hi]
  rw [w323_joint_gain_eq ht_pos]
  have hpoly_ge : 2 * (40 / 41 : ℝ) ^ 10 + 2 * (40 / 41 : ℝ) ^ 8 + 2 * (40 / 41 : ℝ) ^ 7 +
      (40 / 41 : ℝ) ^ 6 + (40 / 41 : ℝ) ^ 5 - 5 ≤
      2 * z ^ 10 + 2 * z ^ 8 + 2 * z ^ 7 + z ^ 6 + z ^ 5 - z ^ 3 - 2 * z ^ 2 - z - 1 := by
    have hz1 : z ≤ 1 := hz_lt1.le
    have h3 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz1
    have h2 : z ^ 2 ≤ 1 := pow_le_one₀ hz_pos.le hz1
    have h10 := pow_le_pow_left₀ (by norm_num) hz_lo 10
    have h8 := pow_le_pow_left₀ (by norm_num) hz_lo 8
    have h7 := pow_le_pow_left₀ (by norm_num) hz_lo 7
    have h6 := pow_le_pow_left₀ (by norm_num) hz_lo 6
    have h5 := pow_le_pow_left₀ (by norm_num) hz_lo 5
    linarith only [hz1, h3, h2, h10, h8, h7, h6, h5]
  have hpoly_pos : 0 < 2 * (40 / 41 : ℝ) ^ 10 + 2 * (40 / 41 : ℝ) ^ 8 + 2 * (40 / 41 : ℝ) ^ 7 +
      (40 / 41 : ℝ) ^ 6 + (40 / 41 : ℝ) ^ 5 - 5 := by norm_num
  have hz18 : (40 / 41 : ℝ) ^ 18 ≤ z ^ 18 := pow_le_pow_left₀ (by norm_num) hz_lo 18
  have h1mz : (1 / 251 : ℝ) ^ 3 ≤ (1 - z) ^ 3 := pow_le_pow_left₀ (by norm_num) h1z_lo 3
  have h1pz : (1 + (40 / 41 : ℝ)) ^ 2 ≤ (1 + z) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hz_lo]) 2
  have hcyc1 : (3 / 4 : ℝ) ≤ z ^ 2 - z + 1 := by nlinarith only [sq_nonneg (z - 1 / 2)]
  have hcyc2 : (40 / 41 : ℝ) ^ 2 + (40 / 41 : ℝ) + 1 ≤ z ^ 2 + z + 1 := by
    have hsq := pow_le_pow_left₀ (by norm_num) hz_lo 2
    linarith only [hz_lo, hsq]
  have hden_le9 : (2 * z ^ 9 + 1) ^ 2 ≤ 9 := by
    have h9_0 : 0 ≤ z ^ 9 := pow_nonneg hz_pos.le 9
    have h9_1 : z ^ 9 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
    nlinarith only [h9_0, h9_1]
  have hnum_ge : (40 / 41 : ℝ) ^ 18 * (1 / 251) ^ 3 * (1 + 40 / 41) ^ 2 * (3 / 4) *
      ((40 / 41) ^ 2 + 40 / 41 + 1) * (2 * (40 / 41 : ℝ) ^ 10 + 2 * (40 / 41) ^ 8 +
      2 * (40 / 41) ^ 7 + (40 / 41) ^ 6 + (40 / 41) ^ 5 - 5) ≤
      z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) *
      (2 * z ^ 10 + 2 * z ^ 8 + 2 * z ^ 7 + z ^ 6 + z ^ 5 - z ^ 3 - 2 * z ^ 2 - z - 1) := by
    have h1 : (40 / 41 : ℝ) ^ 18 * (1 / 251) ^ 3 * (1 + 40 / 41) ^ 2 * (3 / 4) *
        ((40 / 41) ^ 2 + 40 / 41 + 1) ≤
        z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) := by
      gcongr
    exact mul_le_mul h1 hpoly_ge hpoly_pos.le (by positivity)
  have hnum_div : ((40 / 41 : ℝ) ^ 18 * (1 / 251) ^ 3 * (1 + 40 / 41) ^ 2 * (3 / 4) *
      ((40 / 41) ^ 2 + 40 / 41 + 1) * (2 * (40 / 41 : ℝ) ^ 10 + 2 * (40 / 41) ^ 8 +
      2 * (40 / 41) ^ 7 + (40 / 41) ^ 6 + (40 / 41) ^ 5 - 5)) / 9 ≤
      (z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) *
      (2 * z ^ 10 + 2 * z ^ 8 + 2 * z ^ 7 + z ^ 6 + z ^ 5 - z ^ 3 - 2 * z ^ 2 - z - 1)) /
      (2 * z ^ 9 + 1) ^ 2 :=
    div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le9
  have hnum_check : (1 / (2 * 10 ^ 7) : ℝ) <
      ((40 / 41 : ℝ) ^ 18 * (1 / 251) ^ 3 * (1 + 40 / 41) ^ 2 * (3 / 4) *
        ((40 / 41) ^ 2 + 40 / 41 + 1) * (2 * (40 / 41 : ℝ) ^ 10 + 2 * (40 / 41) ^ 8 +
        2 * (40 / 41) ^ 7 + (40 / 41) ^ 6 + (40 / 41) ^ 5 - 5)) / 9 := by norm_num
  have hmul_rew : z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) /
      (2 * z ^ 9 + 1) ^ 2 *
      (2 * z ^ 10 + 2 * z ^ 8 + 2 * z ^ 7 + z ^ 6 + z ^ 5 - z ^ 3 - 2 * z ^ 2 - z - 1) =
      (z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) *
      (2 * z ^ 10 + 2 * z ^ 8 + 2 * z ^ 7 + z ^ 6 + z ^ 5 - z ^ 3 - 2 * z ^ 2 - z - 1)) /
      (2 * z ^ 9 + 1) ^ 2 := by ring
  rw [hmul_rew]
  exact lt_of_lt_of_le hnum_check hnum_div

private lemma table323_wt_sum_eq {t : ℝ} (ht_pos : 0 < t) (wt : Fin 3 → Fin 3 → ℝ)
    (eta : ℝ) :
    ∑ u0 : Fin 3, ∑ u1 : Fin 3, w323 t u0 * w323 t u1 *
      ((∑ a : Fin 3, ∑ b : Fin 3, wt a b * (M323 t⁻¹ u0 a * M323 t⁻¹ u1 b)) +
        eta * t⁻¹ ^ (L323Raw u0 u1)) =
    (∑ a : Fin 3, ∑ b : Fin 3, wt a b) * v323 t ^ 2 +
      eta * ∑ u0 : Fin 3, ∑ u1 : Fin 3, w323 t u0 * w323 t u1 * t⁻¹ ^ (L323Raw u0 u1) := by
  let z := t⁻¹
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · have h2 : ∀ a b : Fin 3,
        (∑ u0 : Fin 3, ∑ u1 : Fin 3, w323 t u0 * w323 t u1 *
          (wt a b * (M323 z u0 a * M323 z u1 b))) =
        wt a b * ((∑ u0, w323 t u0 * M323 z u0 a) * (∑ u1, w323 t u1 * M323 z u1 b)) := by
      intro a b
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u0 _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u1 _ => by ring)
    simp_rw [Finset.mul_sum]
    calc ∑ u0, ∑ u1, ∑ a, ∑ b, w323 t u0 * w323 t u1 *
            (wt a b * (M323 z u0 a * M323 z u1 b))
        = ∑ u0, ∑ a, ∑ u1, ∑ b, w323 t u0 * w323 t u1 *
            (wt a b * (M323 z u0 a * M323 z u1 b)) :=
          Finset.sum_congr rfl (fun u0 _ => Finset.sum_comm)
      _ = ∑ a, ∑ u0, ∑ u1, ∑ b, w323 t u0 * w323 t u1 *
            (wt a b * (M323 z u0 a * M323 z u1 b)) := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ u0, ∑ u1, w323 t u0 * w323 t u1 *
            (wt a b * (M323 z u0 a * M323 z u1 b)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          calc ∑ u0, ∑ u1, ∑ b, w323 t u0 * w323 t u1 * (wt a b * (M323 z u0 a * M323 z u1 b))
              = ∑ u0, ∑ b, ∑ u1, w323 t u0 * w323 t u1 *
                  (wt a b * (M323 z u0 a * M323 z u1 b)) :=
                Finset.sum_congr rfl (fun u0 _ => Finset.sum_comm)
            _ = ∑ b, ∑ u0, ∑ u1, w323 t u0 * w323 t u1 *
                  (wt a b * (M323 z u0 a * M323 z u1 b)) := Finset.sum_comm
      _ = ∑ a, ∑ b,
          wt a b * ((∑ u0, w323 t u0 * M323 z u0 a) * (∑ u1, w323 t u1 * M323 z u1 b)) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => h2 a b))
      _ = ∑ a, ∑ b, wt a b * v323 t ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [w323_M_eq_v ht_pos a, w323_M_eq_v ht_pos b, sq]
      _ = _ := by simp_rw [← Finset.sum_mul]
  · calc ∑ u0 : Fin 3, ∑ u1 : Fin 3, w323 t u0 * w323 t u1 * (eta * z ^ (L323Raw u0 u1))
        = ∑ u0 : Fin 3, ∑ u1 : Fin 3, eta * (w323 t u0 * w323 t u1 * z ^ (L323Raw u0 u1)) :=
          Finset.sum_congr rfl (fun u0 _ => Finset.sum_congr rfl (fun u1 _ => by ring))
      _ = ∑ u0 : Fin 3,
            eta * ∑ u1 : Fin 3, w323 t u0 * w323 t u1 * z ^ (L323Raw u0 u1) :=
          Finset.sum_congr rfl (fun u0 _ => (Finset.mul_sum _ _ _).symm)
      _ = eta * ∑ u0 : Fin 3, ∑ u1 : Fin 3, w323 t u0 * w323 t u1 * z ^ (L323Raw u0 u1) :=
          (Finset.mul_sum _ _ _).symm

private lemma table323_matrix_gap {t : ℝ} (ht_lo : 251 / 250 ≤ t) (ht_hi : t ≤ 41 / 40) :
    ∃ (wt : Fin 3 → Fin 3 → ℝ) (eta : ℝ),
      0 < eta ∧ (∀ a b, 0 ≤ wt a b) ∧
      (let tot := (∑ a : Fin 3, ∑ b : Fin 3, wt a b) + eta
       0 < tot ∧ tot ≤ 1 - (10 : ℝ) ^ (-13 : ℤ) ∧
       ∀ u0 u1 : Fin 3,
         (∑ a : Fin 3, ∑ b : Fin 3, wt a b * (M323 t⁻¹ u0 a * M323 t⁻¹ u1 b)) +
           eta * (t⁻¹) ^ (L323Raw u0 u1) = v323 t ^ 2) := by
  have ht1 : 1 < t := by linarith only [ht_lo]
  have ht_pos : 0 < t := by linarith only [ht1]
  let z : ℝ := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_lt1 : z < 1 := inv_lt_one_of_one_lt₀ ht1
  have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [inv_eq_one_div, le_div_iff₀ ht_pos]; linarith only [ht_hi]
  have hz_hi : z ≤ 250 / 251 := by
    dsimp [z]; rw [inv_eq_one_div, div_le_iff₀ ht_pos]; linarith only [ht_lo]
  have h1z_lo : (1 / 251 : ℝ) ≤ 1 - z := by linarith only [hz_hi]
  obtain ⟨_, hv_pos, hv_le1⟩ := table323_v_bounds ht_lo ht_hi
  have hpref_gt : (35 : ℝ) < pref323 z := by
    dsimp [pref323]
    have h18 : (40 / 41 : ℝ) ^ 18 ≤ z ^ 18 := pow_le_pow_left₀ (by norm_num) hz_lo 18
    have h2 : (40 / 41 : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) hz_lo 2
    have h6 : (40 / 41 : ℝ) ^ 6 ≤ z ^ 6 := pow_le_pow_left₀ (by norm_num) hz_lo 6
    have h3 : (40 / 41 : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hz_lo 3
    have h12 : (40 / 41 : ℝ) ^ 12 ≤ z ^ 12 := pow_le_pow_left₀ (by norm_num) hz_lo 12
    have h9 : (40 / 41 : ℝ) ^ 9 ≤ z ^ 9 := pow_le_pow_left₀ (by norm_num) hz_lo 9
    have hb1 : ((40 / 41 : ℝ) ^ 2 + 40 / 41 + 1) ^ 2 ≤ (z ^ 2 + z + 1) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hz_lo, h2]) 2
    have hnum : pref323 (40 / 41 : ℝ) ≤
        z ^ 18 * (z ^ 2 + z + 1) ^ 2 * (z ^ 6 + z ^ 3 + 1) * (z ^ 12 + z ^ 9 + 1) := by
      dsimp [pref323]
      gcongr
    linarith only [hnum, (by norm_num [pref323] : (35 : ℝ) < pref323 (40 / 41 : ℝ))]
  have hdet_abs : |detM323 z| = pref323 z * (1 - z) ^ 2 := by
    have hpos : 0 < pref323 z * (1 - z) ^ 2 :=
      mul_pos (by linarith only [hpref_gt]) (pow_pos (by linarith only [hz_lt1]) 2)
    dsimp [detM323]
    rw [show -pref323 z * (1 - z) ^ 2 = -(pref323 z * (1 - z) ^ 2) by ring, abs_neg,
      abs_of_pos hpos]
  have hdet_ne : detM323 z ≠ 0 := fun h => by
    rw [h, abs_zero] at hdet_abs
    have hpos : 0 < pref323 z * (1 - z) ^ 2 :=
      mul_pos (by linarith only [hpref_gt]) (pow_pos (by linarith only [hz_lt1]) 2)
    linarith only [hdet_abs, hpos]
  have hadj_ub : ∀ i j : Fin 3, |adjM323 z i j| ≤ 21 * (1 - z) :=
    adjM323_abs_le hz_pos.le hz_lt1.le
  let Minv : Fin 3 → Fin 3 → ℝ := fun j k => adjM323 z k j / detM323 z
  have hMinv_ub : ∀ j k : Fin 3, |Minv j k| ≤ (3 / 5 : ℝ) / (1 - z) := fun j k => by
    dsimp [Minv]
    rw [abs_div, hdet_abs]
    have h1 : |adjM323 z k j| / (pref323 z * (1 - z) ^ 2) ≤
        (21 * (1 - z)) / (35 * (1 - z) ^ 2) := by
      refine div_le_div₀ (by positivity) (hadj_ub k j) (by positivity) ?_
      exact mul_le_mul_of_nonneg_right hpref_gt.le (sq_nonneg _)
    have h2 : (21 * (1 - z)) / (35 * (1 - z) ^ 2) = (3 / 5 : ℝ) / (1 - z) := by
      field_simp [(by linarith only [hz_lt1] : 1 - z ≠ 0)]; ring
    linarith only [h1, h2]
  let gamma : Fin 3 → Fin 3 → ℝ := fun a b =>
    ∑ i : Fin 3, ∑ j : Fin 3, Minv a i * Minv b j * z ^ (L323Raw i j)
  have hgamma_ub : ∀ a b : Fin 3, |gamma a b| < 2500 := by
    intro a b
    let Cvec : Fin 3 → ℕ := fun i => if i.1 = 0 then 9 else if i.1 = 1 then 12 else 9
    let R : Fin 3 → Fin 3 → ℝ := fun i j => z ^ (L323Raw i j) - z ^ (Cvec i + Cvec j)
    have hM2 : ∀ i : Fin 3, M323 z i 2 = z ^ (Cvec i) := fun i => by
      fin_cases i <;> simp [M323, Cvec]
    have hMinv_C : ∀ k : Fin 3, ∑ i : Fin 3, Minv k i * z ^ (Cvec i) = if k = 2 then 1 else 0 := by
      intro k
      have hid : ∑ i : Fin 3, Minv k i * z ^ (Cvec i) =
          (∑ i : Fin 3, adjM323 z i k * M323 z i 2) / detM323 z := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← hM2 i]; dsimp [Minv]; ring
      have hmat : ∑ i : Fin 3, adjM323 z i k * M323 z i 2 = if k = 2 then detM323 z else 0 := by
        rw [Fin.sum_univ_three]
        fin_cases k
        all_goals simp [adjM323, M323, detM323, pref323]
        all_goals ring
      rw [hid, hmat]
      split_ifs <;> simp [div_self hdet_ne]
    have hdecomp : gamma a b = (if a = 2 then (1 : ℝ) else 0) * (if b = 2 then 1 else 0) +
        ∑ i : Fin 3, ∑ j : Fin 3, Minv a i * Minv b j * R i j := by
      have h1 : ∀ i j : Fin 3, Minv a i * Minv b j * z ^ (L323Raw i j) =
          (Minv a i * z ^ (Cvec i)) * (Minv b j * z ^ (Cvec j)) +
          Minv a i * Minv b j * R i j := fun i j => by dsimp [R]; rw [pow_add]; ring
      dsimp [gamma]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hMinv_C]
    have hR_sum : ∑ i : Fin 3, ∑ j : Fin 3, |R i j| ≤ 27 * (1 - z) := by
      have h1 : ∀ i j : Fin 3, |R i j| ≤
          ((if (i.1 = 0 ∧ j.1 = 0) then (3 : ℝ)
            else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then 8
            else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) then 4
            else 0) * (1 - z)) := fun i j => by
        fin_cases i <;> fin_cases j
        · suffices |z ^ 21 - z ^ 18| ≤ 3 * (1 - z) by simpa [R, L323Raw, Cvec] using this
          have := one_sub_pow_le_mul hz_pos.le hz_lt1.le 3
          rw [abs_of_nonpos
            (sub_nonpos.mpr (pow_le_pow_of_le_one hz_pos.le hz_lt1.le (by decide : 18 ≤ 21))),
            neg_sub]
          calc z ^ 18 - z ^ 21 = z ^ 18 * (1 - z ^ 3) := by ring
            _ ≤ 1 * (3 * (1 - z)) := mul_le_mul (pow_le_one₀ hz_pos.le hz_lt1.le) this
                (sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)) zero_le_one
            _ = 3 * (1 - z) := one_mul _
        · suffices |z ^ 13 - z ^ 21| ≤ 8 * (1 - z) by simpa [R, L323Raw, Cvec] using this
          have := one_sub_pow_le_mul hz_pos.le hz_lt1.le 8
          rw [abs_of_nonneg
            (sub_nonneg.mpr (pow_le_pow_of_le_one hz_pos.le hz_lt1.le (by decide : 13 ≤ 21)))]
          calc z ^ 13 - z ^ 21 = z ^ 13 * (1 - z ^ 8) := by ring
            _ ≤ 1 * (8 * (1 - z)) := mul_le_mul (pow_le_one₀ hz_pos.le hz_lt1.le) this
                (sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)) zero_le_one
            _ = 8 * (1 - z) := one_mul _
        · suffices |z ^ 22 - z ^ 18| ≤ 4 * (1 - z) by simpa [R, L323Raw, Cvec] using this
          have := one_sub_pow_le_mul hz_pos.le hz_lt1.le 4
          rw [abs_of_nonpos
            (sub_nonpos.mpr (pow_le_pow_of_le_one hz_pos.le hz_lt1.le (by decide : 18 ≤ 22))),
            neg_sub]
          calc z ^ 18 - z ^ 22 = z ^ 18 * (1 - z ^ 4) := by ring
            _ ≤ 1 * (4 * (1 - z)) := mul_le_mul (pow_le_one₀ hz_pos.le hz_lt1.le) this
                (sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)) zero_le_one
            _ = 4 * (1 - z) := one_mul _
        · suffices |z ^ 13 - z ^ 21| ≤ 8 * (1 - z) by simpa [R, L323Raw, Cvec] using this
          have := one_sub_pow_le_mul hz_pos.le hz_lt1.le 8
          rw [abs_of_nonneg
            (sub_nonneg.mpr (pow_le_pow_of_le_one hz_pos.le hz_lt1.le (by decide : 13 ≤ 21)))]
          calc z ^ 13 - z ^ 21 = z ^ 13 * (1 - z ^ 8) := by ring
            _ ≤ 1 * (8 * (1 - z)) := mul_le_mul (pow_le_one₀ hz_pos.le hz_lt1.le) this
                (sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)) zero_le_one
            _ = 8 * (1 - z) := one_mul _
        · simp [R, L323Raw, Cvec]
        · simp [R, L323Raw, Cvec]
        · suffices |z ^ 22 - z ^ 18| ≤ 4 * (1 - z) by simpa [R, L323Raw, Cvec] using this
          have := one_sub_pow_le_mul hz_pos.le hz_lt1.le 4
          rw [abs_of_nonpos
            (sub_nonpos.mpr (pow_le_pow_of_le_one hz_pos.le hz_lt1.le (by decide : 18 ≤ 22))),
            neg_sub]
          calc z ^ 18 - z ^ 22 = z ^ 18 * (1 - z ^ 4) := by ring
            _ ≤ 1 * (4 * (1 - z)) := mul_le_mul (pow_le_one₀ hz_pos.le hz_lt1.le) this
                (sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)) zero_le_one
            _ = 4 * (1 - z) := one_mul _
        · simp [R, L323Raw, Cvec]
        · simp [R, L323Raw, Cvec]
      calc ∑ i : Fin 3, ∑ j : Fin 3, |R i j| ≤ _ :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h1 i j))
        _ = 27 * (1 - z) := by
            simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
            norm_num; ring
    have hrem : |∑ i : Fin 3, ∑ j : Fin 3, Minv a i * Minv b j * R i j| ≤
        ((3 / 5 : ℝ) / (1 - z)) ^ 2 * (27 * (1 - z)) := by
      calc |∑ i, ∑ j, Minv a i * Minv b j * R i j|
          ≤ ∑ i, ∑ j, |Minv a i * Minv b j * R i j| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i, ∑ j, ((3 / 5 : ℝ) / (1 - z)) ^ 2 * |R i j| := by
            refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
            rw [abs_mul, abs_mul, sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hMinv_ub a i) (hMinv_ub b j)
              (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ = ((3 / 5 : ℝ) / (1 - z)) ^ 2 * ∑ i, ∑ j, |R i j| := by
            simp_rw [← Finset.mul_sum]
        _ ≤ ((3 / 5 : ℝ) / (1 - z)) ^ 2 * (27 * (1 - z)) :=
            mul_le_mul_of_nonneg_left hR_sum (by positivity)
    have hrem_num : ((3 / 5 : ℝ) / (1 - z)) ^ 2 * (27 * (1 - z)) < 2499 := by
      have heq : ((3 / 5 : ℝ) / (1 - z)) ^ 2 * (27 * (1 - z)) =
          (243 / 25 : ℝ) / (1 - z) := by field_simp [(by linarith only [hz_lt1] : 1 - z ≠ 0)]; ring
      rw [heq]
      calc (243 / 25 : ℝ) / (1 - z) ≤ (243 / 25 : ℝ) / (1 / 251) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1z_lo
        _ < 2499 := by norm_num
    have hdiag : |(if a = 2 then (1 : ℝ) else 0) * (if b = 2 then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    calc |gamma a b| ≤ |(if a = 2 then (1 : ℝ) else 0) * (if b = 2 then 1 else 0)| +
            |∑ i, ∑ j, Minv a i * Minv b j * R i j| := by rw [hdecomp]; exact abs_add_le _ _
      _ < 1 + 2499 := by linarith only [hdiag, hrem, hrem_num]
      _ = 2500 := by norm_num
  have hgain_lb : (1 / (2 * 10 ^ 7) : ℝ) <
      (∑ i : Fin 3, ∑ j : Fin 3, w323 t i * w323 t j * z ^ (L323Raw i j)) - v323 t ^ 2 :=
    table323_gain_lb ht_lo ht_hi
  let eta : ℝ := 1 / 500000
  have heta_pos : 0 < eta := by norm_num
  let wt : Fin 3 → Fin 3 → ℝ := fun a b => theta323 t a * theta323 t b - eta * gamma a b
  have hwt_nn : ∀ a b : Fin 3, 0 ≤ wt a b := fun a b => by
    have hth := (theta323_bounds ht1.le ht_hi).2
    have h1 : (9 / 1600 : ℝ) < theta323 t a * theta323 t b := by
      have ha := hth a; have hb := hth b; nlinarith only [ha, hb]
    have h2 : eta * gamma a b < 2500 / 500000 := by
      have hab : gamma a b ≤ |gamma a b| := le_abs_self _
      dsimp [eta]
      nlinarith only [hab, hgamma_ub a b]
    dsimp [wt]
    exact sub_nonneg.mpr (le_trans h2.le (le_trans (by norm_num) h1.le))
  let tot : ℝ := (∑ a : Fin 3, ∑ b : Fin 3, wt a b) + eta
  have hrow_sum : ∀ u0 u1 : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, wt a b * (M323 z u0 a * M323 z u1 b)) + eta * z ^ (L323Raw u0 u1) =
      v323 t ^ 2 := by
    intro u0 u1
    have hinv_T : ∑ a : Fin 3, ∑ b : Fin 3, gamma a b * (M323 z u0 a * M323 z u1 b) =
        z ^ (L323Raw u0 u1) := by
      have hexp : ∀ a b : Fin 3, gamma a b * (M323 z u0 a * M323 z u1 b) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            (M323 z u0 a * Minv a i) * (M323 z u1 b * Minv b j) * z ^ (L323Raw i j) := by
        intro a b; dsimp [gamma]; simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ =>
          Finset.sum_congr rfl (fun j _ => by ring))
      simp_rw [hexp]
      have hcomm1 : (∑ a, ∑ b, ∑ i, ∑ j,
          (M323 z u0 a * Minv a i) * (M323 z u1 b * Minv b j) * z ^ (L323Raw i j)) =
          ∑ i, ∑ j, (∑ a, M323 z u0 a * Minv a i) * (∑ b, M323 z u1 b * Minv b j) *
            z ^ (L323Raw i j) := by
        have hinner : ∀ i j : Fin 3,
            (∑ a : Fin 3, ∑ b : Fin 3,
              (M323 z u0 a * Minv a i) * (M323 z u1 b * Minv b j) * z ^ (L323Raw i j)) =
            (∑ a, M323 z u0 a * Minv a i) * (∑ b, M323 z u1 b * Minv b j) *
              z ^ (L323Raw i j) := fun i j => by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum, Finset.sum_mul]
        calc _ = ∑ a, ∑ i, ∑ b, ∑ j,
                (M323 z u0 a * Minv a i) * (M323 z u1 b * Minv b j) * z ^ (L323Raw i j) :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = ∑ i, ∑ a, ∑ b, ∑ j,
                (M323 z u0 a * Minv a i) * (M323 z u1 b * Minv b j) * z ^ (L323Raw i j) :=
              Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ a, ∑ b,
                (M323 z u0 a * Minv a i) * (M323 z u1 b * Minv b j) * z ^ (L323Raw i j) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              calc _ = ∑ a, ∑ j, ∑ b,
                      (M323 z u0 a * Minv a i) * (M323 z u1 b * Minv b j) * z ^ (L323Raw i j) :=
                    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
                _ = _ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hinner i j))
      rw [hcomm1]
      have hMM : ∀ u k : Fin 3, ∑ a : Fin 3, M323 z u a * Minv a k = if u = k then 1 else 0 := by
        intro u k
        have heq : ∑ a : Fin 3, M323 z u a * Minv a k =
            (∑ a : Fin 3, M323 z u a * adjM323 z k a) / detM323 z := by
          simp only [Minv, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
        rw [heq, M323_adj_id z u k]
        split_ifs <;> simp [div_self hdet_ne]
      simp_rw [hMM]
      rw [Finset.sum_eq_single u0 _ (fun h => False.elim (h (Finset.mem_univ _)))]
      · rw [Finset.sum_eq_single u1 _ (fun h => False.elim (h (Finset.mem_univ _)))]
        · simp
        · intro j _ hj; simp [hj.symm]
      · intro i _ hi; simp [hi.symm]
    have hth_prod : ∑ a : Fin 3, ∑ b : Fin 3,
        (theta323 t a * theta323 t b) * (M323 z u0 a * M323 z u1 b) = v323 t ^ 2 := by
      have h1 : ∀ a b : Fin 3, (theta323 t a * theta323 t b) * (M323 z u0 a * M323 z u1 b) =
          (M323 z u0 a * theta323 t a) * (M323 z u1 b * theta323 t b) := fun a b => by ring
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [M_theta323_eq_v ht_pos u0, M_theta323_eq_v ht_pos u1, sq]
    calc (∑ a, ∑ b, (theta323 t a * theta323 t b - eta * gamma a b) * (M323 z u0 a * M323 z u1 b)) +
          eta * z ^ (L323Raw u0 u1)
        = (∑ a, ∑ b, (theta323 t a * theta323 t b) * (M323 z u0 a * M323 z u1 b)) -
            eta * (∑ a, ∑ b, gamma a b * (M323 z u0 a * M323 z u1 b)) +
            eta * z ^ (L323Raw u0 u1) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      _ = v323 t ^ 2 := by rw [hth_prod, hinv_T]; ring
  have htot_pos : 0 < tot := by
    have h1 : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, wt a b :=
      Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hwt_nn a b))
    dsimp [tot]; linarith only [h1, heta_pos]
  have htot_ub : tot ≤ 1 - (10 : ℝ) ^ (-13 : ℤ) := by
    have hw := w323_prob ht1.le ht_hi
    have hw_row := Finset.sum_congr rfl (fun u0 (_ : u0 ∈ (Finset.univ : Finset (Fin 3))) =>
      Finset.sum_congr rfl (fun u1 (_ : u1 ∈ (Finset.univ : Finset (Fin 3))) =>
        congrArg (fun x => w323 t u0 * w323 t u1 * x) (hrow_sum u0 u1)))
    have hlhs_w : ∑ u0 : Fin 3, ∑ u1 : Fin 3, w323 t u0 * w323 t u1 * v323 t ^ 2 = v323 t ^ 2 := by
      calc _ = (∑ u0 : Fin 3, ∑ u1 : Fin 3, w323 t u0 * w323 t u1) * v323 t ^ 2 := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ u0 : Fin 3, w323 t u0 * ∑ u1 : Fin 3, w323 t u1) * v323 t ^ 2 := by
            simp_rw [Finset.mul_sum]
        _ = v323 t ^ 2 := by
            rw [Finset.sum_congr rfl (fun u0 _ => by rw [hw.2, mul_one]), hw.2, one_mul]
    have hsum_eq := table323_wt_sum_eq ht_pos wt eta
    have htot_id : tot * v323 t ^ 2 =
        v323 t ^ 2 - eta * ((∑ i, ∑ j, w323 t i * w323 t j * z ^ (L323Raw i j)) - v323 t ^ 2) := by
      dsimp only [z] at hw_row
      dsimp only [tot, z]
      linarith only [hsum_eq, hw_row, hlhs_w]
    have hv2_pos : 0 < v323 t ^ 2 := sq_pos_of_pos hv_pos
    have h1 : (10 : ℝ) ^ (-13 : ℤ) < eta * ((∑ i, ∑ j, w323 t i * w323 t j * z ^ (L323Raw i j)) -
        v323 t ^ 2) := by
      have he : (10 : ℝ) ^ (-13 : ℤ) = eta * (1 / (2 * 10 ^ 7) : ℝ) := by dsimp [eta]; norm_num
      rw [he]
      exact mul_lt_mul_of_pos_left hgain_lb heta_pos
    have h2 : tot * v323 t ^ 2 < v323 t ^ 2 - (10 : ℝ) ^ (-13 : ℤ) := by linarith only [htot_id, h1]
    have h3 : (10 : ℝ) ^ (-13 : ℤ) ≤ (10 : ℝ) ^ (-13 : ℤ) / v323 t ^ 2 := by
      rw [le_div_iff₀ hv2_pos]
      have hv2_le1 : v323 t ^ 2 ≤ 1 := pow_le_one₀ hv_pos.le hv_le1
      exact mul_le_of_le_one_right (by positivity) hv2_le1
    rw [← lt_div_iff₀ hv2_pos] at h2
    have h4 : (v323 t ^ 2 - (10 : ℝ) ^ (-13 : ℤ)) / v323 t ^ 2 =
        1 - (10 : ℝ) ^ (-13 : ℤ) / v323 t ^ 2 := by field_simp [hv2_pos.ne']
    rw [h4] at h2
    exact le_trans h2.le (sub_le_sub_left h3 1)
  exact ⟨wt, eta, heta_pos, hwt_nn, htot_pos, htot_ub, hrow_sum⟩

private lemma table323_V2_gt_V1_sq {t : ℝ} (ht_lo : 251 / 250 ≤ t) (ht_hi : t ≤ 41 / 40) :
    V_b table323 1 ((H323 : ℝ) * log2 t) ^ 2 < V_b table323 2 ((H323 : ℝ) * log2 t) := by
  have ht1 : 1 < t := by linarith
  have ht_pos : 0 < t := by linarith
  let z : ℝ := t⁻¹
  have hH_pos : (0 : ℝ) < (H323 : ℝ) := Nat.cast_pos.mpr (by unfold H323; positivity)
  let s : ℝ := (H323 : ℝ) * log2 t
  have hs_nn : 0 ≤ s := mul_nonneg hH_pos.le (log2_nonneg ht1.le)
  have hpow_z : ∀ x : ℝ, (2 : ℝ) ^ (-s * (x / H323)) = z ^ x := fun x => by
    have heq : -s * (x / H323) = log2 t * (-x) := by dsimp [s]; field [hH_pos.ne']
    rw [heq, Real.rpow_mul (by norm_num), two_rpow_log2_eq ht_pos, Real.rpow_neg ht_pos.le,
      Real.inv_rpow ht_pos.le]
  obtain ⟨hv_sq_gt_half, _, hv_le1⟩ := table323_v_bounds ht_lo ht_hi
  obtain ⟨wt, eta, heta_pos, hwt_nn, htot_pos, htot_ub, hrow_sum⟩ :=
    table323_matrix_gap ht_lo ht_hi
  let tot : ℝ := (∑ a : Fin 3, ∑ b : Fin 3, wt a b) + eta
  have hV2_lb : v323 t ^ 2 / (1 - (10 : ℝ) ^ (-13 : ℤ)) ≤ V_b table323 2 s := by
    refine le_csInf (ch03_outer_Vb_nonempty table323 2 s) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hbdd : BddAbove { w : ℝ | ∃ l : Word table323.X (2 : ℕ+).1 → ℝ,
        IsUpperVector table323 2 l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
      refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
      calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_nn) (hl.1 u)))
              (hP.1 u))
        _ = 1 := by simpa using hP.2
    let lA : Fin 3 → ℝ := fun x => if x.1 = 0 then 18 / H323 else if x.1 = 1 then 0 else 15 / H323
    let lB : Fin 3 → ℝ :=
      fun x => if x.1 = 0 then 9 / H323 else if x.1 = 1 then 6 / H323 else 12 / H323
    let lC : Fin 3 → ℝ :=
      fun x => if x.1 = 0 then 9 / H323 else if x.1 = 1 then 12 / H323 else 9 / H323
    let lcol1 : Fin 3 → Fin 3 → ℝ := fun j x =>
      if j.1 = 0 then lA x else if j.1 = 1 then lB x else lC x
    have hlcol1 : ∀ j : Fin 3, IsUpperVector table323 1 (fun u => lcol1 j (u 0)) := fun j => by
      fin_cases j
      · convert table323_one_letter_strategy 1 (by norm_num) (by norm_num) using 1
        ext u
        obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
        dsimp [lcol1]; rw [hx0]; fin_cases x0 <;> (dsimp [lA]; norm_num)
      · convert table323_one_letter_strategy (1 / 2) (by norm_num) (by norm_num) using 1
        ext u
        obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
        dsimp [lcol1]; rw [hx0]; fin_cases x0 <;> (dsimp [lB]; norm_num)
      · convert table323_one_letter_strategy 0 (by norm_num) (by norm_num) using 1
        ext u
        obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
        dsimp [lcol1]; rw [hx0]; fin_cases x0 <;> (dsimp [lC]; norm_num)
    let lprod : Fin 3 → Fin 3 → Word table323.X (2 : ℕ+).1 → ℝ := fun a b u =>
      lcol1 a (u 0) + lcol1 b (u 1)
    have hlprod_uv : ∀ a b : Fin 3, IsUpperVector table323 2 (lprod a b) := by
      intro a b
      have ha1 := (isUpperVector_one_iff table323 (lcol1 a)).mp (hlcol1 a)
      have hb1 := (isUpperVector_one_iff table323 (lcol1 b)).mp (hlcol1 b)
      have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by erw [pnat_two_val, Nat.cast_two]
      refine ⟨fun u => add_nonneg (ha1.1 (u 0)).1 (hb1.1 (u 1)).1,
        fun u => by rw [h2_eq]; linarith [(ha1.1 (u 0)).2, (hb1.1 (u 1)).2], fun μ hμ => ?_⟩
      rw [ch03_sum_fin2 pnat_two_val]
      have h0eq : (⟨0, by rw [pnat_two_val]; decide⟩ : Fin (2 : ℕ+).1) = 0 :=
        Fin.ext (by simp [pnat_two_val])
      have h1eq : (⟨1, by rw [pnat_two_val]; decide⟩ : Fin (2 : ℕ+).1) = 1 :=
        Fin.ext (by simp [pnat_two_val])
      rw [h0eq, h1eq]
      have hg0 := ha1.2 _ (marginal_isProbDist hμ 0)
      have hg1 := hb1.2 _ (marginal_isProbDist hμ 1)
      have hs0 : (∑ x : Fin table323.X, (∑ u, if u 0 = x then μ u else 0) * lcol1 a x) =
          ∑ u, μ u * lcol1 a (u 0) := by
        classical
        calc _ = ∑ x : Fin table323.X, ∑ u, if u 0 = x then μ u * lcol1 a x else 0 := by
              refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun u _ => by
                split_ifs with h
                · rcases h.symm with rfl; rfl
                · exact zero_mul _)
          _ = ∑ u, ∑ x : Fin table323.X, if u 0 = x then μ u * lcol1 a x else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun u _ => by simp)
      have hs1 : (∑ x : Fin table323.X, (∑ u, if u 1 = x then μ u else 0) * lcol1 b x) =
          ∑ u, μ u * lcol1 b (u 1) := by
        classical
        calc _ = ∑ x : Fin table323.X, ∑ u, if u 1 = x then μ u * lcol1 b x else 0 := by
              refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun u _ => by
                split_ifs with h
                · rcases h.symm with rfl; rfl
                · exact zero_mul _)
          _ = ∑ u, ∑ x : Fin table323.X, if u 1 = x then μ u * lcol1 b x else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun u _ => by simp)
      simp_rw [lprod, mul_add, Finset.sum_add_distrib]; linarith only [hg0, hg1, hs0, hs1]
    let lJ : Word table323.X (2 : ℕ+).1 → ℝ := fun u => (L323Raw (u 0) (u 1) : ℝ) / H323
    have hlJ : IsUpperVector table323 2 lJ := table323_joint_upperVector
    let Ea : Fin 3 → Fin 3 → ℝ := fun a b => ∑ u, P u * (2 : ℝ) ^ (-s * lprod a b u)
    let EJ : ℝ := ∑ u, P u * (2 : ℝ) ^ (-s * lJ u)
    have hE_ub : ∀ a b, Ea a b ≤ sSup { w : ℝ | ∃ l : Word table323.X (2 : ℕ+).1 → ℝ,
        IsUpperVector table323 2 l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := fun a b =>
      le_csSup hbdd ⟨lprod a b, hlprod_uv a b, rfl⟩
    have hEJ_ub : EJ ≤ sSup { w : ℝ | ∃ l : Word table323.X (2 : ℕ+).1 → ℝ,
        IsUpperVector table323 2 l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } :=
      le_csSup hbdd ⟨lJ, hlJ, rfl⟩
    have hsum_P : (∑ a : Fin 3, ∑ b : Fin 3, wt a b * Ea a b) + eta * EJ = v323 t ^ 2 := by
      have hterm : ∀ u : Word table323.X (2 : ℕ+).1,
          (∑ a : Fin 3, ∑ b : Fin 3, wt a b * (2 : ℝ) ^ (-s * lprod a b u)) +
            eta * (2 : ℝ) ^ (-s * lJ u) = v323 t ^ 2 := by
        intro u
        have hp_ab : ∀ a b : Fin 3, (2 : ℝ) ^ (-s * lprod a b u) =
            M323 z (u 0) a * M323 z (u 1) b := fun a b => by
          dsimp [lprod]
          have h1 : ∀ c x : Fin 3, (2 : ℝ) ^ (-s * lcol1 c x) = M323 z x c := fun c x => by
            fin_cases c <;> fin_cases x
            all_goals dsimp [lcol1, lA, lB, lC, M323]
            all_goals first
              | simp only [mul_zero, Real.rpow_zero]
              | (rw [hpow_z, ← Real.rpow_natCast]; norm_num)
          rw [mul_add, Real.rpow_add (by norm_num), h1 a (u 0), h1 b (u 1)]
        have hp_J : (2 : ℝ) ^ (-s * lJ u) = z ^ (L323Raw (u 0) (u 1)) := by
          dsimp [lJ]; rw [hpow_z, Real.rpow_natCast]
        simp_rw [hp_ab, hp_J]
        exact hrow_sum (u 0) (u 1)
      have hswap : (∑ a : Fin 3, ∑ b : Fin 3, wt a b * ∑ u : Word table323.X (2 : ℕ+).1,
            P u * (2 : ℝ) ^ (-s * lprod a b u)) =
          ∑ u : Word table323.X (2 : ℕ+).1, P u *
            ∑ a : Fin 3, ∑ b : Fin 3, wt a b * (2 : ℝ) ^ (-s * lprod a b u) := by
        calc (∑ a : Fin 3, ∑ b : Fin 3, wt a b * ∑ u : Word table323.X (2 : ℕ+).1,
                P u * (2 : ℝ) ^ (-s * lprod a b u))
            = ∑ a : Fin 3, ∑ b : Fin 3, ∑ u : Word table323.X (2 : ℕ+).1,
                wt a b * (P u * (2 : ℝ) ^ (-s * lprod a b u)) := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
              rw [Finset.mul_sum]
          _ = ∑ a : Fin 3, ∑ u : Word table323.X (2 : ℕ+).1, ∑ b : Fin 3,
                wt a b * (P u * (2 : ℝ) ^ (-s * lprod a b u)) :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = ∑ u : Word table323.X (2 : ℕ+).1, ∑ a : Fin 3, ∑ b : Fin 3,
                wt a b * (P u * (2 : ℝ) ^ (-s * lprod a b u)) := Finset.sum_comm
          _ = ∑ u : Word table323.X (2 : ℕ+).1, P u *
                ∑ a : Fin 3, ∑ b : Fin 3, wt a b * (2 : ℝ) ^ (-s * lprod a b u) := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun b _ => by ring)
      calc (∑ a, ∑ b, wt a b * ∑ u, P u * (2 : ℝ) ^ (-s * lprod a b u)) +
            eta * ∑ u, P u * (2 : ℝ) ^ (-s * lJ u)
          = (∑ u : Word table323.X (2 : ℕ+).1, P u *
                ∑ a : Fin 3, ∑ b : Fin 3, wt a b * (2 : ℝ) ^ (-s * lprod a b u)) +
              ∑ u : Word table323.X (2 : ℕ+).1, P u * (eta * (2 : ℝ) ^ (-s * lJ u)) := by
            rw [hswap, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl (fun u _ => by ring)
        _ = ∑ u, P u * ((∑ a, ∑ b, wt a b * (2 : ℝ) ^ (-s * lprod a b u)) +
              eta * (2 : ℝ) ^ (-s * lJ u)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun u _ => by ring)
        _ = ∑ u, P u * v323 t ^ 2 := Finset.sum_congr rfl (fun u _ => by rw [hterm u])
        _ = v323 t ^ 2 := by rw [← Finset.sum_mul, hP.2, one_mul]
    let S_sup := sSup { w : ℝ | ∃ l : Word table323.X (2 : ℕ+).1 → ℝ,
      IsUpperVector table323 2 l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) }
    have hS_mul : v323 t ^ 2 ≤ tot * S_sup := by
      rw [← hsum_P]
      calc (∑ a, ∑ b, wt a b * Ea a b) + eta * EJ
          ≤ (∑ a, ∑ b, wt a b * S_sup) + eta * S_sup :=
            add_le_add (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
              mul_le_mul_of_nonneg_left (hE_ub a b) (hwt_nn a b))))
              (mul_le_mul_of_nonneg_left hEJ_ub heta_pos.le)
        _ = tot * S_sup := by dsimp [tot]; simp_rw [← Finset.sum_mul]; ring
    have hle1 : v323 t ^ 2 / tot ≤ S_sup := (div_le_iff₀ htot_pos).mpr (by linarith)
    exact le_trans (div_le_div_of_nonneg_left (by positivity) htot_pos htot_ub) hle1
  have hV1 := (table323_V1_bounds ht1 ht_hi).2
  have hgap : (v323 t + 90 / (H323 : ℝ)) ^ 2 < v323 t ^ 2 / (1 - (10 : ℝ) ^ (-13 : ℤ)) := by
    have h_diff : (v323 t + 90 / (H323 : ℝ)) ^ 2 - v323 t ^ 2 < (1 / (2 * 10 ^ 13) : ℝ) := by
      have h90 : (90 / (H323 : ℝ)) = 9 * (10 : ℝ) ^ (-15 : ℤ) := by dsimp [H323]; norm_num
      have h1 : (v323 t + 90 / (H323 : ℝ)) ^ 2 - v323 t ^ 2 =
          (2 * v323 t + 90 / (H323 : ℝ)) * (90 / (H323 : ℝ)) := by ring
      rw [h1, h90]
      nlinarith [hv_le1, (by norm_num : (2 * 1 + 9 * (10 : ℝ) ^ (-15 : ℤ)) *
        (9 * (10 : ℝ) ^ (-15 : ℤ)) < (1 / (2 * 10 ^ 13) : ℝ))]
    have hdenom : 0 < 1 - (10 : ℝ) ^ (-13 : ℤ) := by norm_num
    rw [lt_div_iff₀ hdenom]
    nlinarith [h_diff, hv_sq_gt_half]
  have hV1_nn : 0 ≤ V_b table323 1 s := (V_b_pos table323 1 hs_nn).le
  have hV1_sq : V_b table323 1 s ^ 2 ≤ (v323 t + 90 / (H323 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hV1_nn hV1 2
  exact lt_of_le_of_lt hV1_sq (lt_of_lt_of_le hgap hV2_lb)

private def v323Q (t : ℚ) : ℚ :=
  let z := t⁻¹
  let p := z ^ 3
  p ^ 3 - p ^ 6 * (1 - p) / (1 + 2 * p ^ 3)

private lemma v323_eq_cast (t : ℚ) : v323 (t : ℝ) = (v323Q t : ℝ) := by
  dsimp [v323, v323Q]; push_cast; rfl

private lemma h90_lt_2_neg45 : 90 * 2 ^ 45 < H323 := by decide

private def num323Pos : ℕ := 57407932924366186081
private def den323Pos : ℕ := 58697943548366186081
private def num323Neg : ℕ :=
  8507542272487168245031028694594701841994919516996444913965111151
private def den323Neg : ℕ :=
  8604698880486895968327115987553878016000000000000000000000000000

private lemma pow_check_323_pos :
    fpBase * 40 ^ 91 < powDn (natDivDn num323Pos den323Pos) 100 * 41 ^ 91 := by
  decide

private lemma pow_check_323_neg :
    powUp (natDivUp num323Neg den323Neg) 100 * 253 ^ 91 * 251 ^ 9 <
      fpBase * 250 ^ 91 * 250 ^ 9 := by
  decide

private lemma v323_100_pos :
    let high : ℝ := 41 / 40
    1 < v323 high ^ 100 * high ^ 991 := by
  intro high
  let r : ℚ := v323Q (41 / 40) * (41 / 40) ^ 9
  have hr_eq : r = (num323Pos : ℚ) / (den323Pos : ℚ) := by
    dsimp [r, v323Q, num323Pos, den323Pos]; norm_num
  have hdn := powDn_nat_spec (a := num323Pos) (b := den323Pos) (by decide) 100
  rw [← hr_eq] at hdn
  have hchk :
      (1 : ℚ) < ((powDn (natDivDn num323Pos den323Pos) 100 : ℚ) / fpBase) *
        (41 / 40) ^ 91 := by
    have hfp : (0 : ℚ) < fpBase := Nat.cast_pos.mpr fpBase_pos
    have hnat : (fpBase * 40 ^ 91 : ℚ) <
        (powDn (natDivDn num323Pos den323Pos) 100 : ℚ) * 41 ^ 91 := by
      exact_mod_cast pow_check_323_pos
    rw [div_pow, div_mul_div_comm, lt_div_iff₀ (by positivity)]
    linarith
  have hq : (1 : ℚ) < r ^ 100 * (41 / 40) ^ 91 :=
    lt_of_lt_of_le hchk (mul_le_mul_of_nonneg_right hdn (by positivity))
  have hR : (1 : ℝ) < (r : ℝ) ^ 100 * ((41 / 40 : ℚ) : ℝ) ^ 91 := by exact_mod_cast hq
  have heq : (r : ℝ) ^ 100 * ((41 / 40 : ℚ) : ℝ) ^ 91 = v323 high ^ 100 * high ^ 991 := by
    have hv := v323_eq_cast (41 / 40)
    have hh : ((41 / 40 : ℚ) : ℝ) = high := by norm_num [high]
    rw [hh] at hv
    rw [hh, hv]; dsimp [r]; push_cast
    rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
  rwa [heq] at hR

private lemma v323Q_253_val :
    v323Q (253 / 250) =
      241798894435501551024774357402801513671875000000000 /
        272276703912707040823825994919516996444913965111151 := by
  dsimp [v323Q]; norm_num

private lemma v323_100_neg :
    let mid : ℝ := 253 / 250
    let low : ℝ := 251 / 250
    (v323 mid + 90 / (H323 : ℝ)) ^ 100 * mid ^ 991 * low ^ 9 < 1 := by
  intro mid low
  have h90_eps : (90 : ℝ) / (H323 : ℝ) < 1 / (2 : ℝ) ^ 45 := by
    have hq : (90 * 2 ^ 45 : ℝ) < (H323 : ℝ) := by exact_mod_cast h90_lt_2_neg45
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  let r : ℚ := (v323Q (253 / 250) + 1 / 2 ^ 45) * (253 / 250) ^ 9
  have hr_eq : r = (num323Neg : ℚ) / (den323Neg : ℚ) := by
    let vqn : ℕ := 241798894435501551024774357402801513671875000000000
    let vqd : ℕ := 272276703912707040823825994919516996444913965111151
    have hvq : v323Q (253 / 250) = (vqn : ℚ) / (vqd : ℚ) := by
      dsimp [vqn, vqd]; exact_mod_cast v323Q_253_val
    dsimp [r]
    rw [hvq, div_pow, div_add_div _ _ (by positivity) (by positivity), mul_one,
      div_mul_div_comm, div_eq_div_iff (by positivity) (by dsimp [den323Neg]; positivity)]
    exact_mod_cast (by
      decide : (vqn * 2 ^ 45 + vqd) * 253 ^ 9 * den323Neg =
        num323Neg * (vqd * 2 ^ 45 * 250 ^ 9))
  have hup := powUp_nat_spec (a := num323Neg) (b := den323Neg) (by decide) 100
  rw [← hr_eq] at hup
  have hchk :
      ((powUp (natDivUp num323Neg den323Neg) 100 : ℚ) / fpBase) *
        (253 / 250) ^ 91 * (251 / 250) ^ 9 < 1 := by
    have hfp : (0 : ℚ) < fpBase := Nat.cast_pos.mpr fpBase_pos
    have hnat : ((powUp (natDivUp num323Neg den323Neg) 100 : ℚ) * 253 ^ 91 * 251 ^ 9) <
        (fpBase * 250 ^ 91 * 250 ^ 9 : ℚ) := by
      exact_mod_cast pow_check_323_neg
    rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, div_lt_one (by positivity)]
    linarith
  have hq : r ^ 100 * (253 / 250) ^ 91 * (251 / 250) ^ 9 < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hup (by positivity))
      (by positivity)) hchk
  have hR : (r : ℝ) ^ 100 * ((253 / 250 : ℚ) : ℝ) ^ 91 * ((251 / 250 : ℚ) : ℝ) ^ 9 < 1 := by
    exact_mod_cast hq
  have hv_mid : v323 mid = (v323Q (253 / 250) : ℝ) := by
    have hm_cast : mid = ((253 / 250 : ℚ) : ℝ) := by norm_num [mid]
    rw [hm_cast]
    exact v323_eq_cast (253 / 250)
  have hnn : 0 ≤ v323 mid + 90 / (H323 : ℝ) := by
    refine add_nonneg ?_ (by positivity)
    have hq_nn : (0 : ℚ) ≤ v323Q (253 / 250) := by rw [v323Q_253_val]; positivity
    rw [hv_mid]; exact_mod_cast hq_nn
  have hmono : (v323 mid + 90 / (H323 : ℝ)) ^ 100 ≤ (v323 mid + 1 / (2 : ℝ) ^ 45) ^ 100 :=
    pow_le_pow_left₀ hnn (by linarith) 100
  have heq : (r : ℝ) ^ 100 * ((253 / 250 : ℚ) : ℝ) ^ 91 * ((251 / 250 : ℚ) : ℝ) ^ 9 =
      (v323 mid + 1 / (2 : ℝ) ^ 45) ^ 100 * mid ^ 991 * low ^ 9 := by
    have hm_cast : ((253 / 250 : ℚ) : ℝ) = mid := by norm_num [mid]
    have hl_cast : ((251 / 250 : ℚ) : ℝ) = low := by norm_num [low]
    rw [hm_cast, hl_cast, hv_mid]; dsimp [r]; push_cast
    rw [mul_pow, ← pow_mul, show (253 / 250 : ℝ) = mid from rfl, mul_assoc (_ ^ 100),
      ← pow_add, show 9 * 100 + 91 = 991 by decide]
  rw [heq] at hR
  have hmul : (v323 mid + 90 / (H323 : ℝ)) ^ 100 * mid ^ 991 * low ^ 9 ≤
      (v323 mid + 1 / (2 : ℝ) ^ 45) ^ 100 * mid ^ 991 * low ^ 9 := by gcongr
  exact lt_of_le_of_lt hmul hR

private lemma v323_100_inequalities :
    let high : ℝ := 41 / 40
    let mid : ℝ := 253 / 250
    let low : ℝ := 251 / 250
    1 < v323 high ^ 100 * high ^ 991 ∧
    (v323 mid + 90 / (H323 : ℝ)) ^ 100 * mid ^ 991 * low ^ 9 < 1 :=
  ⟨v323_100_pos, v323_100_neg⟩

private lemma table323_lmid_upper :
    let l1 : Fin 3 → ℝ := fun x => if x.1 = 0 then (9 : ℝ) / H323 else (10 : ℝ) / H323
    IsUpperVector table323 2 (fun u : Word table323.X (2 : ℕ+).1 => l1 (u 0) + l1 (u 1)) := by
  intro l1
  have hl1 : IsUpperVector table323 1 (fun u : Word table323.X 1 => l1 (u 0)) := by
    convert table323_one_letter_strategy (1 / 6) (by norm_num) (by norm_num) using 1
    ext u
    obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
    rw [hx0]; fin_cases x0 <;> (dsimp only [l1]; norm_num)
  have hm1 := (isUpperVector_one_iff table323 l1).mp hl1
  have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by exact_mod_cast pnat_two_val
  refine ⟨fun u => add_nonneg (hm1.1 (u 0)).1 (hm1.1 (u 1)).1,
    fun u => by rw [h2_eq]; linarith only [(hm1.1 (u 0)).2, (hm1.1 (u 1)).2], fun μ hμ => ?_⟩
  rw [ch03_sum_fin2 pnat_two_val]
  have h0eq : (⟨0, by rw [pnat_two_val]; decide⟩ : Fin (2 : ℕ+).1) = 0 :=
    Fin.ext (by simp [pnat_two_val])
  have h1eq : (⟨1, by rw [pnat_two_val]; decide⟩ : Fin (2 : ℕ+).1) = 1 :=
    Fin.ext (by simp [pnat_two_val])
  rw [h0eq, h1eq]
  have hg0 := hm1.2 _ (marginal_isProbDist hμ 0)
  have hg1 := hm1.2 _ (marginal_isProbDist hμ 1)
  have hs0 : (∑ x : Fin table323.X, (∑ u, if u 0 = x then μ u else 0) * l1 x) =
      ∑ u, μ u * l1 (u 0) := by
    classical
    calc _ = ∑ x : Fin table323.X, ∑ u, if u 0 = x then μ u * l1 x else 0 := by
          refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun u _ => by by_cases h : u 0 = x <;> simp [h])
      _ = ∑ u, ∑ x : Fin table323.X, if u 0 = x then μ u * l1 x else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun u _ => by simp)
  have hs1 : (∑ x : Fin table323.X, (∑ u, if u 1 = x then μ u else 0) * l1 x) =
      ∑ u, μ u * l1 (u 1) := by
    classical
    calc _ = ∑ x : Fin table323.X, ∑ u, if u 1 = x then μ u * l1 x else 0 := by
          refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun u _ => by by_cases h : u 1 = x <;> simp [h])
      _ = ∑ u, ∑ x : Fin table323.X, if u 1 = x then μ u * l1 x else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun u _ => by simp)
  simp_rw [mul_add, Finset.sum_add_distrib]
  linarith only [hg0, hg1, hs0, hs1]

private lemma table323_f2_cont {sn sp : ℝ} (hsn_pos : 0 < sn) (hD0 : 0 ≤ D323) :
    ContinuousOn (fun s => (C_b table323 2 s - s * 2 * (D323 : ℝ)) / 2) (Set.Icc sn sp) := by
  rw [Metric.continuousOn_iff]
  intro s0 hs0 ε hε
  refine ⟨ε / 4, by linarith only [hε], fun s hs hdist => ?_⟩
  have hs0_nn : 0 ≤ s0 := le_trans hsn_pos.le hs0.1
  have hs_nn : 0 ≤ s := le_trans hsn_pos.le hs.1
  have hC_diff : |C_b table323 2 s - C_b table323 2 s0| ≤ 2 * |s - s0| := by
    rcases le_total s s0 with hle | hle
    · obtain ⟨h0, h1⟩ := C_b_mono_and_lipschitz table323 2 hs_nn hle
      erw [pnat_two_val, Nat.cast_two] at h1
      rw [abs_of_nonpos (by linarith only [h0]), abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith only [h1]
    · obtain ⟨h0, h1⟩ := C_b_mono_and_lipschitz table323 2 hs0_nn hle
      erw [pnat_two_val, Nat.cast_two] at h1
      rw [abs_of_nonneg (by linarith only [h0]), abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [h1]
  have hD_le1 : (D323 : ℝ) ≤ 1 / 2 := by norm_num [D323, d323, H323]
  have hD_nn : 0 ≤ (D323 : ℝ) := Rat.cast_nonneg.mpr hD0
  have hf_diff :
      |(C_b table323 2 s - s * 2 * (D323 : ℝ)) / 2 -
        (C_b table323 2 s0 - s0 * 2 * (D323 : ℝ)) / 2| ≤ (3 / 2 : ℝ) * |s - s0| := by
    have heq :
        (C_b table323 2 s - s * 2 * (D323 : ℝ)) / 2 -
          (C_b table323 2 s0 - s0 * 2 * (D323 : ℝ)) / 2 =
        (C_b table323 2 s - C_b table323 2 s0) / 2 - (s - s0) * (D323 : ℝ) := by ring
    rw [heq]
    have h1 := abs_sub_le ((C_b table323 2 s - C_b table323 2 s0) / 2) 0 ((s - s0) * (D323 : ℝ))
    rw [sub_zero, zero_sub, abs_neg] at h1
    have h2 : |(C_b table323 2 s - C_b table323 2 s0) / 2| ≤ |s - s0| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hC_diff]
    have h3 : |(s - s0) * (D323 : ℝ)| ≤ (1 / 2 : ℝ) * |s - s0| := by
      rw [abs_mul, abs_of_nonneg hD_nn, mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hD_le1 (abs_nonneg _)
    linarith only [h1, h2, h3]
  rw [Real.dist_eq] at hdist ⊢
  linarith only [hf_diff, hdist, hε]

/-- The `3 × 2 × 3` minimal-question separation theorem (§11.5):
`R_J ≤ R_2/2 < R_1 = R_C` at `H = 10^16`, `d = 991/100`, without expanding 100th powers of `H`. -/
theorem witness_3x2x3_minimal_question :
    let high : ℝ := 41 / 40
    let mid : ℝ := 253 / 250
    let low : ℝ := 251 / 250
    (v323 mid + 90 / (H323 : ℝ)) ^ 100 * mid ^ 991 * low ^ 9 < 1 ∧
    (∀ t : ℝ, low ≤ t → t ≤ high →
      V_b table323 1 ((H323 : ℝ) * log2 t) ^ 2 < V_b table323 2 ((H323 : ℝ) * log2 t)) ∧
    R_J table323 D323 (by norm_num [D323, d323, H323]) ≤
      R_b table323 2 D323 / 2 ∧
    R_b table323 2 D323 / 2 < R_b table323 1 D323 ∧
    R_b table323 1 D323 = R_C table323 D323 (by norm_num [D323, d323, H323]) := by
  intro high mid low
  have hD0 : 0 ≤ D323 := by norm_num [D323, d323, H323]
  have hD_pos : 0 < D323 := by norm_num [D323, d323, H323]
  have hH_pos : (0 : ℝ) < (H323 : ℝ) := Nat.cast_pos.mpr (by unfold H323; positivity)
  obtain ⟨hpos_100, hneg_100⟩ := v323_100_inequalities
  have hV2_int : ∀ t : ℝ, low ≤ t → t ≤ high →
      V_b table323 1 ((H323 : ℝ) * log2 t) ^ 2 < V_b table323 2 ((H323 : ℝ) * log2 t) :=
    fun t hlo hhi => table323_V2_gt_V1_sq hlo hhi
  have hRJ_le : R_J table323 D323 hD0 ≤ R_b table323 2 D323 / 2 :=
    R_J_le_R_b_div table323 2 hD_pos
  have hR1_eq_RC : R_b table323 1 D323 = R_C table323 D323 hD0 := by
    have h1 := causal_exponential_converse table323 D323 hD0
    have h2 : R_C table323 D323 hD0 ≤ R_L table323 D323 hD0 :=
      ciInf_mono ⟨0, by
        rintro _ ⟨b, rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_C_ge_one _ b D323 hD0))
          (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
        (log2_le_log2 (by exact_mod_cast K_C_ge_one _ b D323 hD0)
          (by exact_mod_cast K_C_le_K_L _ b D323 hD0)) (Nat.cast_nonneg _))
    have h3 := R_L_le_R_1 table323 hD_pos
    linarith
  have hR1_gt : (9 / 100 : ℝ) * log2 low < R_b table323 1 D323 := by
    let sm : ℝ := (H323 : ℝ) * log2 mid
    have hsm_nn : 0 ≤ sm := mul_nonneg hH_pos.le (log2_nonneg (by norm_num [mid]))
    have hV1_ub := (table323_V1_bounds (by norm_num [mid] : 1 < mid)
      (by norm_num [mid] : mid ≤ 41 / 40)).2
    have hpow_neg : V_b table323 1 sm ^ 100 * mid ^ 991 * low ^ 9 < 1 := by
      have hV1_nn : 0 ≤ V_b table323 1 sm := (V_b_pos table323 1 hsm_nn).le
      have hpow := pow_le_pow_left₀ hV1_nn hV1_ub 100
      have hmul : V_b table323 1 sm ^ 100 * mid ^ 991 * low ^ 9 ≤
          (v323 mid + 90 / (H323 : ℝ)) ^ 100 * mid ^ 991 * low ^ 9 := by gcongr
      exact lt_of_le_of_lt hmul hneg_100
    have hlog_lt : log2 (V_b table323 1 sm ^ 100 * mid ^ 991 * low ^ 9) < 0 := by
      unfold log2
      exact div_neg_of_neg_of_pos (Real.log_neg (by
        have := V_b_pos table323 1 hsm_nn; positivity) hpow_neg) log_two_pos
    rw [log2_mul_add (by have := V_b_pos table323 1 hsm_nn; positivity) (by norm_num [low]),
      log2_mul_add (pow_pos (V_b_pos table323 1 hsm_nn) 100) (by norm_num [mid]),
      log2_pow_eq (V_b_pos table323 1 hsm_nn) 100,
      log2_pow_eq (by norm_num [mid]) 991, log2_pow_eq (by norm_num [low]) 9] at hlog_lt
    simp only [Nat.cast_ofNat] at hlog_lt
    have hD_eq : (D323 : ℝ) = 991 / (100 * (H323 : ℝ)) := by
      dsimp [D323, d323]; push_cast; rw [div_div]
    have hobj_gt : (9 / 100 : ℝ) * log2 low <
        C_b table323 1 sm - sm * ((1 : ℕ+) : ℕ) * (D323 : ℝ) := by
      have h1_coe : (((1 : ℕ+) : ℕ) : ℝ) = 1 := by exact_mod_cast (by decide : ((1 : ℕ+) : ℕ) = 1)
      have hcancel : sm * ((1 : ℕ+) : ℕ) * (D323 : ℝ) = 991 * log2 mid / 100 := by
        rw [h1_coe, mul_one, hD_eq]; dsimp [sm]; field_simp [hH_pos.ne']
      rw [hcancel]; unfold C_b; linarith only [hlog_lt]
    have hR1_mem : C_b table323 1 sm - sm * ((1 : ℕ+) : ℕ) * (D323 : ℝ) ≤ R_b table323 1 D323 :=
      le_csSup (R_b_set_bddAbove table323 1 hD0) ⟨sm, hsm_nn, rfl⟩
    linarith
  have hobj2_le_zero : ∀ {s : ℝ}, (H323 : ℝ) * log2 high ≤ s →
      C_b table323 2 s - s * ((2 : ℕ+) : ℕ) * (D323 : ℝ) ≤ 0 := by
    intro s hs_ge
    let sp : ℝ := (H323 : ℝ) * log2 high
    have hsp_pos : 0 < sp := mul_pos hH_pos (by
      unfold log2; exact div_pos (Real.log_pos (by norm_num [high])) log_two_pos)
    have hv_high_pos : 0 < v323 high := by dsimp [v323]; norm_num [high]
    have hV1_sp := (table323_V1_bounds (by norm_num [high] : 1 < high) le_rfl).1
    have hV2_sp : v323 high ^ 2 ≤ V_b table323 2 sp := by
      have h1 : V_b table323 1 sp ^ 2 ≤ V_b table323 2 sp :=
        (hV2_int high (by norm_num [low, high]) le_rfl).le
      exact le_trans (pow_le_pow_left₀ hv_high_pos.le hV1_sp 2) h1
    have hC2_sp : C_b table323 2 sp ≤ 2 * (-log2 (v323 high)) := by
      unfold C_b
      have hlog := log2_le_log2 (pow_pos hv_high_pos 2) hV2_sp
      rw [log2_pow_eq hv_high_pos 2, Nat.cast_two] at hlog
      linarith
    have hobj_sp : C_b table323 2 sp - sp * ((2 : ℕ+) : ℕ) * (D323 : ℝ) < 0 := by
      have hlog_pos := Real.log_pos hpos_100
      have hlog2_pos : 0 < log2 (v323 high ^ 100 * high ^ 991) := div_pos hlog_pos log_two_pos
      rw [log2_mul_add (pow_pos hv_high_pos 100) (by norm_num [high]),
        log2_pow_eq hv_high_pos 100, log2_pow_eq (by norm_num [high]) 991] at hlog2_pos
      simp only [Nat.cast_ofNat] at hlog2_pos
      have hD_eq : (D323 : ℝ) = 991 / (100 * (H323 : ℝ)) := by
        dsimp [D323, d323]; push_cast; rw [div_div]
      have h2_coe : (((2 : ℕ+) : ℕ) : ℝ) = 2 := by exact_mod_cast (by decide : ((2 : ℕ+) : ℕ) = 2)
      have hcancel : sp * ((2 : ℕ+) : ℕ) * (D323 : ℝ) = 2 * (991 * log2 high / 100) := by
        rw [h2_coe, hD_eq]; dsimp [sp]; field_simp [hH_pos.ne']
      rw [hcancel]; linarith only [hlog2_pos, hC2_sp]
    have hV2_rpow : V_b table323 2 sp ^ (s / sp) ≤ V_b table323 2 s :=
      V_b_rpow_le table323 hsp_pos hs_ge
    have hC2_le : C_b table323 2 s ≤ (s / sp) * C_b table323 2 sp := by
      unfold C_b
      have hlog := log2_le_log2 (Real.rpow_pos_of_pos (V_b_pos table323 2 hsp_pos.le) _) hV2_rpow
      rw [log2_rpow_eq (V_b_pos table323 2 hsp_pos.le)] at hlog
      linarith
    have hs_nn : 0 ≤ s := le_trans hsp_pos.le hs_ge
    have hmul : C_b table323 2 s - s * ((2 : ℕ+) : ℕ) * (D323 : ℝ) ≤
        (s / sp) * (C_b table323 2 sp - sp * ((2 : ℕ+) : ℕ) * (D323 : ℝ)) := by
      have h1 : (s / sp) * (sp * ((2 : ℕ+) : ℕ) * (D323 : ℝ)) =
          s * ((2 : ℕ+) : ℕ) * (D323 : ℝ) := by
        field_simp [hsp_pos.ne']
      linarith
    exact le_trans hmul
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs_nn hsp_pos.le) hobj_sp.le)
  have hobj2_lo : ∀ {s : ℝ}, 0 ≤ s → s ≤ (H323 : ℝ) * log2 low →
      (C_b table323 2 s - s * ((2 : ℕ+) : ℕ) * (D323 : ℝ)) / 2 ≤ (9 / 100 : ℝ) * log2 low := by
    intro s hs hs_le
    let lmid : Word table323.X (2 : ℕ+).1 → ℝ := fun u =>
      (if (u 0).1 = 0 then (9 : ℝ) / H323 else (10 : ℝ) / H323) +
      (if (u 1).1 = 0 then (9 : ℝ) / H323 else (10 : ℝ) / H323)
    have hmax_le : ∀ u : Word table323.X (2 : ℕ+).1, lmid u ≤ 20 / (H323 : ℝ) := fun u => by
      dsimp [lmid]
      have h0 : (if (u 0).1 = 0 then (9 : ℝ) / H323 else (10 : ℝ) / H323) ≤ (10 : ℝ) / H323 := by
        obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, u 0 = x0 := ⟨u 0, rfl⟩
        rw [hx0]
        fin_cases x0 <;> dsimp only <;>
          [exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le; exact le_rfl; exact le_rfl]
      have h1 : (if (u 1).1 = 0 then (9 : ℝ) / H323 else (10 : ℝ) / H323) ≤ (10 : ℝ) / H323 := by
        obtain ⟨x1, hx1⟩ : ∃ x1 : Fin 3, u 1 = x1 := ⟨u 1, rfl⟩
        rw [hx1]
        fin_cases x1 <;> dsimp only <;>
          [exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le; exact le_rfl; exact le_rfl]
      have hadd : (10 : ℝ) / H323 + (10 : ℝ) / H323 = 20 / H323 := by ring
      linarith only [h0, h1, hadd]
    have hlmid2 : IsUpperVector table323 2 lmid := table323_lmid_upper
    have hV2_lb : (2 : ℝ) ^ (-s * (20 / (H323 : ℝ))) ≤ V_b table323 2 s := by
      refine le_csInf (ch03_outer_Vb_nonempty table323 2 s) ?_
      rintro _ ⟨P, hP, rfl⟩
      have hbdd : BddAbove { w : ℝ | ∃ l : Word table323.X (2 : ℕ+).1 → ℝ,
          IsUpperVector table323 2 l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
        refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
        calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
              Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u)))
                (hP.1 u))
          _ = 1 := by simpa using hP.2
      calc (2 : ℝ) ^ (-s * (20 / (H323 : ℝ)))
          = ∑ u : Word table323.X (2 : ℕ+).1, P u * (2 : ℝ) ^ (-s * (20 / (H323 : ℝ))) := by
            rw [← Finset.sum_mul, hP.2, one_mul]
        _ ≤ ∑ u : Word table323.X (2 : ℕ+).1, P u * (2 : ℝ) ^ (-s * lmid u) :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonpos_left (hmax_le u) (neg_nonpos.mpr hs)))
              (hP.1 u))
        _ ≤ _ := le_csSup hbdd ⟨lmid, hlmid2, rfl⟩
    have hC2_ub : C_b table323 2 s ≤ s * (20 / (H323 : ℝ)) := by
      unfold C_b
      have hlog := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hV2_lb
      rw [log2_two_rpow] at hlog
      linarith only [hlog]
    have hD_eq : (D323 : ℝ) = 991 / (100 * (H323 : ℝ)) := by
      dsimp [D323, d323]; push_cast; rw [div_div]
    have h2_coe : (((2 : ℕ+) : ℕ) : ℝ) = 2 := by exact_mod_cast (by decide : ((2 : ℕ+) : ℕ) = 2)
    have hdiff : s * (20 / (H323 : ℝ)) - s * ((2 : ℕ+) : ℕ) * (D323 : ℝ) =
        (s / (100 * (H323 : ℝ))) * 18 := by
      rw [hD_eq, h2_coe]; field_simp [hH_pos.ne']; ring
    have hle_low : (s / (100 * (H323 : ℝ))) * 18 / 2 ≤ (9 / 100 : ℝ) * log2 low := by
      have : s / (H323 : ℝ) ≤ log2 low := (div_le_iff₀ hH_pos).mpr (by linarith only [hs_le])
      have hdiv : (s / (100 * (H323 : ℝ))) * 18 / 2 = (9 / 100 : ℝ) * (s / (H323 : ℝ)) := by ring
      linarith only [this, hdiv]
    linarith only [hC2_ub, hdiff, hle_low]
  have hR2_strict : R_b table323 2 D323 / 2 < R_b table323 1 D323 := by
    let sn : ℝ := (H323 : ℝ) * log2 low
    let sp : ℝ := (H323 : ℝ) * log2 high
    have hsn_pos : 0 < sn := mul_pos hH_pos (by
      unfold log2; exact div_pos (Real.log_pos (by norm_num [low])) log_two_pos)
    have hsn_le_sp : sn ≤ sp := mul_le_mul_of_nonneg_left
      (log2_le_log2 (by norm_num [low]) (by norm_num [low, high])) hH_pos.le
    let f2 : ℝ → ℝ := fun s => (C_b table323 2 s - s * 2 * (D323 : ℝ)) / 2
    have hf2_cont : ContinuousOn f2 (Set.Icc sn sp) := table323_f2_cont hsn_pos hD0
    obtain ⟨sStar, hsStar_mem, hsStar_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hsn_le_sp) hf2_cont
    let tStar : ℝ := (2 : ℝ) ^ (sStar / (H323 : ℝ))
    have htStar_lo : low ≤ tStar := by
      have hle : log2 low ≤ sStar / (H323 : ℝ) := (le_div_iff₀ hH_pos).mpr (by
        dsimp [sn] at hsStar_mem; linarith only [hsStar_mem.1])
      calc low = (2 : ℝ) ^ log2 low := (two_rpow_log2_eq (by norm_num [low])).symm
        _ ≤ tStar := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    have htStar_hi : tStar ≤ high := by
      have hle : sStar / (H323 : ℝ) ≤ log2 high := (div_le_iff₀ hH_pos).mpr (by
        dsimp [sp] at hsStar_mem; linarith only [hsStar_mem.2])
      calc tStar ≤ (2 : ℝ) ^ log2 high := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
        _ = high := two_rpow_log2_eq (by norm_num [high])
    have hsStar_eq : (H323 : ℝ) * log2 tStar = sStar := by
      dsimp [tStar]; rw [log2_two_rpow]; field_simp [hH_pos.ne']
    have hV2_star := hV2_int tStar htStar_lo htStar_hi
    rw [hsStar_eq] at hV2_star
    have hsStar_nn : 0 ≤ sStar := le_trans hsn_pos.le hsStar_mem.1
    have hf2_lt_1 : f2 sStar < C_b table323 1 sStar - sStar * ((1 : ℕ+) : ℕ) * (D323 : ℝ) := by
      have hlog : log2 (V_b table323 1 sStar ^ 2) < log2 (V_b table323 2 sStar) := by
        unfold log2
        exact div_lt_div_of_pos_right (Real.log_lt_log (pow_pos (V_b_pos table323 1 hsStar_nn) 2)
          hV2_star) log_two_pos
      rw [log2_pow_eq (V_b_pos table323 1 hsStar_nn) 2, Nat.cast_two] at hlog
      have h1_coe : (((1 : ℕ+) : ℕ) : ℝ) = 1 := by exact_mod_cast (by decide : ((1 : ℕ+) : ℕ) = 1)
      rw [h1_coe, mul_one]; dsimp [f2]; unfold C_b; linarith only [hlog]
    have hf2_lt_R1 : f2 sStar < R_b table323 1 D323 :=
      lt_of_lt_of_le hf2_lt_1 (le_csSup (R_b_set_bddAbove table323 1 hD0) ⟨sStar, hsStar_nn, rfl⟩)
    let M : ℝ := max ((9 / 100 : ℝ) * log2 low) (f2 sStar)
    have hM_lt : M < R_b table323 1 D323 := max_lt hR1_gt hf2_lt_R1
    have h2_coe : (((2 : ℕ+) : ℕ) : ℝ) = 2 := by exact_mod_cast (by decide : ((2 : ℕ+) : ℕ) = 2)
    have hR2_le_M : R_b table323 2 D323 / 2 ≤ M := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      refine csSup_le (R_b_set_nonempty table323 2 D323) ?_
      rintro _ ⟨s, hs, rfl⟩
      have hf2_le_M : f2 s ≤ M := by
        by_cases h1 : s ≤ sn
        · exact le_trans (hobj2_lo hs h1) (le_max_left _ _)
        · push Not at h1
          by_cases h2 : sp ≤ s
          · have h0 : f2 s ≤ 0 := by
              have := hobj2_le_zero h2; rw [h2_coe] at this; dsimp [f2]; linarith only [this]
            have hlow_pos : 0 ≤ (9 / 100 : ℝ) * log2 low := by
              have := log2_nonneg (by norm_num [low] : (1 : ℝ) ≤ low); positivity
            exact le_trans h0 (le_trans hlow_pos (le_max_left _ _))
          · push Not at h2
            exact le_trans (hsStar_max ⟨h1.le, h2.le⟩) (le_max_right _ _)
      erw [h2_coe]
      dsimp only [f2] at hf2_le_M
      linarith only [hf2_le_M]
    exact lt_of_le_of_lt hR2_le_M hM_lt
  exact ⟨hneg_100, hV2_int, hRJ_le, hR2_strict, hR1_eq_RC⟩

/-- Question-deletion subtable of `table323` keeping only question `q0 : Fin 2` (§11.5). -/
def dropQuestion323 (q0 : Fin 2) : LossTable where
  X := 3
  Q := 1
  A := 3
  hX := by decide
  hQ := by decide
  hA := by decide
  c x _ a := table323.c x q0 a
  h_bounds x _ a := table323.h_bounds x q0 a
  h_row_min x _ := table323.h_row_min x q0

/-- Input-deletion subtable of `table323` dropping input `k : Fin 3` (§11.5). -/
def dropInput323 (k : Fin 3) : LossTable where
  X := 2
  Q := 2
  A := 3
  hX := by decide
  hQ := by decide
  hA := by decide
  c x q a :=
    let orig : Fin 3 := if x.1 < k.1 then ⟨x.1, by omega⟩ else ⟨x.1 + 1, by omega⟩
    table323.c orig q a
  h_bounds x q a := table323.h_bounds _ q a
  h_row_min x q :=
    table323.h_row_min
      (if x.1 < k.1 then (⟨x.1, by omega⟩ : Fin 3) else (⟨x.1 + 1, by omega⟩ : Fin 3)) q

/-- One-price control table replacing every positive entry of `table323` by `H323` (§11.5). -/
def table323OnePrice : LossTable where
  X := 3
  Q := 2
  A := 3
  hX := by decide
  hQ := by decide
  hA := by decide
  c x q a := if rawLoss323 x.1 q.1 a.1 = 0 then 0 else 1
  h_bounds x q a := by by_cases h : rawLoss323 x.1 q.1 a.1 = 0 <;> simp [h]
  h_row_min x q := by
    obtain ⟨a, ha⟩ := table323.h_row_min x q
    refine ⟨a, ?_⟩
    have hraw0 : rawLoss323 x.1 q.1 a.1 = 0 := by
      have hH_pos : (0 : ℚ) < H323 := by norm_num [H323]
      have ha' : (rawLoss323 x.1 q.1 a.1 : ℚ) / H323 = 0 := ha
      rw [div_eq_zero_iff] at ha'
      rcases ha' with h | h
      · exact_mod_cast h
      · exfalso; linarith
    simp [hraw0]

private def numDrop01 : ℕ := 21216918452784531197997574630741778981486390413003675922767
private def denDrop01 : ℕ := 21237604074697045787633631048499200000000000000000000000000
private def numDrop02 : ℕ := 105764433675633305368325487378774377485660198036003
private def denDrop02 : ℕ := 105870092380197403754496000000000000000000000000000

private lemma dropInput323_0_pow1 :
    powUp (natDivUp numDrop01 denDrop01) 100 * 1001 ^ 91 < fpBase * 1000 ^ 91 := by decide

private lemma dropInput323_0_pow2 :
    powUp (natDivUp numDrop02 denDrop02) 100 * 1001 ^ 91 < fpBase * 1000 ^ 91 := by decide

/-- Deletion minimality and 1-price positive-rate control for `table323` (§11.5):
all proper question- and input-deletion subtables are additive (with `x = 0` deletion having
strictly positive rate), and the 1-price replacement has additive rate `F_t 3 D323 > 0`. -/
theorem table323_minimality_and_control :
    let hD0 : 0 ≤ D323 := by norm_num [D323, d323, H323]
    let _hD_pos : 0 < D323 := by norm_num [D323, d323, H323]
    let _hD1 : D323 ≤ 1 := by norm_num [D323, d323, H323]
    (∀ q0 : Fin 2, R_J (dropQuestion323 q0) D323 hD0 = R_C (dropQuestion323 q0) D323 hD0 ∧
      R_C (dropQuestion323 q0) D323 hD0 = R_L (dropQuestion323 q0) D323 hD0) ∧
    (∀ k : Fin 3, R_J (dropInput323 k) D323 hD0 = R_C (dropInput323 k) D323 hD0 ∧
      R_C (dropInput323 k) D323 hD0 = R_L (dropInput323 k) D323 hD0) ∧
    0 < R_J (dropInput323 0) D323 hD0 ∧
    R_L (dropInput323 1) D323 hD0 = 0 ∧
    R_L (dropInput323 2) D323 hD0 = 0 ∧
    (R_J table323OnePrice D323 hD0 = R_C table323OnePrice D323 hD0 ∧
      R_C table323OnePrice D323 hD0 = F_t 3 (D323 : ℝ) ∧
      0 < R_J table323OnePrice D323 hD0) := by
  intro hD0 hD_pos hD1
  classical
  have hq_add : ∀ q0 : Fin 2,
      R_J (dropQuestion323 q0) D323 hD0 = R_C (dropQuestion323 q0) D323 hD0 ∧
      R_C (dropQuestion323 q0) D323 hD0 = R_L (dropQuestion323 q0) D323 hD0 := fun q0 =>
    single_question_additive (dropQuestion323 q0) rfl D323 hD0
  have hk0_add : R_J (dropInput323 0) D323 hD0 = R_C (dropInput323 0) D323 hD0 ∧
      R_C (dropInput323 0) D323 hD0 = R_L (dropInput323 0) D323 hD0 := by
    refine essential_single_question_additive (dropInput323 0) ⟨1, by decide⟩ (fun q hq => ?_)
      D323 hD_pos hD1
    fin_cases q
    · refine ⟨⟨0, by decide⟩, fun x => ?_⟩
      fin_cases x <;> simp [dropInput323, table323, rawLoss323]
    · exact False.elim (hq rfl)
  have hk0_pos : 0 < R_J (dropInput323 0) D323 hD0 := by
    have hH_pos : (0 : ℝ) < H323 := Nat.cast_pos.mpr (by unfold H323; positivity)
    let t_test : ℝ := 1001 / 1000
    let z : ℝ := 1000 / 1001
    have hz_eq : t_test⁻¹ = z := by norm_num [t_test, z]
    have hz_pos : 0 < z := by norm_num [z]
    have hz_lt1 : z < 1 := by norm_num [z]
    let s : ℝ := (H323 : ℝ) * log2 t_test
    have hs_nn : 0 ≤ s := mul_nonneg hH_pos.le (log2_nonneg (by norm_num [t_test]))
    let P0 : Word (dropInput323 0).X 1 → ℝ := fun u => if (u 0).1 = 0 then 1 / 3 else 2 / 3
    have hP0 : IsProbDist P0 := ⟨fun u => by dsimp [P0]; split_ifs <;> norm_num, by
      let e1 : Word (dropInput323 0).X 1 ≃ Fin (dropInput323 0).X :=
        { toFun := fun u => u 0
          invFun := fun x _ => x
          left_inv := fun u => funext (fun i => (congrArg u (Subsingleton.elim i 0)).symm)
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e1.symm, ch03_sum_fin2 (rfl : (dropInput323 0).X = 2)]
      norm_num [P0, e1]⟩
    have hM : ∃ M : ℝ, 0 < M ∧ M ^ 100 * t_test ^ 991 < 1 ∧
        ∀ l : Word (dropInput323 0).X 1 → ℝ, IsUpperVector (dropInput323 0) 1 l →
          ∑ x : Word (dropInput323 0).X 1, P0 x * (2 : ℝ) ^ (-s * l x) ≤ M := by
      let M : ℝ := max (1 / 3 + 2 / 3 * z ^ 15 + 1 / (2 : ℝ) ^ 45)
        (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9 + 1 / (2 : ℝ) ^ 45)
      refine ⟨M, by positivity, ?_, fun l hl => ?_⟩
      · have hchk1 : (1 / 3 + 2 / 3 * z ^ 15 + 1 / (2 : ℝ) ^ 45) ^ 100 * t_test ^ 991 < 1 := by
          let r : ℚ := (1 / 3 + 2 / 3 * (1000 / 1001) ^ 15 + 1 / 2 ^ 45) * (1001 / 1000) ^ 9
          have hr_eq : r = (numDrop01 : ℚ) / (denDrop01 : ℚ) := by
            dsimp [r, numDrop01, denDrop01]; norm_num
          have hup := powUp_nat_spec (a := numDrop01) (b := denDrop01) (by decide) 100
          rw [← hr_eq] at hup
          have hnat : ((powUp (natDivUp numDrop01 denDrop01) 100 : ℚ) * 1001 ^ 91 <
              fpBase * 1000 ^ 91) := by
            exact_mod_cast dropInput323_0_pow1
          have hchk :
              ((powUp (natDivUp numDrop01 denDrop01) 100 : ℚ) / fpBase) *
                (1001 / 1000) ^ 91 < 1 := by
            have hfp : (0 : ℚ) < fpBase := Nat.cast_pos.mpr fpBase_pos
            rw [div_pow, div_mul_div_comm, div_lt_one (by positivity)]; linarith
          have hR : (r : ℝ) ^ 100 * ((1001 / 1000 : ℚ) : ℝ) ^ 91 < 1 := by
            exact_mod_cast lt_of_le_of_lt (mul_le_mul_of_nonneg_right hup (by positivity)) hchk
          have heq : (r : ℝ) ^ 100 * ((1001 / 1000 : ℚ) : ℝ) ^ 91 =
              (1 / 3 + 2 / 3 * z ^ 15 + 1 / (2 : ℝ) ^ 45) ^ 100 * t_test ^ 991 := by
            have ht_cast : ((1001 / 1000 : ℚ) : ℝ) = t_test := by norm_num [t_test]
            rw [ht_cast]; dsimp [r, z, t_test]; push_cast
            rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, show 9 * 100 + 91 = 991 by decide]
          rwa [heq] at hR
        have hchk2 : (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9 + 1 / (2 : ℝ) ^ 45) ^ 100 * t_test ^ 991 < 1 :=
          by
          let r : ℚ := (1 / 3 * (1000 / 1001) ^ 12 + 2 / 3 * (1000 / 1001) ^ 9 + 1 / 2 ^ 45) *
            (1001 / 1000) ^ 9
          have hr_eq : r = (numDrop02 : ℚ) / (denDrop02 : ℚ) := by
            dsimp [r, numDrop02, denDrop02]; norm_num
          have hup := powUp_nat_spec (a := numDrop02) (b := denDrop02) (by decide) 100
          rw [← hr_eq] at hup
          have hnat : ((powUp (natDivUp numDrop02 denDrop02) 100 : ℚ) * 1001 ^ 91 <
              fpBase * 1000 ^ 91) := by
            exact_mod_cast dropInput323_0_pow2
          have hchk :
              ((powUp (natDivUp numDrop02 denDrop02) 100 : ℚ) / fpBase) *
                (1001 / 1000) ^ 91 < 1 := by
            have hfp : (0 : ℚ) < fpBase := Nat.cast_pos.mpr fpBase_pos
            rw [div_pow, div_mul_div_comm, div_lt_one (by positivity)]; linarith
          have hR : (r : ℝ) ^ 100 * ((1001 / 1000 : ℚ) : ℝ) ^ 91 < 1 := by
            exact_mod_cast lt_of_le_of_lt (mul_le_mul_of_nonneg_right hup (by positivity)) hchk
          have heq : (r : ℝ) ^ 100 * ((1001 / 1000 : ℚ) : ℝ) ^ 91 =
              (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9 + 1 / (2 : ℝ) ^ 45) ^ 100 * t_test ^ 991 := by
            have ht_cast : ((1001 / 1000 : ℚ) : ℝ) = t_test := by norm_num [t_test]
            rw [ht_cast]; dsimp [r, z, t_test]; push_cast
            rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, show 9 * 100 + 91 = 991 by decide]
          rwa [heq] at hR
        rcases max_choice (1 / 3 + 2 / 3 * z ^ 15 + 1 / (2 : ℝ) ^ 45)
            (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9 + 1 / (2 : ℝ) ^ 45) with hm | hm
        · dsimp [M]; rw [hm]; exact hchk1
        · dsimp [M]; rw [hm]; exact hchk2
      · let e1 : Word (dropInput323 0).X 1 ≃ Fin (dropInput323 0).X :=
          { toFun := fun u => u 0, invFun := fun x _ => x,
            left_inv := fun u => by
              have : Subsingleton (Fin (1 : ℕ+).1) := by erw [pnat_one_val]; infer_instance
              ext i; rw [Subsingleton.elim i _],
            right_inv := fun _ => rfl }
        let lr : Fin (dropInput323 0).X → ℝ := fun x => (H323 : ℝ) * l (fun _ => x)
        have hlr_nn : ∀ x, 0 ≤ lr x := fun x => mul_nonneg hH_pos.le (hl.1 _)
        have hpow_z : ∀ x : ℝ, (2 : ℝ) ^ (-s * (x / H323)) = z ^ x := fun x => by
          have heq : -s * (x / H323) = log2 t_test * (-x) := by
            dsimp [s]; field_simp [hH_pos.ne']
          rw [heq, Real.rpow_mul (by norm_num), two_rpow_log2_eq (by norm_num [t_test]),
            Real.rpow_neg (by norm_num [t_test]), ← Real.inv_rpow (by norm_num [t_test]), hz_eq]
        have hsum_rew : ∑ x : Word (dropInput323 0).X 1, P0 x * (2 : ℝ) ^ (-s * l x) =
            1 / 3 * z ^ (lr ⟨0, by decide⟩) + 2 / 3 * z ^ (lr ⟨1, by decide⟩) := by
          erw [← Equiv.sum_comp e1.symm, ch03_sum_fin2 (rfl : (dropInput323 0).X = 2)]
          have h0 : l (e1.symm ⟨0, by decide⟩) = lr ⟨0, by decide⟩ / H323 := by
            dsimp [lr, e1]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
          have h1 : l (e1.symm ⟨1, by decide⟩) = lr ⟨1, by decide⟩ / H323 := by
            dsimp [lr, e1]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
          simp only [P0, e1]
          rw [h0, h1, hpow_z, hpow_z]; norm_num
        rw [hsum_rew]
        by_cases h200 : 200 < lr ⟨0, by decide⟩
        · have hz200 : z ^ (lr ⟨0, by decide⟩) ≤ z ^ 200 := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le
              (by rw [Nat.cast_ofNat]; linarith)
          have hz1_le1 : z ^ (lr ⟨1, by decide⟩) ≤ 1 :=
            Real.rpow_le_one hz_pos.le hz_lt1.le (hlr_nn ⟨1, by decide⟩)
          have hnum_le : 1 / 3 * z ^ 200 + 2 / 3 ≤ M := by
            have h1 : (1 / 3 * z ^ 200 + 2 / 3 : ℝ) ≤ 1 / 3 * z ^ 12 + 2 / 3 * z ^ 9 := by
              norm_num [z]
            exact le_trans h1 (le_trans (by linarith [(by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 45)])
              (le_max_right _ _))
          calc 1 / 3 * z ^ (lr ⟨0, by decide⟩) + 2 / 3 * z ^ (lr ⟨1, by decide⟩)
              ≤ 1 / 3 * z ^ 200 + 2 / 3 * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hz200 (by norm_num))
                  (mul_le_mul_of_nonneg_left hz1_le1 (by norm_num))
            _ ≤ M := by linarith only [hnum_le]
        · push Not at h200
          have hl1 := (isUpperVector_one_iff (dropInput323 0) (fun x => l (fun _ => x))).mp (by
            have : Subsingleton (Fin (1 : ℕ+).1) := by erw [pnat_one_val]; infer_instance
            convert hl using 1
            ext u; congr 1; ext r
            exact congrArg Fin.val (congrArg u (Subsingleton.elim _ r)))
          have h9H : (9 : ℝ) ≤ H323 := by norm_num [H323]
          have h9H_nn : (0 : ℝ) ≤ 9 / (H323 : ℝ) := by positivity
          have hg1 : 9 - 1881 / (H323 : ℝ) ≤ lr ⟨1, by decide⟩ := by
            let pW : Fin 2 → ℝ := fun x => if x.1 = 0 then 9 / (H323 : ℝ) else 1 - 9 / (H323 : ℝ)
            have hpW : IsProbDist pW := ⟨fun x => by fin_cases x <;> dsimp [pW] <;>
              [positivity; (rw [sub_nonneg]; exact div_le_one_of_le₀ h9H (by positivity))],
              by rw [Fin.sum_univ_two]; simp [pW]⟩
            have hq1 : (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
                h_q (dropInput323 0) pW ⟨1, by decide⟩ := by
              refine Finset.le_inf' (fin_univ_nonempty (dropInput323 0).hA) _ (fun a _ => ?_)
              rw [ch03_sum_fin2 (rfl : (dropInput323 0).X = 2)]
              fin_cases a
              · suffices (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤ (1 - 9 / (H323 : ℝ)) * (15 / H323) by
                  simpa [pW, dropInput323, table323, rawLoss323] using this
                field_simp [hH_pos.ne']; linarith only [h9H]
              · suffices (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
                    9 / (H323 : ℝ) * (12 / H323) + (1 - 9 / (H323 : ℝ)) * (9 / H323) by
                  simpa [pW, dropInput323, table323, rawLoss323] using this
                field_simp [hH_pos.ne']; linarith only []
              · suffices (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
                    9 / (H323 : ℝ) * ((H323 : ℝ) / H323) by
                  simpa [pW, dropInput323, table323, rawLoss323] using this
                field_simp [hH_pos.ne']; linarith only []
            have hle := le_trans hq1 (le_trans (Finset.le_sup' (fun q => h_q (dropInput323 0) pW q)
              (Finset.mem_univ (⟨1, by decide⟩ : Fin (dropInput323 0).Q))) (hl1.2 pW hpW))
            have hle_sum : (9 * (1 - 9 / (H323 : ℝ))) / H323 ≤
                9 / (H323 : ℝ) * l (fun _ => (⟨0, by decide⟩ : Fin (dropInput323 0).X)) +
                  (1 - 9 / (H323 : ℝ)) *
                    l (fun _ => (⟨1, by decide⟩ : Fin (dropInput323 0).X)) := by
              rw [ch03_sum_fin2 (rfl : (dropInput323 0).X = 2)] at hle; simpa [pW] using hle
            have hl0_eq :
                l (fun _ => (⟨0, by decide⟩ : Fin (dropInput323 0).X)) =
                  lr ⟨0, by decide⟩ / (H323 : ℝ) := by
              dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
            have hl1_eq :
                l (fun _ => (⟨1, by decide⟩ : Fin (dropInput323 0).X)) =
                  lr ⟨1, by decide⟩ / (H323 : ℝ) := by
              dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
            erw [hl0_eq, hl1_eq] at hle_sum
            have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
            have hmul : (9 / (H323 : ℝ)) * lr ⟨0, by decide⟩ +
                (1 - 9 / (H323 : ℝ)) * lr ⟨1, by decide⟩ ≥ 9 * (1 - 9 / (H323 : ℝ)) := by
              field_simp [hH_pos.ne'] at hle' ⊢; linarith only [hle']
            have h1 : (9 / (H323 : ℝ)) * lr ⟨0, by decide⟩ ≤ (9 / (H323 : ℝ)) * 200 :=
              mul_le_mul_of_nonneg_left h200 h9H_nn
            have h2 : (1 - 9 / (H323 : ℝ)) * lr ⟨1, by decide⟩ ≤ lr ⟨1, by decide⟩ := by
              nlinarith only [h9H_nn, hlr_nn ⟨1, by decide⟩]
            have hconst : 9 * (1 - 9 / (H323 : ℝ)) - (9 / (H323 : ℝ)) * 200 =
                9 - 1881 / (H323 : ℝ) := by ring
            linarith only [hmul, h1, h2, hconst]
          have hedge : 30 ≤ lr ⟨0, by decide⟩ + 2 * lr ⟨1, by decide⟩ := by
            let pW : Fin 2 → ℝ := fun x => if x.1 = 0 then 1 / 3 else 2 / 3
            have hpW : IsProbDist pW := ⟨fun x => by fin_cases x <;> norm_num [pW],
              by rw [Fin.sum_univ_two]; norm_num [pW]⟩
            have hq1 : (10 : ℝ) / H323 ≤ h_q (dropInput323 0) pW ⟨1, by decide⟩ := by
              refine Finset.le_inf' (fin_univ_nonempty (dropInput323 0).hA) _ (fun a _ => ?_)
              rw [ch03_sum_fin2 (rfl : (dropInput323 0).X = 2)]
              fin_cases a
              · suffices (10 : ℝ) / H323 ≤ 2 / 3 * (15 / H323) by
                  simpa [pW, dropInput323, table323, rawLoss323] using this
                exact le_of_eq (by ring)
              · suffices (10 : ℝ) / H323 ≤ 1 / 3 * (12 / H323) + 2 / 3 * (9 / H323) by
                  simpa [pW, dropInput323, table323, rawLoss323] using this
                exact le_of_eq (by ring)
              · suffices (10 : ℝ) / H323 ≤ 1 / 3 * ((H323 : ℝ) / H323) by
                  simpa [pW, dropInput323, table323, rawLoss323] using this
                have h30H : (30 : ℝ) ≤ H323 := by norm_num [H323]
                field_simp [hH_pos.ne']; linarith only [h30H]
            have hle := le_trans hq1 (le_trans (Finset.le_sup' (fun q => h_q (dropInput323 0) pW q)
              (Finset.mem_univ (⟨1, by decide⟩ : Fin (dropInput323 0).Q))) (hl1.2 pW hpW))
            have hle_sum : (10 : ℝ) / H323 ≤
                1 / 3 * l (fun _ => (⟨0, by decide⟩ : Fin (dropInput323 0).X)) +
                  2 / 3 * l (fun _ => (⟨1, by decide⟩ : Fin (dropInput323 0).X)) := by
              rw [ch03_sum_fin2 (rfl : (dropInput323 0).X = 2)] at hle; simpa [pW] using hle
            have hl0_eq :
                l (fun _ => (⟨0, by decide⟩ : Fin (dropInput323 0).X)) =
                  lr ⟨0, by decide⟩ / (H323 : ℝ) := by
              dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
            have hl1_eq :
                l (fun _ => (⟨1, by decide⟩ : Fin (dropInput323 0).X)) =
                  lr ⟨1, by decide⟩ / (H323 : ℝ) := by
              dsimp [lr]; exact (mul_div_cancel_left₀ _ hH_pos.ne').symm
            erw [hl0_eq, hl1_eq] at hle_sum
            have hle' := mul_le_mul_of_nonneg_right hle_sum hH_pos.le
            field_simp [hH_pos.ne'] at hle'
            linarith only [hle']
          let lr1' : ℝ := max (lr ⟨1, by decide⟩) 9
          have hdiff : lr1' - lr ⟨1, by decide⟩ ≤ 1881 / (H323 : ℝ) := by
            dsimp [lr1']; rw [sub_le_iff_le_add]
            exact max_le (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1881) hH_pos.le])
              (by linarith)
          have hlog_step : z ^ (lr ⟨1, by decide⟩) - z ^ lr1' ≤ 1 / (2 : ℝ) ^ 45 := by
            have hle_exp : z ^ (lr ⟨1, by decide⟩) - z ^ lr1' =
                z ^ (lr ⟨1, by decide⟩) * (1 - z ^ (lr1' - lr ⟨1, by decide⟩)) := by
              rw [mul_sub, mul_one, ← Real.rpow_add hz_pos, add_sub_cancel]
            have h1exp : 1 - z ^ (lr1' - lr ⟨1, by decide⟩) ≤
                (lr1' - lr ⟨1, by decide⟩) * Real.log t_test := by
              have heq : z ^ (lr1' - lr ⟨1, by decide⟩) =
                  Real.exp (-((lr1' - lr ⟨1, by decide⟩) * Real.log t_test)) := by
                rw [Real.rpow_def_of_pos hz_pos]; congr 1; rw [← hz_eq, Real.log_inv]; ring
              rw [heq]
              linarith [Real.add_one_le_exp (-((lr1' - lr ⟨1, by decide⟩) * Real.log t_test))]
            have hlogt : Real.log t_test ≤ 1 / 1000 := by
              have hlt := Real.log_le_sub_one_of_pos (by norm_num [t_test] : 0 < t_test)
              dsimp only [t_test] at hlt
              linarith only [hlt]
            have h1881 : (1881 / (H323 : ℝ)) * (1 / 1000) ≤ 1 / (2 : ℝ) ^ 45 := by
              have hdiv_le : (1881 / (H323 : ℝ)) * (1 / 1000) ≤ 90 / (H323 : ℝ) := by
                have heq' : (1881 / (H323 : ℝ)) * (1 / 1000) = (1881 / 1000 : ℝ) / (H323 : ℝ) := by
                  ring
                rw [heq']
                exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
              have : (90 : ℝ) / (H323 : ℝ) < 1 / (2 : ℝ) ^ 45 := by
                have hq : (90 * 2 ^ 45 : ℝ) < H323 := by exact_mod_cast h90_lt_2_neg45
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
              linarith
            have hz1 : z ^ (lr ⟨1, by decide⟩) ≤ 1 :=
              Real.rpow_le_one hz_pos.le hz_lt1.le (hlr_nn ⟨1, by decide⟩)
            have hdiff_nn : 0 ≤ lr1' - lr ⟨1, by decide⟩ := sub_nonneg.mpr (le_max_left _ _)
            calc z ^ (lr ⟨1, by decide⟩) - z ^ lr1' ≤
                  1 * ((lr1' - lr ⟨1, by decide⟩) * Real.log t_test) := by
                  rw [hle_exp]
                  exact mul_le_mul hz1 h1exp
                    (sub_nonneg.mpr (Real.rpow_le_one hz_pos.le hz_lt1.le hdiff_nn)) zero_le_one
              _ ≤ (1881 / (H323 : ℝ)) * (1 / 1000) := by
                  rw [one_mul]
                  exact mul_le_mul hdiff hlogt (Real.log_nonneg (by norm_num [t_test]))
                    (by positivity)
              _ ≤ 1 / (2 : ℝ) ^ 45 := h1881
          have hedge' : 30 ≤ lr ⟨0, by decide⟩ + 2 * lr1' := by
            linarith [le_max_left (lr ⟨1, by decide⟩) 9]
          have hlr1'_ge9 : 9 ≤ lr1' := le_max_right _ _
          have hconv := rpow_base_convexOn hz_pos
          have hmain_ub : 1 / 3 * z ^ (lr ⟨0, by decide⟩) + 2 / 3 * z ^ lr1' ≤
              max (1 / 3 + 2 / 3 * z ^ 15) (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9) := by
            by_cases h15 : 15 ≤ lr1'
            · refine le_trans ?_ (le_max_left _ _)
              have h0 : z ^ (lr ⟨0, by decide⟩) ≤ 1 :=
                Real.rpow_le_one hz_pos.le hz_lt1.le (hlr_nn ⟨0, by decide⟩)
              have h1 : z ^ lr1' ≤ z ^ 15 := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le
                  (by rw [Nat.cast_ofNat]; exact h15)
              calc 1 / 3 * z ^ (lr ⟨0, by decide⟩) + 2 / 3 * z ^ lr1'
                  ≤ 1 / 3 * 1 + 2 / 3 * z ^ 15 :=
                    add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num))
                      (mul_le_mul_of_nonneg_left h1 (by norm_num))
                _ = 1 / 3 + 2 / 3 * z ^ 15 := by ring
            · push Not at h15
              let lam : ℝ := (15 - lr1') / 6
              have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
              have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
              have h0_ge : (1 - lam) * 0 + lam * 12 ≤ lr ⟨0, by decide⟩ := by
                dsimp [lam]; linarith
              have h1_eq : (1 - lam) * 15 + lam * 9 = lr1' := by dsimp [lam]; ring
              have hz0 := le_trans (Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le h0_ge) (by
                have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ 12) (sub_nonneg.mpr hlam1)
                  hlam0 (by ring)
                simp only [smul_eq_mul, Real.rpow_zero, mul_one] at h; exact h)
              have hz1 := by
                have h := hconv.2 (Set.mem_univ (15 : ℝ)) (Set.mem_univ 9) (sub_nonneg.mpr hlam1)
                  hlam0 (by ring)
                simp only [smul_eq_mul] at h; rw [h1_eq] at h; exact h
              have h1 : 1 / 3 * z ^ (lr ⟨0, by decide⟩) + 2 / 3 * z ^ lr1' ≤
                  (1 - lam) * (1 / 3 + 2 / 3 * z ^ 15) + lam * (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9) :=
                    by
                have hrw1 : z ^ (15 : ℝ) = z ^ (15 : ℕ) := Real.rpow_natCast z 15
                have hrw2 : z ^ (12 : ℝ) = z ^ (12 : ℕ) := Real.rpow_natCast z 12
                have hrw3 : z ^ (9 : ℝ) = z ^ (9 : ℕ) := Real.rpow_natCast z 9
                rw [hrw2] at hz0
                rw [hrw1, hrw3] at hz1
                calc 1 / 3 * z ^ (lr ⟨0, by decide⟩) + 2 / 3 * z ^ lr1'
                    ≤ 1 / 3 * (1 - lam + lam * z ^ 12) +
                        2 / 3 * ((1 - lam) * z ^ 15 + lam * z ^ 9) :=
                      add_le_add (mul_le_mul_of_nonneg_left hz0 (by norm_num))
                        (mul_le_mul_of_nonneg_left hz1 (by norm_num))
                  _ = (1 - lam) * (1 / 3 + 2 / 3 * z ^ 15) +
                        lam * (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9) := by ring
              have h2 : (1 - lam) * (1 / 3 + 2 / 3 * z ^ 15) +
                  lam * (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9) ≤
                  max (1 / 3 + 2 / 3 * z ^ 15) (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9) := by
                have hL : 1 / 3 + 2 / 3 * z ^ 15 ≤
                    max (1 / 3 + 2 / 3 * z ^ 15) (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9) := le_max_left _ _
                have hR : 1 / 3 * z ^ 12 + 2 / 3 * z ^ 9 ≤
                    max (1 / 3 + 2 / 3 * z ^ 15) (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9) :=
                      le_max_right _ _
                nlinarith [hlam0, hlam1]
              exact le_trans h1 h2
          calc 1 / 3 * z ^ (lr ⟨0, by decide⟩) + 2 / 3 * z ^ (lr ⟨1, by decide⟩)
              ≤ 1 / 3 * z ^ (lr ⟨0, by decide⟩) + 2 / 3 * z ^ lr1' + 1 / (2 : ℝ) ^ 45 := by
                linarith
            _ ≤ max (1 / 3 + 2 / 3 * z ^ 15) (1 / 3 * z ^ 12 + 2 / 3 * z ^ 9) + 1 / (2 : ℝ) ^ 45 :=
              by
                linarith
            _ = M := by dsimp [M]; rw [max_add_add_right]
    obtain ⟨M, hM_pos, hM_lt1, hM_bound⟩ := hM
    have hRC_pos : 0 < R_C (dropInput323 0) D323 hD0 := by
      have hlog_neg : log2 (M ^ 100 * t_test ^ 991) < 0 := by
        unfold log2
        exact div_neg_of_neg_of_pos (Real.log_neg (by positivity) hM_lt1) log_two_pos
      rw [log2_mul_add (pow_pos hM_pos 100) (by norm_num [t_test]), log2_pow_eq hM_pos 100,
        log2_pow_eq (by norm_num [t_test]) 991] at hlog_neg
      simp only [Nat.cast_ofNat] at hlog_neg
      have hgap_pos : 0 < -log2 M - (991 / 100 : ℝ) * log2 t_test := by linarith
      refine lt_of_lt_of_le hgap_pos (le_ciInf (fun n => ?_))
      let P0_fin : Fin (dropInput323 0).X → ℝ := fun x => P0 (fun _ => x)
      have hP0_fin : IsProbDist P0_fin := ⟨fun x => hP0.1 (fun _ => x), by
        rw [ch03_sum_fin2 (rfl : (dropInput323 0).X = 2)]; norm_num [P0_fin, P0]⟩
      have hM_fin : ∀ l1 : Fin (dropInput323 0).X → ℝ,
          IsUpperVector (dropInput323 0) 1 (fun u : Word (dropInput323 0).X 1 => l1 (u 0)) →
          ∑ x : Fin (dropInput323 0).X, P0_fin x * (2 : ℝ) ^ (-s * l1 x) ≤ M := fun l1 hl1 => by
        let e1 : Word (dropInput323 0).X 1 ≃ Fin (dropInput323 0).X :=
          { toFun := fun u => u 0
            invFun := fun x _ => x
            left_inv := fun u => funext (fun i => (congrArg u (Subsingleton.elim i 0)).symm)
            right_inv := fun _ => rfl }
        have hcomp := Equiv.sum_comp e1.symm
          (fun u : Word (dropInput323 0).X 1 => P0 u * (2 : ℝ) ^ (-s * l1 (u 0)))
        calc ∑ x : Fin (dropInput323 0).X, P0_fin x * (2 : ℝ) ^ (-s * l1 x)
            = ∑ u : Word (dropInput323 0).X 1, P0 u * (2 : ℝ) ^ (-s * l1 (u 0)) := hcomp.symm
          _ ≤ M := hM_bound (fun u => l1 (u 0)) hl1
      have hkc := causal_cover_size_lower_of_exp (dropInput323 0) P0_fin hP0_fin s hs_nn M hM_pos
        hM_fin n D323 hD0
      have hlog := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hkc
      have hk_pos : (0 : ℝ) < (K_C (dropInput323 0) n D323 hD0 : ℝ) := by
        exact_mod_cast K_C_ge_one (dropInput323 0) n D323 hD0
      rw [log2_two_rpow, log2_mul_add hk_pos (pow_pos hM_pos n.1), log2_pow_eq hM_pos n.1] at hlog
      have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.mpr n.2
      rw [le_div_iff₀ hn_pos]
      have hD_eq : (D323 : ℝ) = 991 / (100 * (H323 : ℝ)) := by
        dsimp [D323, d323]; push_cast; rw [div_div]
      have hcancel : s * (n.1 : ℝ) * (D323 : ℝ) = (n.1 : ℝ) * ((991 / 100 : ℝ) * log2 t_test) := by
        rw [hD_eq]; dsimp [s]; field_simp [hH_pos.ne']
      linarith
    rwa [hk0_add.1]
  have hk1_zero : R_L (dropInput323 1) D323 hD0 = 0 := by
    have hK1 : K_L (dropInput323 1) 1 D323 hD0 = 1 := by
      apply le_antisymm _ (K_L_ge_one _ 1 D323 hD0)
      have hfeas : HasLCoverSize (dropInput323 1) 1 D323 1 := by
        refine ⟨le_rfl, fun _ => Finset.univ, fun u => ⟨0, Finset.mem_univ u⟩, fun _ => ?_⟩
        let dec : LDecoder (dropInput323 1) 1 := fun _ q =>
          if q.1 = 0 then diracSimplex (dropInput323 1).hA ⟨0, by decide⟩
          else diracSimplex (dropInput323 1).hA ⟨2, by decide⟩
        refine ⟨dec, fun u _ q => ?_⟩
        rw [ch03_sum_fin1 pnat_one_val]
        have hu : u 0 = ⟨0, by decide⟩ ∨ u 0 = ⟨1, by decide⟩ := by
          have hlt : (u 0).1 < 2 := by simpa [dropInput323] using (u 0).2
          rcases (by omega : (u 0).1 = 0 ∨ (u 0).1 = 1) with h | h <;> simp [Fin.ext_iff, h]
        have hq : q 0 = ⟨0, by decide⟩ ∨ q 0 = ⟨1, by decide⟩ := by
          have hlt : (q 0).1 < 2 := by simpa [dropInput323] using (q 0).2
          rcases (by omega : (q 0).1 = 0 ∨ (q 0).1 = 1) with h | h <;> simp [Fin.ext_iff, h]
        have hH_pos : (0 : ℝ) < H323 := Nat.cast_pos.mpr (by unfold H323; positivity)
        rcases hu with hu0 | hu1 <;> rcases hq with hq0 | hq1
        · have hlhs : ∑ a : Fin (dropInput323 1).A, (dec 0 (q 0)).probs a *
              ((dropInput323 1).c (u 0) (q 0) a : ℝ) = 9 / (H323 : ℝ) := by
            rw [ch03_sum_fin3 (rfl : (dropInput323 1).A = 3)]
            simp [dec, diracSimplex, dropInput323, table323, rawLoss323, hu0, hq0]
          rw [hlhs]; dsimp [D323, d323]; push_cast; rw [div_div]; gcongr; norm_num
        · have hlhs : ∑ a : Fin (dropInput323 1).A, (dec 0 (q 0)).probs a *
              ((dropInput323 1).c (u 0) (q 0) a : ℝ) = 0 := by
            rw [ch03_sum_fin3 (rfl : (dropInput323 1).A = 3)]
            simp [dec, diracSimplex, dropInput323, table323, rawLoss323, hu0, hq1]
          rw [hlhs]; exact Rat.cast_nonneg.mpr hD0
        · have hlhs : ∑ a : Fin (dropInput323 1).A, (dec 0 (q 0)).probs a *
              ((dropInput323 1).c (u 0) (q 0) a : ℝ) = 0 := by
            rw [ch03_sum_fin3 (rfl : (dropInput323 1).A = 3)]
            simp [dec, diracSimplex, dropInput323, table323, rawLoss323, hu1, hq0]
          rw [hlhs]; exact Rat.cast_nonneg.mpr hD0
        · have hlhs : ∑ a : Fin (dropInput323 1).A, (dec 0 (q 0)).probs a *
              ((dropInput323 1).c (u 0) (q 0) a : ℝ) = 0 := by
            rw [ch03_sum_fin3 (rfl : (dropInput323 1).A = 3)]
            simp [dec, diracSimplex, dropInput323, table323, rawLoss323, hu1, hq1]
          rw [hlhs]; exact Rat.cast_nonneg.mpr hD0
      exact Nat.find_min' (exists_exact_L_cover (dropInput323 1) 1 D323 hD0)
        ⟨Nat.one_le_pow _ _ (dropInput323 1).hX, hfeas⟩
    apply le_antisymm _ (R_L_nonneg _ D323 hD0)
    have hle := ciInf_le (⟨0, by
      rintro _ ⟨b, rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_L_ge_one (dropInput323 1) b D323 hD0))
        (Nat.cast_nonneg _)⟩ : BddBelow (Set.range fun b : ℕ+ =>
          log2 (K_L (dropInput323 1) b D323 hD0 : ℝ) / (b.1 : ℝ))) 1
    change R_L (dropInput323 1) D323 hD0 ≤ _ at hle
    rw [hK1, Nat.cast_one, log2_one, zero_div] at hle
    exact hle
  have hk2_zero : R_L (dropInput323 2) D323 hD0 = 0 := by
    have hK1 : K_L (dropInput323 2) 1 D323 hD0 = 1 := by
      apply le_antisymm _ (K_L_ge_one _ 1 D323 hD0)
      have hfeas : HasLCoverSize (dropInput323 2) 1 D323 1 := by
        refine ⟨le_rfl, fun _ => Finset.univ, fun u => ⟨0, Finset.mem_univ u⟩, fun _ => ?_⟩
        let mixW : Simplex (dropInput323 2).A (dropInput323 2).hA :=
          ⟨fun a => if a.1 = 0 then 2 / 5 else if a.1 = 1 then 3 / 5 else 0,
            fun a => by fin_cases a <;> norm_num, by
              rw [ch03_sum_fin3 (rfl : (dropInput323 2).A = 3)]; norm_num⟩
        let dec : LDecoder (dropInput323 2) 1 := fun _ q =>
          if q.1 = 0 then diracSimplex (dropInput323 2).hA ⟨0, by decide⟩ else mixW
        refine ⟨dec, fun u _ q => ?_⟩
        rw [ch03_sum_fin1 pnat_one_val]
        have hu : u 0 = ⟨0, by decide⟩ ∨ u 0 = ⟨1, by decide⟩ := by
          have hlt : (u 0).1 < 2 := by simpa [dropInput323] using (u 0).2
          rcases (by omega : (u 0).1 = 0 ∨ (u 0).1 = 1) with h | h <;> simp [Fin.ext_iff, h]
        have hq : q 0 = ⟨0, by decide⟩ ∨ q 0 = ⟨1, by decide⟩ := by
          have hlt : (q 0).1 < 2 := by simpa [dropInput323] using (q 0).2
          rcases (by omega : (q 0).1 = 0 ∨ (q 0).1 = 1) with h | h <;> simp [Fin.ext_iff, h]
        have hH_pos : (0 : ℝ) < H323 := Nat.cast_pos.mpr (by unfold H323; positivity)
        rcases hu with hu0 | hu1 <;> rcases hq with hq0 | hq1
        · have hlhs : ∑ a : Fin (dropInput323 2).A, (dec 0 (q 0)).probs a *
              ((dropInput323 2).c (u 0) (q 0) a : ℝ) = 9 / (H323 : ℝ) := by
            rw [ch03_sum_fin3 (rfl : (dropInput323 2).A = 3)]
            simp [dec, mixW, diracSimplex, dropInput323, table323, rawLoss323, hu0, hq0]
          rw [hlhs]; dsimp [D323, d323]; push_cast; rw [div_div]; gcongr; norm_num
        · have hlhs : ∑ a : Fin (dropInput323 2).A, (dec 0 (q 0)).probs a *
              ((dropInput323 2).c (u 0) (q 0) a : ℝ) = (2 / 5 : ℝ) * (18 / (H323 : ℝ)) := by
            rw [ch03_sum_fin3 (rfl : (dropInput323 2).A = 3)]
            simp [dec, mixW, diracSimplex, dropInput323, table323, rawLoss323, hu0, hq1]
          rw [hlhs, ← mul_div_assoc]; dsimp [D323, d323]; push_cast; rw [div_div]
          exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
        · have hlhs : ∑ a : Fin (dropInput323 2).A, (dec 0 (q 0)).probs a *
              ((dropInput323 2).c (u 0) (q 0) a : ℝ) = 0 := by
            rw [ch03_sum_fin3 (rfl : (dropInput323 2).A = 3)]
            simp [dec, mixW, diracSimplex, dropInput323, table323, rawLoss323, hu1, hq0]
          rw [hlhs]; exact Rat.cast_nonneg.mpr hD0
        · have hlhs : ∑ a : Fin (dropInput323 2).A, (dec 0 (q 0)).probs a *
              ((dropInput323 2).c (u 0) (q 0) a : ℝ) = (3 / 5 : ℝ) * (12 / (H323 : ℝ)) := by
            rw [ch03_sum_fin3 (rfl : (dropInput323 2).A = 3)]
            simp [dec, mixW, diracSimplex, dropInput323, table323, rawLoss323, hu1, hq1]
          rw [hlhs, ← mul_div_assoc]; dsimp [D323, d323]; push_cast; rw [div_div]
          exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le
      exact Nat.find_min' (exists_exact_L_cover (dropInput323 2) 1 D323 hD0)
        ⟨Nat.one_le_pow _ _ (dropInput323 2).hX, hfeas⟩
    apply le_antisymm _ (R_L_nonneg _ D323 hD0)
    have hle := ciInf_le (⟨0, by
      rintro _ ⟨b, rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_L_ge_one (dropInput323 2) b D323 hD0))
        (Nat.cast_nonneg _)⟩ : BddBelow (Set.range fun b : ℕ+ =>
          log2 (K_L (dropInput323 2) b D323 hD0 : ℝ) / (b.1 : ℝ))) 1
    change R_L (dropInput323 2) D323 hD0 ≤ _ at hle
    rw [hK1, Nat.cast_one, log2_one, zero_div] at hle
    exact hle
  have hk_all : ∀ k : Fin 3, R_J (dropInput323 k) D323 hD0 = R_C (dropInput323 k) D323 hD0 ∧
      R_C (dropInput323 k) D323 hD0 = R_L (dropInput323 k) D323 hD0 := by
    intro k; fin_cases k
    · exact hk0_add
    · change R_J (dropInput323 1) D323 hD0 = R_C (dropInput323 1) D323 hD0 ∧
        R_C (dropInput323 1) D323 hD0 = R_L (dropInput323 1) D323 hD0
      have h1 := R_J_nonneg (dropInput323 1) D323 hD0
      have h2 : R_J (dropInput323 1) D323 hD0 ≤ R_C (dropInput323 1) D323 hD0 :=
        ciInf_mono ⟨0, by
          rintro _ ⟨b, rfl⟩
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one _ b D323 hD0))
            (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
          (log2_le_log2 (by exact_mod_cast K_J_ge_one _ b D323 hD0)
            (by exact_mod_cast K_J_le_K_C _ b D323 hD0)) (Nat.cast_nonneg _))
      have h3 : R_C (dropInput323 1) D323 hD0 ≤ R_L (dropInput323 1) D323 hD0 :=
        ciInf_mono ⟨0, by
          rintro _ ⟨b, rfl⟩
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_C_ge_one _ b D323 hD0))
            (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
          (log2_le_log2 (by exact_mod_cast K_C_ge_one _ b D323 hD0)
            (by exact_mod_cast K_C_le_K_L _ b D323 hD0)) (Nat.cast_nonneg _))
      rw [hk1_zero] at h3
      have h4 := R_C_nonneg (dropInput323 1) D323 hD0
      exact ⟨by linarith, by linarith⟩
    · change R_J (dropInput323 2) D323 hD0 = R_C (dropInput323 2) D323 hD0 ∧
        R_C (dropInput323 2) D323 hD0 = R_L (dropInput323 2) D323 hD0
      have h1 := R_J_nonneg (dropInput323 2) D323 hD0
      have h2 : R_J (dropInput323 2) D323 hD0 ≤ R_C (dropInput323 2) D323 hD0 :=
        ciInf_mono ⟨0, by
          rintro _ ⟨b, rfl⟩
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one _ b D323 hD0))
            (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
          (log2_le_log2 (by exact_mod_cast K_J_ge_one _ b D323 hD0)
            (by exact_mod_cast K_J_le_K_C _ b D323 hD0)) (Nat.cast_nonneg _))
      have h3 : R_C (dropInput323 2) D323 hD0 ≤ R_L (dropInput323 2) D323 hD0 :=
        ciInf_mono ⟨0, by
          rintro _ ⟨b, rfl⟩
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_C_ge_one _ b D323 hD0))
            (Nat.cast_nonneg _)⟩ (fun b => div_le_div_of_nonneg_right
          (log2_le_log2 (by exact_mod_cast K_C_ge_one _ b D323 hD0)
            (by exact_mod_cast K_C_le_K_L _ b D323 hD0)) (Nat.cast_nonneg _))
      rw [hk2_zero] at h3
      have h4 := R_C_nonneg (dropInput323 2) D323 hD0
      exact ⟨by linarith, by linarith⟩
  have h1p : R_J table323OnePrice D323 hD0 = R_C table323OnePrice D323 hD0 ∧
      R_C table323OnePrice D323 hD0 = F_t 3 (D323 : ℝ) ∧
      0 < R_J table323OnePrice D323 hD0 := by
    have hedge_irrefl : ∀ i : Fin 3, decide (i ≠ i) = false := fun i => by simp
    let H_g := indepHypergraph (fun i j : Fin 3 => decide (i ≠ j)) hedge_irrefl
    have hfrac3 : fracCover H_g = 3 := by
      apply le_antisymm
      · let z : Finset (Fin 3) → ℝ := fun S =>
          if S = {0} ∨ S = {1} ∨ S = {2} then 1 else 0
        have hz : IsFracCover H_g z := by
          refine ⟨fun S => by dsimp [z]; split_ifs <;> norm_num, fun S hS => ?_, fun x => ?_⟩
          · dsimp [z]; split_ifs with hor
            · exfalso; apply hS
              rcases hor with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun a ha b hb => by simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
            · rfl
          · have hs_mem : ∀ k : Fin 3, ({k} : Finset (Fin 3)) ∈ H_g.edges := fun k =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => by
                simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
            exact le_trans (by fin_cases x <;> simp [z])
              (Finset.single_le_sum (f := fun S => if x ∈ S then z S else 0)
                (fun S _ => by dsimp [z]; split_ifs <;> norm_num) (hs_mem x))
        have hz_sum : ∑ S ∈ H_g.edges, z S = 3 := by
          have hs_mem : ∀ k : Fin 3, ({k} : Finset (Fin 3)) ∈ H_g.edges := fun k =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb => by
              simp only [Finset.mem_singleton] at ha hb; simp [ha, hb]⟩
          have hsub : ({{0}, {1}, {2}} : Finset (Finset (Fin 3))) ⊆ H_g.edges := by
            intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
            rcases hS with rfl | rfl | rfl <;> exact hs_mem _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; dsimp [z]; norm_num
          · intro S _ hSnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hSnot
            simp [z, hSnot.1, hSnot.2.1, hSnot.2.2]
        rw [← hz_sum]
        exact csInf_le ⟨0, fun v ⟨z', hz', hv⟩ => hv ▸ Finset.sum_nonneg (fun S _ => hz'.1 S)⟩
          ⟨z, hz, rfl⟩
      · let w : Fin 3 → ℝ := fun _ => 1 / 3
        have hw : IsProbDist w := ⟨fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
        have hmaxW : ∀ S ∈ H_g.edges, ∑ x ∈ S, w x ≤ 1 / 3 := by
          intro S hS
          have hS_ind := (Finset.mem_filter.mp hS).2
          have hcard : S.card ≤ 1 := by
            by_contra hgt; push Not at hgt
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
            have he := hS_ind a ha b hb; simp [hab] at he
          calc ∑ x ∈ S, w x = (S.card : ℝ) * (1 / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * (1 / 3) := by gcongr; exact_mod_cast hcard
            _ = 1 / 3 := one_mul _
        have hne : H_g.edges.Nonempty := by
          obtain ⟨F0, hF0, _⟩ := H_g.covers_all ⟨0, by decide⟩
          exact ⟨F0, hF0⟩
        obtain ⟨_, hweak⟩ := fracCover_weak_duality (by decide : 0 < 3) H_g w hw
        have hmax_le : H_g.edges.sup' hne (fun F => ∑ x ∈ F, w x) ≤ 1 / 3 :=
          Finset.sup'_le _ _ (fun F hF => hmaxW F hF)
        have hdiv_le : 1 / (1 / 3 : ℝ) ≤ fracCover H_g := by
          have hfc_nn : 0 ≤ fracCover H_g := by linarith [fracCover_ge_one (by decide : 0 < 3) H_g]
          have hmul_le : fracCover H_g * H_g.edges.sup' hne (fun F => ∑ x ∈ F, w x) ≤
              fracCover H_g * (1 / 3) :=
            mul_le_mul_of_nonneg_left hmax_le hfc_nn
          have hdiv : 1 ≤ fracCover H_g * (1 / 3) := le_trans hweak hmul_le
          linarith
        linarith
    have hspec : SinglePriceConflictSpec table323OnePrice 1 3 :=
      { edge := fun i j => decide (i ≠ j)
        hsymm := fun i j => by simp [ne_comm]
        hirrefl := hedge_irrefl
        ht_eq := hfrac3.symm
        ht_ge2 := by norm_num
        hpair := fun x₁ x₂ hx => by
          have hne : x₁ ≠ x₂ := of_decide_eq_true hx
          have hH_ne : H323 ≠ 0 := by unfold H323; positivity
          fin_cases x₁ <;> fin_cases x₂
          · exact False.elim (hne rfl)
          · exact ⟨⟨0, by decide⟩,
              fun a => by fin_cases a <;> simp [table323OnePrice, rawLoss323, hH_ne]⟩
          · exact ⟨⟨0, by decide⟩,
              fun a => by fin_cases a <;> simp [table323OnePrice, rawLoss323, hH_ne]⟩
          · exact ⟨⟨0, by decide⟩,
              fun a => by fin_cases a <;> simp [table323OnePrice, rawLoss323, hH_ne]⟩
          · exact False.elim (hne rfl)
          · refine ⟨⟨1, by decide⟩, fun a => by
              fin_cases a
              · simp [table323OnePrice, rawLoss323]
              · simp [table323OnePrice, rawLoss323]
              · simp [table323OnePrice, rawLoss323, hH_ne]⟩
          · exact ⟨⟨0, by decide⟩,
              fun a => by fin_cases a <;> simp [table323OnePrice, rawLoss323, hH_ne]⟩
          · refine ⟨⟨1, by decide⟩, fun a => by
              fin_cases a
              · simp [table323OnePrice, rawLoss323]
              · simp [table323OnePrice, rawLoss323]
              · simp [table323OnePrice, rawLoss323, hH_ne]⟩
          · exact False.elim (hne rfl)
        his_zero := fun S hS q => by
          have hcard : S.card ≤ 1 := by
            by_contra hgt; push Not at hgt
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
            have he := hS a ha b hb; simp [hab] at he
          by_cases hemp : S = ∅
          · subst hemp
            exact ⟨⟨0, by decide⟩, fun x hx => False.elim (Finset.notMem_empty x hx), fun x => by
              fin_cases q <;> fin_cases x <;> simp [table323OnePrice, rawLoss323]⟩
          · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            have hS_sub : ∀ x ∈ S, x = x0 := fun x hx => by
              by_contra hne
              have he := hS x hx x0 hx0; simp [hne] at he
            obtain ⟨a0, ha0⟩ := table323OnePrice.h_row_min x0 q
            refine ⟨a0, fun x hx => ?_, fun x => ?_⟩
            · rw [hS_sub x hx]; exact_mod_cast ha0
            · exact_mod_cast (table323OnePrice.h_bounds x q a0).2
        hunif_half := fun q => by
          have hH_ne : H323 ≠ 0 := by unfold H323; positivity
          fin_cases q
          · refine ⟨fun a => if a.1 = 0 then 1 / 2 else if a.1 = 1 then 1 / 2 else 0,
              ⟨fun a => by fin_cases a <;> norm_num, by
                rw [ch03_sum_fin3 (rfl : table323OnePrice.A = 3)]; norm_num⟩,
              fun x => by
                rw [ch03_sum_fin3 (rfl : table323OnePrice.A = 3)]
                fin_cases x
                · simp [table323OnePrice, rawLoss323]
                · simp [table323OnePrice, rawLoss323, hH_ne]
                · simp [table323OnePrice, rawLoss323, hH_ne]⟩
          · refine ⟨fun a => if a.1 = 0 then 1 / 2 else if a.1 = 2 then 1 / 2 else 0,
              ⟨fun a => by fin_cases a <;> norm_num, by
                rw [ch03_sum_fin3 (rfl : table323OnePrice.A = 3)]; norm_num⟩,
              fun x => by
                rw [ch03_sum_fin3 (rfl : table323OnePrice.A = 3)]
                fin_cases x
                · simp [table323OnePrice, rawLoss323]
                · simp [table323OnePrice, rawLoss323, hH_ne]
                · simp [table323OnePrice, rawLoss323]⟩ }
    obtain ⟨hRJ_RC, hRC_Ft⟩ := theorem_G_exact_formula table323OnePrice 1 zero_lt_one 3 hspec
      D323 hD0 hD1
    have hD_small : (D323 : ℝ) / 1 < 1 / 3 := by norm_num [D323, d323, H323]
    have hFt_pos : 0 < F_t 3 (D323 : ℝ) := by
      have hD_rpos : 0 < (D323 : ℝ) := Rat.cast_pos.mpr hD_pos
      have hD_le : (D323 : ℝ) ≤ 1 / 3 := by linarith only [hD_small]
      dsimp [F_t]
      simp only [not_le_of_gt hD_rpos, hD_le, ↓reduceIte]
      have hlog3 : (1 : ℝ) < log2 3 := by
        unfold log2
        rw [one_lt_div log_two_pos]
        exact Real.log_lt_log (by norm_num) (by norm_num)
      have hbin_le1 : binEntropy (D323 : ℝ) ≤ 1 :=
        (binEntropy_bounds ⟨Rat.cast_nonneg.mpr hD0, by linarith⟩).2
      have hdl : (D323 : ℝ) * log2 (3 - 1) = (D323 : ℝ) := by
        rw [show (3 - 1 : ℝ) = 2 by norm_num, log2_two, mul_one]
      have hbin_lt : binEntropy (D323 : ℝ) < log2 3 - (D323 : ℝ) := by
        have hD_lt_quarter : (D323 : ℝ) < 1 / 100 := by norm_num [D323, d323, H323]
        -- Even simpler: compare `binEntropy D + D <= 1 + D` with `log2 3 = log2(3) > 3/2`!
        have h32 : (3 / 2 : ℝ) < log2 3 := by
          unfold log2
          rw [lt_div_iff₀ log_two_pos]
          -- `3/2 * log 2 < log 3  <==>  8 < 9`!
          have hlog : Real.log (2 ^ 3 : ℝ) < Real.log (3 ^ 2 : ℝ) :=
            Real.log_lt_log (by norm_num) (by norm_num)
          rw [Real.log_pow, Real.log_pow] at hlog
          push_cast at hlog; linarith
        linarith
      linarith
    have hFt_eq : F_t 3 ((D323 : ℝ) / 1) = F_t 3 (D323 : ℝ) := by simp
    refine ⟨hRJ_RC, by rwa [← hFt_eq], ?_⟩
    rw [hRJ_RC, hRC_Ft, hFt_eq]; exact hFt_pos
  exact ⟨hq_add, hk_all, hk0_pos, hk1_zero, hk2_zero, h1p⟩

end Witness3x2x3

end OperationalBridges

end UMT2

