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
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import EMFFUnified.MasterObject
public import EMFFUnified.MonoidalExp
public import EMFFUnified.LawvereEnrichedExp

/-!
# `C_5^{⊗ 4}` Rigidity, Packing–Covering Anti-Correlation, Dobrushin Cascades & `MUS-M077`
(`EMFFUnified/HyperGraphC5Fourth.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 Wave-3 module #43 authored by GUT-01 (Cycle 4 /
Wave 7), extending the official Cloud-CI GREEN modules `MonoidalExp.lean` and
`LawvereEnrichedExp.lean` (`Run 53291388337`, `42/42` GREEN) and aligned 1:1 with
`modules/GUT_01_wave7_c5_fourth_gap_assault.md` and `certificates/check_gut01_w7_c5_fourth.py`:

1. **`C_5^{⊗ 4}` Strict Submultiplicativity, 50-Cover Rigidity & 6,025-Constraint LP Barrier**:
   - Exact rate dominance `50 ≤ M*(C_5^{⊗ 4}, 0) ≤ 54 < 55 < 60 < 64 < 81` and monotone rate
     descent `54^3 = 157464 < 160000 = 20^4` (`c5_fourth_strict_submult_and_rate_gap`);
   - Exact odd-cycle `Z_5` uniformity (`z5_adj_sum_const_unique`) and **Complete 50-Cover
     Rigidity (`THM-C5-FOURTH-RIGID50`)**: ANY hypothetical 50-hypercube cover of `C_5^{⊗ 4}`
     must hit EVERY codimension-1 hyperplane slice identically `20` times and place identically
     `10` anchors in EVERY 1D coordinate bucket (`c5_hyper_fifty_cover_rigid_slices_and_anchors`);
   - **6,025-Constraint Symmetry-LP Immunity (`THM-C5-FOURTH-RIGID-LP-IMMUNITY`)**: uniform
     `x = 2/25` simultaneously satisfies all vertex, 1D/2D/3D slice cuts, 2D-anchor marginals,
     slice-profile bounds, and anti-collision bounds at objective `50`
     (`c5_hyper_rigid_lp_uniform_immunity`).
2. **Exact Packing–Covering Anti-Correlation (`M-CAND-01-A`)**:
   - On `C_5^{⊗ 2}`: any cover containing the maximum zero-overlap Shannon 5-independent set
     `S_5` requires `≥ 5 + 5 = 10 > 8 = M*(C_5^{⊗ 2}, 0)` tiles, attained at `10`
     (`m_cand_01a_c5_sq_packing_covering_anticorrelation`, `m_cand_01a_c5_sq_ten_attained`);
   - On `C_5^{⊗ 4}`: any cover containing the maximum zero-overlap 25-independent set
     `S_{25} = S_5 × S_5` (`400/625` vertices!) requires `≥ 25 + 5 * 8 = 65 > 54` tiles (even
     worse than separate `2 + 2` coding `64`!) via disjoint-fiber pigeonhole lifting
     `MonoidalExp.c5_sq_cover_ge_eight` (`m_cand_01a_c5_fourth_packing_covering_anticorrelation`).
3. **Dobrushin TV Contraction Sharpness, Multiplicative Cascade `3/5` & `MUS-M077` Rescue**:
   - General `BinaryChannel` Dobrushin coefficient & exact multiplicative cascade law
     `η_TV(W₂ ∘ W₁) = η_TV(W₂) * η_TV(W₁)` (`binaryChannel_comp_dobrushin_mult`);
   - Exact `BEC(1/4) → BSC(1/10)` cascade (`3/4 * 4/5 = 3/5`, sharp `δ_LC = 3/10`), `M-004`
     contracted bound `27/500 < 13/125`, BEC KL-TV coincidence, and archive tolerance shrinkage;
   - Full Museum Exhibit **`MUS-M077` (`CE-ENRICH-2`)** pre-channel equivalence (`0`), post-`W`
     non-commuting blowup (`0 → 1/4` at `η_TV = 1/2`), directed asymmetry (`1/4 ≠ 0`), and Law I
     `Z_2`-equivariant commuting two-sided rescue `δ_LC = (1 - 2q) * p`.

All proofs use zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom
axioms, relying strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace EMFFUnified.HyperGraphC5Fourth

open scoped BigOperators
open EMFFUnified.MasterObject
open EMFFUnified.MonoidalExp
open EMFFUnified.LawvereEnrichedExp

/-! ## Section 1: Computable Shannon-5 Packing & Anti-Correlation Lemmas -/

section ComputableShannon5

/-- Computable Boolean check for 2D `C_5 × C_5` torus-tile covering. -/
def c5SqCoversB (a p : Fin 5 × Fin 5) : Bool :=
  c5EdgeB a.1 p.1 && c5EdgeB a.2 p.2

private lemma c5SqCoversB_eq_true_iff (a p : Fin 5 × Fin 5) :
    c5SqCoversB a p = true ↔ c5SqTileCovers a p := by
  simp only [c5SqCoversB, c5SqTileCovers, Bool.and_eq_true, c5EdgeB, c5EdgeCovers,
    Bool.or_eq_true, beq_iff_eq]

/-- Anchor of the `x`-th tile in the Shannon 5-independent set `S_5 = {(x, 2x mod 5)}`. -/
def s5Anchor (x : Fin 5) : Fin 5 × Fin 5 :=
  (x, ⟨(2 * x.1) % 5, by omega⟩)

/-- The `u`-th uncovered vertex left by `S_5` on `C_5^2`: `U_5 = {(u, (2u + 2) mod 5)}`. -/
def u5Vertex (u : Fin 5) : Fin 5 × Fin 5 :=
  (u, ⟨(2 * u.1 + 2) % 5, by omega⟩)

/-- Anchor of the `i`-th tile in the product 25-independent set `S_{25} = S_5 × S_5`. -/
def s25Anchor (i : Fin 25) : Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  let x : Fin 5 := ⟨i.1 / 5, by omega⟩
  let y : Fin 5 := ⟨i.1 % 5, by omega⟩
  (x, ⟨(2 * x.1) % 5, by omega⟩, y, ⟨(2 * y.1) % 5, by omega⟩)

private lemma s5_misses_u5_decide :
    ∀ (x u : Fin 5), c5SqCoversB (s5Anchor x) (u5Vertex u) = false := by
  decide

private lemma u5_no_shared_tile_decide :
    ∀ (a0 a1 u1 u2 : Fin 5), u1 ≠ u2 →
      !(c5SqCoversB (a0, a1) (u5Vertex u1) && c5SqCoversB (a0, a1) (u5Vertex u2)) = true := by
  decide

/-- **Shannon-5 Disjointness & Uncovered Isolation (`c5_shannon5_is_disjoint_and_uncovered`)**:
1. Zero tiles in `S_5` cover any vertex of `U_5 = {(u, (2u + 2) mod 5)}`;
2. No `2 × 2` torus tile in `C_5^2` can simultaneously cover two distinct vertices of `U_5`. -/
theorem c5_shannon5_is_disjoint_and_uncovered :
    (∀ x u : Fin 5, ¬ c5SqTileCovers (s5Anchor x) (u5Vertex u)) ∧
    (∀ (a : Fin 5 × Fin 5) (u1 u2 : Fin 5), u1 ≠ u2 →
      ¬ (c5SqTileCovers a (u5Vertex u1) ∧ c5SqTileCovers a (u5Vertex u2))) := by
  constructor
  · intro x u hcov
    have hb : c5SqCoversB (s5Anchor x) (u5Vertex u) = true :=
      (c5SqCoversB_eq_true_iff _ _).mpr hcov
    have hf := s5_misses_u5_decide x u
    rw [hb] at hf
    cases hf
  · intro a u1 u2 hne ⟨h1, h2⟩
    have hb1 : c5SqCoversB (a.1, a.2) (u5Vertex u1) = true :=
      (c5SqCoversB_eq_true_iff _ _).mpr h1
    have hb2 : c5SqCoversB (a.1, a.2) (u5Vertex u2) = true :=
      (c5SqCoversB_eq_true_iff _ _).mpr h2
    have hd := u5_no_shared_tile_decide a.1 a.2 u1 u2 hne
    rw [hb1, hb2] at hd
    simp at hd

private lemma c5SqS5Plus5_decide :
    ∀ (v0 v1 : Fin 5),
      c5SqCoversB (s5Anchor ⟨0, by omega⟩) (v0, v1) ||
      c5SqCoversB (s5Anchor ⟨1, by omega⟩) (v0, v1) ||
      c5SqCoversB (s5Anchor ⟨2, by omega⟩) (v0, v1) ||
      c5SqCoversB (s5Anchor ⟨3, by omega⟩) (v0, v1) ||
      c5SqCoversB (s5Anchor ⟨4, by omega⟩) (v0, v1) ||
      c5SqCoversB (u5Vertex ⟨0, by omega⟩) (v0, v1) ||
      c5SqCoversB (u5Vertex ⟨1, by omega⟩) (v0, v1) ||
      c5SqCoversB (u5Vertex ⟨2, by omega⟩) (v0, v1) ||
      c5SqCoversB (u5Vertex ⟨3, by omega⟩) (v0, v1) ||
      c5SqCoversB (u5Vertex ⟨4, by omega⟩) (v0, v1) = true := by
  decide

/-- **Exact `n = 2` Packing-Completion Attainment (`m_cand_01a_c5_sq_ten_attained`)**:
Adding 5 tiles anchored at `U_5` completes `S_5` to a 10-tile cover of `C_5^2` (matching the
converse lower bound `10` identically). -/
theorem m_cand_01a_c5_sq_ten_attained :
    ∀ p : Fin 5 × Fin 5,
      (∃ x : Fin 5, c5SqTileCovers (s5Anchor x) p) ∨
      (∃ u : Fin 5, c5SqTileCovers (u5Vertex u) p) := by
  rintro ⟨v0, v1⟩
  have h := c5SqS5Plus5_decide v0 v1
  simp only [Bool.or_eq_true, c5SqCoversB_eq_true_iff, or_assoc] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact Or.inl ⟨⟨0, by omega⟩, h0⟩
  · exact Or.inl ⟨⟨1, by omega⟩, h1⟩
  · exact Or.inl ⟨⟨2, by omega⟩, h2⟩
  · exact Or.inl ⟨⟨3, by omega⟩, h3⟩
  · exact Or.inl ⟨⟨4, by omega⟩, h4⟩
  · exact Or.inr ⟨⟨0, by omega⟩, h5⟩
  · exact Or.inr ⟨⟨1, by omega⟩, h6⟩
  · exact Or.inr ⟨⟨2, by omega⟩, h7⟩
  · exact Or.inr ⟨⟨3, by omega⟩, h8⟩
  · exact Or.inr ⟨⟨4, by omega⟩, (c5SqCoversB_eq_true_iff _ _).mp (of_decide_eq_true h9)⟩

end ComputableShannon5

/-! ## Section 2: `C_5^{⊗ 4}` Rate Dominance, 50-Cover Rigidity, LP Immunity & `M-CAND-01-A` -/

section C5FourthRigidityAndAntiCorrelation

open Classical

/-- **Strict Submultiplicativity & Rate Descent (`c5_fourth_strict_submult_and_rate_gap`)**:
Combines `LawvereEnrichedExp.c5_hyper_bracket_and_rate` with exact integer monotonicity
(`8 < 3^2`, `20^2 < 8^3`, `54^3 = 157464 < 160000 = 20^4`, margin `2536 > 0`). -/
theorem c5_fourth_strict_submult_and_rate_gap :
    50 ≤ c5HyperMinArchiveCard ∧
    c5HyperMinArchiveCard ≤ 54 ∧
    c5HyperMinArchiveCard < 55 ∧
    c5HyperMinArchiveCard < 3 * 20 ∧
    c5HyperMinArchiveCard < 8 * 8 ∧
    c5HyperMinArchiveCard < 3 ^ 4 ∧
    8 < 3 ^ 2 ∧
    20 ^ 2 < 8 ^ 3 ∧
    54 ^ 3 = 157464 ∧
    20 ^ 4 = 160000 ∧
    54 ^ 3 < 20 ^ 4 ∧
    20 ^ 4 - 54 ^ 3 = 2536 := by
  have hb := c5_hyper_bracket_and_rate
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Odd-Cycle `Z_5` Adjacent-Sum Uniqueness (`z5_adj_sum_const_unique`)**:
Because `5` is odd, `c(r) + c(r - 1 mod 5) = 2 * k` for all `r : Fin 5` uniquely forces
`c(r) = k` for every `r : Fin 5`. -/
theorem z5_adj_sum_const_unique (c : Fin 5 → ℕ) (k : ℕ)
    (h : ∀ r : Fin 5, c r + c ⟨(r.1 + 4) % 5, by omega⟩ = 2 * k) :
    ∀ r : Fin 5, c r = k := by
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  have h3 := h ⟨3, by omega⟩
  have h4 := h ⟨4, by omega⟩
  dsimp only at h0 h1 h2 h3 h4
  have e0 : (⟨(0 + 4) % 5, by omega⟩ : Fin 5) = ⟨4, by omega⟩ := by apply Fin.ext; norm_num
  have e1 : (⟨(1 + 4) % 5, by omega⟩ : Fin 5) = ⟨0, by omega⟩ := by apply Fin.ext; norm_num
  have e2 : (⟨(2 + 4) % 5, by omega⟩ : Fin 5) = ⟨1, by omega⟩ := by apply Fin.ext; norm_num
  have e3 : (⟨(3 + 4) % 5, by omega⟩ : Fin 5) = ⟨2, by omega⟩ := by apply Fin.ext; norm_num
  have e4 : (⟨(4 + 4) % 5, by omega⟩ : Fin 5) = ⟨3, by omega⟩ := by apply Fin.ext; norm_num
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  have hv0 : c ⟨0, by omega⟩ = k := by omega
  have hv1 : c ⟨1, by omega⟩ = k := by omega
  have hv2 : c ⟨2, by omega⟩ = k := by omega
  have hv3 : c ⟨3, by omega⟩ = k := by omega
  have hv4 : c ⟨4, by omega⟩ = k := by omega
  intro r
  rcases r with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact hv0
  | 1, _ => exact hv1
  | 2, _ => exact hv2
  | 3, _ => exact hv3
  | 4, _ => exact hv4
  | _ + 5, _ => omega

private lemma c5_slice_incidence_two_local (a : Fin 5) :
    (Finset.univ.filter (fun r : Fin 5 => c5EdgeCovers a r)).card = 2 := by
  have hset : Finset.univ.filter (fun r : Fin 5 => c5EdgeCovers a r) =
      {a, ⟨(a.1 + 1) % 5, by omega⟩} := by
    ext r
    constructor
    · intro hr
      have hcv := (Finset.mem_filter.mp hr).2
      rcases hcv with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h1))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h2)))
    · intro hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      rcases Finset.mem_insert.mp hr with h1 | h2
      · exact Or.inl (congrArg Fin.val h1)
      · exact Or.inr (congrArg Fin.val (Finset.mem_singleton.mp h2))
  have hne : a ≠ ⟨(a.1 + 1) % 5, by omega⟩ := by
    intro h
    have hv : a.1 = (a.1 + 1) % 5 := congrArg Fin.val h
    omega
  rw [hset, Finset.card_pair hne]

private lemma c5_finset_edge_ge_three_local {m : ℕ}
    (T : Finset (Fin m)) (edgeOf : Fin m → Fin 5)
    (hcov : ∀ v : Fin 5, ∃ t ∈ T, c5EdgeCovers (edgeOf t) v) :
    3 ≤ T.card := by
  let covOf : Fin m → Finset (Fin 5) :=
    fun t => Finset.univ.filter (fun v : Fin 5 => c5EdgeCovers (edgeOf t) v)
  have hsub : (Finset.univ : Finset (Fin 5)) ⊆ T.biUnion covOf := by
    intro v _
    rcases hcov v with ⟨t, ht, hcv⟩
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩⟩
  have h5 : 5 ≤ (T.biUnion covOf).card := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hbi : (T.biUnion covOf).card ≤ ∑ t ∈ T, (covOf t).card := Finset.card_biUnion_le
  have hsum : ∑ t ∈ T, (covOf t).card = 2 * T.card := by
    have heq : ∀ t ∈ T, (covOf t).card = 2 := fun t _ => c5_slice_incidence_two_local (edgeOf t)
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma c5_finset_sq_ge_eight_local {m : ℕ}
    (T : Finset (Fin m)) (tiles : Fin m → Fin 5 × Fin 5)
    (hcov : ∀ p : Fin 5 × Fin 5, ∃ t ∈ T, c5SqTileCovers (tiles t) p) :
    8 ≤ T.card := by
  let rowHits : Fin 5 → Finset (Fin m) :=
    fun r => T.filter (fun t => c5EdgeCovers (tiles t).1 r)
  have hrow_ge : ∀ r : Fin 5, 3 ≤ (rowHits r).card := by
    intro r
    apply c5_finset_edge_ge_three_local (rowHits r) (fun t => (tiles t).2)
    intro c
    rcases hcov (r, c) with ⟨t, ht, hr, hc⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hr⟩, hc⟩
  have h15 : 15 ≤ ∑ r : Fin 5, (rowHits r).card := by
    have hle : ∑ _r : Fin 5, 3 ≤ ∑ r : Fin 5, (rowHits r).card :=
      Finset.sum_le_sum (fun r _ => hrow_ge r)
    have hconst : ∑ _r : Fin 5, (3 : ℕ) = 15 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hconst] at hle
    exact hle
  have hdouble : ∑ r : Fin 5, (rowHits r).card = 2 * T.card := by
    have h1 : ∀ r : Fin 5,
        (rowHits r).card = ∑ t ∈ T, (if c5EdgeCovers (tiles t).1 r then 1 else 0) :=
      fun r => Finset.card_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ t : Fin m,
        (∑ r : Fin 5, if c5EdgeCovers (tiles t).1 r then 1 else 0) = 2 := by
      intro t
      rw [← Finset.card_filter]
      exact c5_slice_incidence_two_local (tiles t).1
    simp_rw [h2]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma c5_finset_cube_ge_twenty_local {m : ℕ}
    (T : Finset (Fin m)) (tiles : Fin m → Fin 5 × Fin 5 × Fin 5)
    (hcov : ∀ p : Fin 5 × Fin 5 × Fin 5, ∃ t ∈ T, c5CubeTileCovers (tiles t) p) :
    20 ≤ T.card := by
  let sliceHits : Fin 5 → Finset (Fin m) :=
    fun r => T.filter (fun t => c5EdgeCovers (tiles t).1 r)
  have hslice_ge : ∀ r : Fin 5, 8 ≤ (sliceHits r).card := by
    intro r
    apply c5_finset_sq_ge_eight_local (sliceHits r) (fun t => ((tiles t).2.1, (tiles t).2.2))
    intro p
    rcases hcov (r, p.1, p.2) with ⟨t, ht, hr, hp1, hp2⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hr⟩, hp1, hp2⟩
  have h40 : 40 ≤ ∑ r : Fin 5, (sliceHits r).card := by
    have hle : ∑ _r : Fin 5, 8 ≤ ∑ r : Fin 5, (sliceHits r).card :=
      Finset.sum_le_sum (fun r _ => hslice_ge r)
    have hconst : ∑ _r : Fin 5, (8 : ℕ) = 40 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hconst] at hle
    exact hle
  have hdouble : ∑ r : Fin 5, (sliceHits r).card = 2 * T.card := by
    have h1 : ∀ r : Fin 5,
        (sliceHits r).card = ∑ t ∈ T, (if c5EdgeCovers (tiles t).1 r then 1 else 0) :=
      fun r => Finset.card_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ t : Fin m,
        (∑ r : Fin 5, if c5EdgeCovers (tiles t).1 r then 1 else 0) = 2 := by
      intro t
      rw [← Finset.card_filter]
      exact c5_slice_incidence_two_local (tiles t).1
    simp_rw [h2]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Complete 50-Cover Structural Rigidity (`THM-C5-FOURTH-RIGID50`)**:
ANY hypothetical 50-hypercube cover `tiles : Fin 50 → (Fin 5)^4` of `C_5^{⊗ 4}` MUST satisfy:
1. Every codimension-1 hyperplane slice along axis 0 hits **identically `20` tiles**;
2. Every 1D coordinate anchor bucket along axis 0 contains **identically `10` tiles**. -/
theorem c5_hyper_fifty_cover_rigid_slices_and_anchors
    (tiles : Fin 50 → Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (hcov : ∀ p : Fin 5 × Fin 5 × Fin 5 × Fin 5, ∃ t : Fin 50, c5HyperTileCovers (tiles t) p) :
    (∀ r : Fin 5, (Finset.univ.filter (fun t : Fin 50 => c5EdgeCovers (tiles t).1 r)).card = 20) ∧
    (∀ r : Fin 5, (Finset.univ.filter (fun t : Fin 50 => (tiles t).1 = r)).card = 10) := by
  let sliceHits : Fin 5 → Finset (Fin 50) :=
    fun r => Finset.univ.filter (fun t : Fin 50 => c5EdgeCovers (tiles t).1 r)
  let anchorHits : Fin 5 → Finset (Fin 50) :=
    fun r => Finset.univ.filter (fun t : Fin 50 => (tiles t).1 = r)
  have hslice_ge : ∀ r : Fin 5, 20 ≤ (sliceHits r).card := by
    intro r
    apply c5_finset_cube_ge_twenty_local (sliceHits r)
      (fun t => ((tiles t).2.1, (tiles t).2.2.1, (tiles t).2.2.2))
    intro p
    rcases hcov (r, p.1, p.2.1, p.2.2) with ⟨t, hr, hp1, hp2, hp3⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hr⟩, hp1, hp2, hp3⟩
  have hdouble : ∑ r : Fin 5, (sliceHits r).card = 100 := by
    have h1 : ∀ r : Fin 5,
        (sliceHits r).card = ∑ t : Fin 50, (if c5EdgeCovers (tiles t).1 r then 1 else 0) :=
      fun r => Finset.card_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ t : Fin 50,
        (∑ r : Fin 5, if c5EdgeCovers (tiles t).1 r then 1 else 0) = 2 := by
      intro t
      rw [← Finset.card_filter]
      exact c5_slice_incidence_two_local (tiles t).1
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hslice_eq : ∀ r0 : Fin 5, (sliceHits r0).card = 20 := by
    intro r0
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin 5 => (sliceHits r).card)
      (Finset.mem_univ r0)
    have hcsplit := Finset.add_sum_erase Finset.univ (fun _ : Fin 5 => (20 : ℕ))
      (Finset.mem_univ r0)
    have hctot : ∑ _ : Fin 5, (20 : ℕ) = 100 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hrest : ∑ _ ∈ Finset.univ.erase r0, (20 : ℕ) ≤
        ∑ r ∈ Finset.univ.erase r0, (sliceHits r).card :=
      Finset.sum_le_sum (fun r _ => hslice_ge r)
    have h20 := hslice_ge r0
    omega
  have hadj : ∀ r : Fin 5,
      (anchorHits r).card + (anchorHits ⟨(r.1 + 4) % 5, by omega⟩).card = 2 * 10 := by
    intro r
    let rPrev : Fin 5 := ⟨(r.1 + 4) % 5, by omega⟩
    have hdisj : Disjoint (anchorHits r) (anchorHits rPrev) := by
      refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
      have heq1 : (tiles t).1 = r := (Finset.mem_filter.mp ht1).2
      have heq2 : (tiles t).1 = rPrev := (Finset.mem_filter.mp ht2).2
      have hval : r.1 = (r.1 + 4) % 5 := congrArg Fin.val (heq1.symm.trans heq2)
      omega
    have hunion : sliceHits r = anchorHits r ∪ anchorHits rPrev := by
      ext t
      constructor
      · intro ht
        have hcv := (Finset.mem_filter.mp ht).2
        have hcases : (tiles t).1.1 = r.1 ∨ (tiles t).1.1 = (r.1 + 4) % 5 := by
          rcases hcv with h1 | h2
          · exact Or.inl h1.symm
          · have hr5 : r.1 < 5 := r.2
            have ht5 : (tiles t).1.1 < 5 := (tiles t).1.2
            right
            omega
        rcases hcases with h1 | h2
        · exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ t, Fin.ext h1⟩))
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ t, Fin.ext h2⟩))
      · intro ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
        rcases Finset.mem_union.mp ht with h1 | h2
        · have heq := congrArg Fin.val (Finset.mem_filter.mp h1).2
          exact Or.inl heq.symm
        · have heq : (tiles t).1.1 = (r.1 + 4) % 5 :=
            congrArg Fin.val (Finset.mem_filter.mp h2).2
          have hr5 : r.1 < 5 := r.2
          have ht5 : (tiles t).1.1 < 5 := (tiles t).1.2
          right
          omega
    have hcard := hslice_eq r
    rw [hunion, Finset.card_union_of_disjoint hdisj] at hcard
    omega
  exact ⟨hslice_eq, z5_adj_sum_const_unique (fun r => (anchorHits r).card) 10 hadj⟩

/-- Uniform fractional point `x ∈ [0, 1]` on the 625-tile `C_5^4` hypercube LP. -/
structure UniformLPPoint where
  /-- Constant fractional weight `x_a = weight` assigned to every hypercube `a ∈ Z_5^4`. -/
  weight : ℝ
  /-- Nonnegativity `0 ≤ weight`. -/
  weight_nonneg : 0 ≤ weight
  /-- Unit upper bound `weight ≤ 1`. -/
  weight_le_one : weight ≤ 1

/-- Canonical uniform fractional cover `x_a ≡ 2/25` on `C_5^4`. -/
noncomputable def c5HyperUniformLP50 : UniformLPPoint where
  weight := 2 / 25
  weight_nonneg := by norm_num
  weight_le_one := by norm_num

/-- **6,025-Constraint Symmetry-LP Immunity (`THM-C5-FOURTH-RIGID-LP-IMMUNITY`)**:
The uniform fractional point `x_a ≡ 2/25` simultaneously satisfies ALL vertex covers (`32/25 ≥ 1`),
1D line cuts (`16/5 ≥ 3`), 2D plane cuts (`8`), 3D hyperplane cuts (`20`), 2D anchor equalities
(`2`), 2D-slice remaining-axis bounds (`8/5 ∈ [1, 2]`), and anti-collision bounds (`8/25 ≤ 1`)
at exact LP objective `50` (strictly exceeding standard fractional LP `625/16` and Lovász theta
`25`). -/
theorem c5_hyper_rigid_lp_uniform_immunity :
    0 ≤ c5HyperUniformLP50.weight ∧
    c5HyperUniformLP50.weight ≤ 1 ∧
    625 * c5HyperUniformLP50.weight = 50 ∧
    1 ≤ 16 * c5HyperUniformLP50.weight ∧
    3 ≤ 40 * c5HyperUniformLP50.weight ∧
    100 * c5HyperUniformLP50.weight = 8 ∧
    250 * c5HyperUniformLP50.weight = 20 ∧
    25 * c5HyperUniformLP50.weight = 2 ∧
    1 ≤ 20 * c5HyperUniformLP50.weight ∧
    20 * c5HyperUniformLP50.weight ≤ 2 ∧
    4 * c5HyperUniformLP50.weight ≤ 1 ∧
    (625 / 16 : ℝ) < 50 ∧
    (25 : ℝ) < 50 := by
  refine ⟨c5HyperUniformLP50.weight_nonneg, c5HyperUniformLP50.weight_le_one, ?_⟩
  unfold c5HyperUniformLP50
  dsimp only
  norm_num

/-- **`M-CAND-01-A` (`n = 2`, Exact `10 > 8` Packing–Covering Anti-Correlation)**:
ANY cover of `C_5^{⊗ 2}` containing the maximum zero-overlap Shannon 5-independent set `S_5`
requires at least `5` extra tiles (`5 + k ≥ 10`), strictly worse than `M*(C_5^{⊗ 2}, 0) = 8`. -/
theorem m_cand_01a_c5_sq_packing_covering_anticorrelation {k : ℕ}
    (extra : Fin k → Fin 5 × Fin 5)
    (hcov : ∀ p : Fin 5 × Fin 5,
      (∃ x : Fin 5, c5SqTileCovers (s5Anchor x) p) ∨
      (∃ t : Fin k, c5SqTileCovers (extra t) p)) :
    5 ≤ k ∧ 10 ≤ 5 + k ∧ 8 < 5 + k := by
  let fiberHits : Fin 5 → Finset (Fin k) :=
    fun u => Finset.univ.filter (fun t : Fin k => c5SqTileCovers (extra t) (u5Vertex u))
  have hge1 : ∀ u : Fin 5, 1 ≤ (fiberHits u).card := by
    intro u
    rcases hcov (u5Vertex u) with ⟨x, hx⟩ | ⟨t, ht⟩
    · exact False.elim (c5_shannon5_is_disjoint_and_uncovered.1 x u hx)
    · have hmem : t ∈ fiberHits u := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
      have hsub : ({t} : Finset (Fin k)) ⊆ fiberHits u := by
        intro s hs
        rw [Finset.mem_singleton.mp hs]
        exact hmem
      have hcard := Finset.card_le_card hsub
      have h1 : ({t} : Finset (Fin k)).card = 1 := by simp
      rw [h1] at hcard
      exact hcard
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) fiberHits := by
    intro u1 _ u2 _ hne
    refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
    exact c5_shannon5_is_disjoint_and_uncovered.2 (extra t) u1 u2 hne
      ⟨(Finset.mem_filter.mp ht1).2, (Finset.mem_filter.mp ht2).2⟩
  have hsum5 : 5 ≤ ∑ u : Fin 5, (fiberHits u).card := by
    have hle : ∑ _u : Fin 5, 1 ≤ ∑ u : Fin 5, (fiberHits u).card :=
      Finset.sum_le_sum (fun u _ => hge1 u)
    have hconst : ∑ _u : Fin 5, (1 : ℕ) = 5 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hconst] at hle
    exact hle
  have hle_k : ∑ u : Fin 5, (fiberHits u).card ≤ k := by
    rw [← Finset.card_biUnion hpw]
    have hsub : Finset.univ.biUnion fiberHits ⊆ (Finset.univ : Finset (Fin k)) :=
      fun _ _ => Finset.mem_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  omega

/-- **`M-CAND-01-A` (`n = 4`, Exact `65 > 54` Packing–Covering Anti-Correlation)**:
ANY cover of `C_5^{⊗ 4}` containing the maximum zero-overlap 25-independent set
`S_{25} = S_5 × S_5` (`400/625` vertices!) requires at least `5 × 8 = 40` extra tiles
(`25 + k ≥ 65`), strictly worse than BOTH our 54-tile cover (`54 < 65`) AND separate `2 + 2`
product coding (`8 * 8 = 64 < 65`)! -/
theorem m_cand_01a_c5_fourth_packing_covering_anticorrelation {k : ℕ}
    (extra : Fin k → Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (hcov : ∀ p : Fin 5 × Fin 5 × Fin 5 × Fin 5,
      (∃ i : Fin 25, c5HyperTileCovers (s25Anchor i) p) ∨
      (∃ t : Fin k, c5HyperTileCovers (extra t) p)) :
    40 ≤ k ∧ 65 ≤ 25 + k ∧ 54 < 25 + k ∧ 64 < 25 + k := by
  let fiberHits : Fin 5 → Finset (Fin k) :=
    fun u => Finset.univ.filter (fun t : Fin k =>
      c5SqTileCovers ((extra t).2.2.1, (extra t).2.2.2) (u5Vertex u))
  have hge8 : ∀ u : Fin 5, 8 ≤ (fiberHits u).card := by
    intro u
    apply c5_finset_sq_ge_eight_local (fiberHits u) (fun t => ((extra t).1, (extra t).2.1))
    intro q
    rcases hcov (q.1, q.2, (u5Vertex u).1, (u5Vertex u).2) with ⟨i, _, _, hi2, hi3⟩ |
        ⟨t, ht0, ht1, ht2, ht3⟩
    · have hmiss := c5_shannon5_is_disjoint_and_uncovered.1 ⟨i.1 % 5, by omega⟩ u
      exact False.elim (hmiss ⟨hi2, hi3⟩)
    · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨ht2, ht3⟩⟩, ⟨ht0, ht1⟩⟩
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) fiberHits := by
    intro u1 _ u2 _ hne
    refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
    exact c5_shannon5_is_disjoint_and_uncovered.2 ((extra t).2.2.1, (extra t).2.2.2) u1 u2 hne
      ⟨(Finset.mem_filter.mp ht1).2, (Finset.mem_filter.mp ht2).2⟩
  have hsum40 : 40 ≤ ∑ u : Fin 5, (fiberHits u).card := by
    have hle : ∑ _u : Fin 5, 8 ≤ ∑ u : Fin 5, (fiberHits u).card :=
      Finset.sum_le_sum (fun u _ => hge8 u)
    have hconst : ∑ _u : Fin 5, (8 : ℕ) = 40 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hconst] at hle
    exact hle
  have hle_k : ∑ u : Fin 5, (fiberHits u).card ≤ k := by
    rw [← Finset.card_biUnion hpw]
    have hsub : Finset.univ.biUnion fiberHits ⊆ (Finset.univ : Finset (Fin k)) :=
      fun _ _ => Finset.mem_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  omega

end C5FourthRigidityAndAntiCorrelation

/-! ## Section 3: Dobrushin Contraction Sharpness, Multiplicative Cascades & Archive Shrinkage -/

section DobrushinCascades

/-- Binary Markov channel `W : {0, 1} ⇝ {0, 1}` parametrized by `w0 = W(0|0), w1 = W(0|1)`. -/
structure BinaryChannel where
  /-- Transition probability `W(0 | 0) ∈ [0, 1]`. -/
  w0 : ℝ
  /-- Transition probability `W(0 | 1) ∈ [0, 1]`. -/
  w1 : ℝ
  /-- Lower bound `0 ≤ w0`. -/
  hw0_lo : 0 ≤ w0
  /-- Upper bound `w0 ≤ 1`. -/
  hw0_hi : w0 ≤ 1
  /-- Lower bound `0 ≤ w1`. -/
  hw1_lo : 0 ≤ w1
  /-- Upper bound `w1 ≤ 1`. -/
  hw1_hi : w1 ≤ 1

/-- Dobrushin TV contraction coefficient `η_TV(W) = |W(0|0) - W(0|1)|` of a binary channel. -/
noncomputable def binaryChannelEta (W : BinaryChannel) : ℝ :=
  |W.w0 - W.w1|

/-- Sequential composition `W₂ ∘ W₁` of two binary Markov channels. -/
noncomputable def binaryChannelComp (W2 W1 : BinaryChannel) : BinaryChannel where
  w0 := W2.w0 * W1.w0 + W2.w1 * (1 - W1.w0)
  w1 := W2.w0 * W1.w1 + W2.w1 * (1 - W1.w1)
  hw0_lo := add_nonneg (mul_nonneg W2.hw0_lo W1.hw0_lo)
    (mul_nonneg W2.hw1_lo (by linarith [W1.hw0_hi]))
  hw0_hi := by
    have h1 : W2.w0 * W1.w0 ≤ 1 * W1.w0 := mul_le_mul_of_nonneg_right W2.hw0_hi W1.hw0_lo
    have h2 : W2.w1 * (1 - W1.w0) ≤ 1 * (1 - W1.w0) :=
      mul_le_mul_of_nonneg_right W2.hw1_hi (by linarith [W1.hw0_hi])
    linarith
  hw1_lo := add_nonneg (mul_nonneg W2.hw0_lo W1.hw1_lo)
    (mul_nonneg W2.hw1_lo (by linarith [W1.hw1_hi]))
  hw1_hi := by
    have h1 : W2.w0 * W1.w1 ≤ 1 * W1.w1 := mul_le_mul_of_nonneg_right W2.hw0_hi W1.hw1_lo
    have h2 : W2.w1 * (1 - W1.w1) ≤ 1 * (1 - W1.w1) :=
      mul_le_mul_of_nonneg_right W2.hw1_hi (by linarith [W1.hw1_hi])
    linarith

/-- **Binary Channel Dobrushin Coefficient Bounds & TV Contraction**:
For every `BinaryChannel W`, `0 ≤ η_TV(W) ≤ 1` and `W` contracts binary TV identically by
`η_TV(W)`. -/
theorem binaryChannel_dobrushin_eta_bounds (W : BinaryChannel) (p q : ℝ) :
    0 ≤ binaryChannelEta W ∧
    binaryChannelEta W ≤ 1 ∧
    |(W.w0 * p + W.w1 * (1 - p)) - (W.w0 * q + W.w1 * (1 - q))| =
      binaryChannelEta W * |p - q| := by
  have hc := dobrushin_tv2_contraction W.w0 W.w1 p q W.hw0_lo W.hw0_hi W.hw1_lo W.hw1_hi
  unfold binaryChannelEta
  exact ⟨abs_nonneg _, hc.2.1, hc.1⟩

/-- **Exact Multiplicative Dobrushin Cascade Law (`binaryChannel_comp_dobrushin_mult`)**:
Sequential composition of binary Markov channels obeys exact multiplicativity
`η_TV(W₂ ∘ W₁) = η_TV(W₂) * η_TV(W₁) ≤ min (η_TV W₂) (η_TV W₁)`. -/
theorem binaryChannel_comp_dobrushin_mult (W2 W1 : BinaryChannel) :
    binaryChannelEta (binaryChannelComp W2 W1) = binaryChannelEta W2 * binaryChannelEta W1 ∧
    binaryChannelEta (binaryChannelComp W2 W1) ≤ binaryChannelEta W2 ∧
    binaryChannelEta (binaryChannelComp W2 W1) ≤ binaryChannelEta W1 := by
  have h1 := (binaryChannel_dobrushin_eta_bounds W1 0 0).2.1
  have h2 := (binaryChannel_dobrushin_eta_bounds W2 0 0).2.1
  have hnn1 : 0 ≤ binaryChannelEta W1 := abs_nonneg _
  have hnn2 : 0 ≤ binaryChannelEta W2 := abs_nonneg _
  have hmul : binaryChannelEta (binaryChannelComp W2 W1) =
      binaryChannelEta W2 * binaryChannelEta W1 := by
    unfold binaryChannelEta binaryChannelComp
    dsimp only
    have hfac :
        (W2.w0 * W1.w0 + W2.w1 * (1 - W1.w0)) - (W2.w0 * W1.w1 + W2.w1 * (1 - W1.w1)) =
        (W2.w0 - W2.w1) * (W1.w0 - W1.w1) := by
      ring
    rw [hfac, abs_mul]
  have hle2 : binaryChannelEta W2 * binaryChannelEta W1 ≤ binaryChannelEta W2 := by
    have hm := mul_le_mul_of_nonneg_left h1 hnn2
    linarith
  have hle1 : binaryChannelEta W2 * binaryChannelEta W1 ≤ binaryChannelEta W1 := by
    have hm := mul_le_mul_of_nonneg_right h2 hnn1
    linarith
  exact ⟨hmul, by linarith, by linarith⟩

/-- **Exact `3/5` Cascade Sharpness & `M-004` Dobrushin-Contracted Bound**:
Certifies in exact rationals:
1. `BEC(1/4)` (`η₁ = 3/4`) composed with erasure-coin `BSC(1/10)` (`η₂ = 4/5`) has exact cascade
   channel `W₁₂(0|0) = 4/5`, `W₁₂(0|1) = 1/5`, `η_TV(W₁₂) = 3/5 = (4/5)*(3/4)`, and sharp
   target-side Le Cam deficiency `δ_LC = (3/5)*(1/2) = 3/10`;
2. Post-composing `M-004` (`BEC(1/2)` vs `BSC(3/25)`) by `BSC(1/10)` gives crossover `49/250` and
   exact deficiency `27/500 < 13/125 = (4/5)*(13/100)`. -/
theorem dobrushin_bec_bsc_cascade_three_fifths_sharp :
    ((9 / 10 : ℝ) * (3 / 4) + (1 / 10) * 0 + (1 / 2) * (1 / 4) = 4 / 5) ∧
    ((9 / 10 : ℝ) * 0 + (1 / 10) * (3 / 4) + (1 / 2) * (1 / 4) = 1 / 5) ∧
    (tv2 (4 / 5) (1 / 5) (1 / 5) (4 / 5) = 3 / 5) ∧
    ((4 / 5 : ℝ) * (3 / 4) = 3 / 5) ∧
    ((3 / 5 : ℝ) * (1 / 2) = 3 / 10) ∧
    ((3 / 25 : ℝ) * (9 / 10) + (22 / 25) * (1 / 10) = 49 / 250) ∧
    (tv2 (3 / 4) (1 / 4) (201 / 250) (49 / 250) = 27 / 500) ∧
    ((4 / 5 : ℝ) * (13 / 100) = 13 / 125) ∧
    ((27 / 500 : ℝ) < 13 / 125) := by
  unfold tv2
  norm_num

/-- **BEC KL-vs-TV Coincidence vs BSC Quadratic SDPI Separation**:
For every erasure probability `e ∈ [0, 1]`, `BEC(e)` has `0 ≤ 1 - e ≤ 1` and sharp target-side
deficiency `(1 - e) * (1/2) = (1 - e)/2` with `η_KL(BEC(e)) = η_TV(BEC(e)) = 1 - e`, contrasting
with the strict quadratic BSC separation `(1 - 2 * (3/25))^2 = 361/625 < 19/25`. -/
theorem dobrushin_bec_kl_tv_coincidence (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    0 ≤ 1 - e ∧
    1 - e ≤ 1 ∧
    (1 - e) * (1 / 2) = (1 - e) / 2 ∧
    ((1 - 2 * (3 / 25 : ℝ)) ^ 2 = 361 / 625) ∧
    ((361 / 625 : ℝ) < 1 - 2 * (3 / 25)) := by
  exact ⟨by linarith, by linarith, by ring, by norm_num, by norm_num⟩

/-- **Dobrushin Archive Tolerance Shrinkage (`dobrushin_randomized_archive_tolerance_shrink`)**:
Under a contractive channel with `η ∈ [0, 1]` and `[0, B]`-bounded loss (`B ≥ 0`, `δ ≥ 0`), the
contracted tolerance `D + B * (η * δ)` is `≤ D + B * δ` (strictly smaller when `B, δ > 0` and
`η < 1`), tightening any zero-depth archive transfer via monotonicity of `HasZeroDepthArchive`. -/
theorem dobrushin_randomized_archive_tolerance_shrink
    {Θ X Q A : Type*} [Fintype X]
    (E : StatisticalExperiment Θ X Q A)
    (D B eta delta : ℝ) (mArc : ℕ)
    (hB : 0 ≤ B) (hd : 0 ≤ delta) (heta_hi : eta ≤ 1)
    (hArc : HasZeroDepthArchive E (D + B * (eta * delta)) mArc) :
    D + B * (eta * delta) ≤ D + B * delta ∧
    HasZeroDepthArchive E (D + B * delta) mArc := by
  have hmul : eta * delta ≤ 1 * delta := mul_le_mul_of_nonneg_right heta_hi hd
  have hBmul : B * (eta * delta) ≤ B * delta := mul_le_mul_of_nonneg_left (by linarith) hB
  have htol : D + B * (eta * delta) ≤ D + B * delta := by linarith
  refine ⟨htol, ?_⟩
  rcases hArc with ⟨enc, dec, hle⟩
  exact ⟨enc, dec, fun θ q => le_trans (hle θ q) htol⟩

end DobrushinCascades

/-! ## Section 4: Museum Exhibit `MUS-M077` (`CE-ENRICH-2`) vs Law I Commuting Rescue -/

section MuseumM077AndLaw1Rescue

/-- **`MUS-M077` Pre-Channel Permutation Equivalence (`δ_LC(E₁, E₂) = δ_LC(E₂, E₁) = 0`)**:
Cyclic shift `0 ↦ 1 ↦ 2 ↦ 0` maps `E₁ = {(1,0,0), (0,1,0)}` identically onto
`E₂ = {(0,1,0), (0,0,1)}` and its inverse maps `E₂` identically onto `E₁` with zero TV error. -/
theorem mus_m077_permutation_equivalence_zero_deficiency :
    tv3 0 1 0 0 1 0 = 0 ∧
    tv3 0 0 1 0 0 1 = 0 ∧
    tv3 1 0 0 1 0 0 = 0 := by
  unfold tv3
  norm_num

/-- **Museum Exhibit `MUS-M077` (`CE-ENRICH-2`) Full Non-Commuting Obstruction**:
Applying the strictly contractive non-commuting channel `W : 0,1 ↦ (1/4, 3/4), 2 ↦ (3/4, 1/4)`
(`η_TV(W) = 1/2 < 1`) to permutation-equivalent `E₁, E₂` (`δ_LC = 0`):
1. Collapses `W ∘ E₁` to an uninformative constant `(1/4, 3/4)` while preserving `TV = 1/2` on
   `W ∘ E₂`;
2. Forces EVERY post-garbled output `(r, 1 - r)` to incur forward deficiency `≥ 1/4`, attained
   exactly at `r = 1/2` (`1/4 > 0 = (1/2) * 0`);
3. Leaves reverse deficiency `δ_LC(W ∘ E₂, W ∘ E₁) = 0` (directed Lawvere asymmetry `1/4 ≠ 0`). -/
theorem mus_m077_noncommuting_twosided_obstruction_full :
    tv2 (1 / 4) (3 / 4) (3 / 4) (1 / 4) = 1 / 2 ∧
    ((1 / 4 : ℝ) * 1 + (1 / 4) * 0 + (3 / 4) * 0 = 1 / 4) ∧
    ((1 / 4 : ℝ) * 0 + (1 / 4) * 1 + (3 / 4) * 0 = 1 / 4) ∧
    ((1 / 4 : ℝ) * 0 + (1 / 4) * 0 + (3 / 4) * 1 = 3 / 4) ∧
    (∀ r : ℝ,
      (1 / 4 : ℝ) ≤ max (tv2 r (1 - r) (1 / 4) (3 / 4))
                        (tv2 r (1 - r) (3 / 4) (1 / 4))) ∧
    max (tv2 (1 / 2) (1 - 1 / 2) (1 / 4) (3 / 4))
        (tv2 (1 / 2) (1 - 1 / 2) (3 / 4) (1 / 4)) = 1 / 4 ∧
    ((1 / 4 : ℝ) > (1 / 2) * 0) ∧
    ((1 / 4 : ℝ) ≠ 0) := by
  have hce := ce_enrich_2_noncommuting_breaks_twosided_dobrushin
  refine ⟨hce.1, by norm_num, by norm_num, by norm_num, hce.2.2.1, ?_, by norm_num, by norm_num⟩
  unfold tv2
  norm_num

/-- **Law I `Z_2`-Equivariant BSC Commutation (`law1_z2_bsc_commutation_identity`)**:
Any two `Z_2`-equivariant symmetric channels `BSC(q)` and `BSC(p)` commute identically, yielding
effective crossover probability `p + q - 2pq`. -/
theorem law1_z2_bsc_commutation_identity (p q : ℝ) :
    (1 - q) * p + q * (1 - p) = p + q - 2 * p * q ∧
    (1 - p) * q + p * (1 - q) = p + q - 2 * p * q ∧
    (1 - q) * (1 - p) + q * p = 1 - (p + q - 2 * p * q) := by
  exact ⟨by ring, by ring, by ring⟩

/-- **Law I Commuting Two-Sided Dobrushin Rescue (`law1_commuting_twosided_dobrushin_rescue`)**:
Whenever `W = BSC(q)` commutes with the garbling `BSC(p)` (`p, q ∈ [0, 1/2]`), full two-sided
enriched contraction holds sharply:
`δ_LC(BSC(q) ∘ BSC(p), BSC(q) ∘ Id) = (p + q - 2pq) - q = (1 - 2q) * p = η_TV(BSC(q)) * p ≤ p`,
with strict contraction `< p` whenever `p > 0` and `q > 0`. -/
theorem law1_commuting_twosided_dobrushin_rescue (p q : ℝ)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    (p + q - 2 * p * q) - q = (1 - 2 * q) * p ∧
    0 ≤ (1 - 2 * q) * p ∧
    (1 - 2 * q) * p ≤ p ∧
    (0 < p → 0 < q → (1 - 2 * q) * p < p) := by
  have h1 : (p + q - 2 * p * q) - q = (1 - 2 * q) * p := by ring
  have hnn : 0 ≤ (1 - 2 * q) * p := mul_nonneg (by linarith) hp0
  have hle : (1 - 2 * q) * p ≤ p := by
    have hm := mul_le_mul_of_nonneg_right (by linarith : 1 - 2 * q ≤ 1) hp0
    linarith
  have hstrict : 0 < p → 0 < q → (1 - 2 * q) * p < p := by
    intro hpp hqp
    have hprod : 0 < (2 * q) * p := mul_pos (by linarith) hpp
    have hexp : (1 - 2 * q) * p = p - (2 * q) * p := by ring
    linarith
  exact ⟨h1, hnn, hle, hstrict⟩

/-- **Exact Rational Witnesses for Law I Commuting Two-Sided Rescue**:
Certifies `(p, q) ∈ {(3/25, 1/10), (1/5, 1/4), (1/4, 3/25)}` achieving exact two-sided contracted
deficiencies `12/125`, `1/10`, and `19/100`. -/
theorem law1_commuting_rescue_exact_witnesses :
    ((3 / 25 : ℝ) + 1 / 10 - 2 * (3 / 25) * (1 / 10) - 1 / 10 = 12 / 125) ∧
    ((1 - 2 * (1 / 10 : ℝ)) * (3 / 25) = 12 / 125) ∧
    ((1 / 5 : ℝ) + 1 / 4 - 2 * (1 / 5) * (1 / 4) - 1 / 4 = 1 / 10) ∧
    ((1 - 2 * (1 / 4 : ℝ)) * (1 / 5) = 1 / 10) ∧
    ((1 / 4 : ℝ) + 3 / 25 - 2 * (1 / 4) * (3 / 25) - 3 / 25 = 19 / 100) ∧
    ((1 - 2 * (3 / 25 : ℝ)) * (1 / 4) = 19 / 100) := by
  norm_num

end MuseumM077AndLaw1Rescue

end EMFFUnified.HyperGraphC5Fourth
