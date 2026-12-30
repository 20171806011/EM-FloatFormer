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
# UMT-2 Chapter 4 Part 2: Grid Rounding, Rate Scaling & PermTest Compiler
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Section 3: Unconditional Bounded-Alphabet Decidability & PermTest Compiler -/

section GridRounding

/-- §18.6 Sup-norm price-perturbation Lipschitz bound for `R_J`. -/
theorem price_perturbation_R_J_lip (T₁ T₂ : LossTable) (hX : T₁.X = T₂.X)
    (hQ : T₁.Q = T₂.Q) (hA : T₁.A = T₂.A) {D : ℚ} (hD0 : 0 < D) (hD1 : D ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hc : ∀ (x : Fin T₁.X) (q : Fin T₁.Q) (a : Fin T₁.A),
      |(T₁.c x q a : ℝ) - (T₂.c (Fin.cast hX x) (Fin.cast hQ q) (Fin.cast hA a) : ℝ)| ≤ δ) :
    |R_J T₁ D hD0.le - R_J T₂ D hD0.le| ≤ (δ / (D : ℝ)) * log2 (T₁.X : ℝ) := by
  have hD0R : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD0
  have hlog_nn : 0 ≤ log2 (T₁.X : ℝ) := log2_nonneg (by exact_mod_cast T₁.hX)
  have hord1 := rate_ordering_and_fekete T₁ D hD0.le hD1
  have hord2 := rate_ordering_and_fekete T₂ D hD0.le hD1
  have hR1_nn : 0 ≤ R_J T₁ D hD0.le := hord1.1
  have hR1_le : R_J T₁ D hD0.le ≤ log2 (T₁.X : ℝ) :=
    le_trans hord1.2.1 (le_trans hord1.2.2.1 hord1.2.2.2)
  have hR2_nn : 0 ≤ R_J T₂ D hD0.le := hord2.1
  have hR2_le : R_J T₂ D hD0.le ≤ log2 (T₁.X : ℝ) := by
    have := le_trans hord2.2.1 (le_trans hord2.2.2.1 hord2.2.2.2)
    rwa [← hX] at this
  by_cases hbig : (D : ℝ) ≤ δ
  · have h1 : 1 ≤ δ / (D : ℝ) := (one_le_div hD0R).mpr hbig
    have habs : |R_J T₁ D hD0.le - R_J T₂ D hD0.le| ≤ log2 (T₁.X : ℝ) := by
      rw [abs_sub_le_iff]
      constructor <;> linarith
    calc
      |R_J T₁ D hD0.le - R_J T₂ D hD0.le| ≤ log2 (T₁.X : ℝ) := habs
      _ = 1 * log2 (T₁.X : ℝ) := (one_mul _).symm
      _ ≤ (δ / (D : ℝ)) * log2 (T₁.X : ℝ) := mul_le_mul_of_nonneg_right h1 hlog_nn
  · have hδ_lt_D : δ < (D : ℝ) := lt_of_not_ge hbig
    have hone_side : ∀ (U₁ U₂ : LossTable) (hXU : U₁.X = U₂.X) (hQU : U₁.Q = U₂.Q)
        (hAU : U₁.A = U₂.A),
        (∀ x q a, |(U₁.c x q a : ℝ) -
          (U₂.c (Fin.cast hXU x) (Fin.cast hQU q) (Fin.cast hAU a) : ℝ)| ≤ δ) →
        R_J U₂ D hD0.le - R_J U₁ D hD0.le ≤ (δ / (D : ℝ)) * log2 (U₁.X : ℝ) := by
      intro U₁ U₂ hXU hQU hAU hcU
      by_contra hbad
      push Not at hbad
      let excess : ℝ := (R_J U₂ D hD0.le - R_J U₁ D hD0.le) - (δ / (D : ℝ)) * log2 (U₁.X : ℝ)
      have hexcess_pos : 0 < excess := sub_pos.mpr hbad
      have hlogU_nn : 0 ≤ log2 (U₁.X : ℝ) := log2_nonneg (by exact_mod_cast U₁.hX)
      let ε : ℝ := excess * (D : ℝ) / (2 * (log2 (U₁.X : ℝ) + 1))
      have hε_pos : 0 < ε := by positivity
      obtain ⟨δq, hδq_gt, hδq_lt⟩ := exists_rat_btwn
        (show δ < min (D : ℝ) (δ + ε) from lt_min hδ_lt_D (by linarith))
      have hδq_lt_D : δq < D := Rat.cast_lt.mp (lt_of_lt_of_le hδq_lt (min_le_left _ _))
      have hδq_nn : 0 ≤ δq := Rat.cast_nonneg.mp (le_trans hδ0 hδq_gt.le)
      have hD_sub_pos : 0 < D - δq := sub_pos.mpr hδq_lt_D
      have hK_le : ∀ b : ℕ+, K_J U₂ b D hD0.le ≤ K_J U₁ b (D - δq) hD_sub_pos.le := by
        intro b
        refine K_J_le_of_cost_shift U₁ U₂ hXU hQU hAU hD_sub_pos.le hD0.le (fun x q a => ?_) b
        have hc1 := (abs_sub_le_iff.mp (hcU x q a)).2
        have heq : (D : ℝ) - ((D - δq : ℚ) : ℝ) = (δq : ℝ) := by push_cast; ring
        rw [heq]
        linarith
      have hR_le_sub : R_J U₂ D hD0.le ≤ R_J U₁ (D - δq) hD_sub_pos.le := by
        unfold R_J
        refine le_ciInf (fun b => ?_)
        have h1 : R_J U₂ D hD0.le ≤ log2 (K_J U₂ b D hD0.le : ℝ) / (b.1 : ℝ) := by
          unfold R_J
          refine ciInf_le ⟨0, by
            rintro _ ⟨b', rfl⟩
            exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one U₂ b' D hD0.le))
              (Nat.cast_nonneg _)⟩ b
        have hK_pos : (0 : ℝ) < (K_J U₂ b D hD0.le : ℝ) :=
          Nat.cast_pos.mpr (K_J_ge_one U₂ b D hD0.le)
        have hlogK := log2_le_log2 hK_pos (Nat.cast_le.mpr (hK_le b))
        have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
        exact le_trans h1 (div_le_div_of_nonneg_right hlogK hb_pos.le)
      let lam : ℚ := δq / D
      have hlam0 : 0 ≤ lam := div_nonneg hδq_nn hD0.le
      have hlam1 : lam ≤ 1 := (div_le_one hD0).mpr hδq_lt_D.le
      have hmix : lam * 0 + (1 - lam) * D = D - δq := by
        dsimp [lam]
        have hDne : D ≠ 0 := hD0.ne'
        field_simp [hDne]
        ring
      have hconv := R_J_time_sharing_convex U₁ 0 D lam le_rfl hD0.le hlam0 hlam1
      have hR_eq : R_J U₁ (lam * 0 + (1 - lam) * D)
          (add_nonneg (mul_nonneg hlam0 le_rfl)
            (mul_nonneg (sub_nonneg.mpr hlam1) hD0.le)) =
          R_J U₁ (D - δq) hD_sub_pos.le := by
        congr 1
      rw [hR_eq] at hconv
      have hordU0 := rate_ordering_and_fekete U₁ 0 le_rfl zero_le_one
      have hR0_le : R_J U₁ 0 le_rfl ≤ log2 (U₁.X : ℝ) :=
        le_trans hordU0.2.1 (le_trans hordU0.2.2.1 hordU0.2.2.2)
      have hordUD := rate_ordering_and_fekete U₁ D hD0.le hD1
      have hRD_nn : 0 ≤ R_J U₁ D hD0.le := hordUD.1
      have hlam_cast : (lam : ℝ) = (δq : ℝ) / (D : ℝ) := by simp [lam]
      have h1mlam_le : ((1 - lam : ℚ) : ℝ) ≤ 1 := by
        have : 1 - lam ≤ 1 := by linarith
        simpa using (Rat.cast_le (K := ℝ)).mpr this
      have hconv_bound : R_J U₁ (D - δq) hD_sub_pos.le ≤
          ((δq : ℝ) / (D : ℝ)) * log2 (U₁.X : ℝ) + R_J U₁ D hD0.le := by
        calc
          R_J U₁ (D - δq) hD_sub_pos.le
              ≤ (lam : ℝ) * R_J U₁ 0 le_rfl + ((1 - lam : ℚ) : ℝ) * R_J U₁ D hD0.le := hconv
          _ ≤ ((δq : ℝ) / (D : ℝ)) * log2 (U₁.X : ℝ) + 1 * R_J U₁ D hD0.le := by
                rw [hlam_cast]
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hR0_le
                    (div_nonneg (Rat.cast_nonneg.mpr hδq_nn) hD0R.le))
                  (mul_le_mul_of_nonneg_right h1mlam_le hRD_nn)
          _ = ((δq : ℝ) / (D : ℝ)) * log2 (U₁.X : ℝ) + R_J U₁ D hD0.le := by rw [one_mul]
      have hδq_lt_eps : (δq : ℝ) < δ + ε := lt_of_lt_of_le hδq_lt (min_le_right _ _)
      have hε_bound : (ε / (D : ℝ)) * log2 (U₁.X : ℝ) < excess := by
        dsimp [ε]
        have hpos1 : 0 < log2 (U₁.X : ℝ) + 1 := by linarith
        have h1 : log2 (U₁.X : ℝ) / (log2 (U₁.X : ℝ) + 1) < 1 :=
          (div_lt_one hpos1).mpr (by linarith)
        calc
          (excess * (D : ℝ) / (2 * (log2 (U₁.X : ℝ) + 1)) / (D : ℝ)) * log2 (U₁.X : ℝ)
              = (excess / 2) * (log2 (U₁.X : ℝ) / (log2 (U₁.X : ℝ) + 1)) := by
                field_simp [hD0R.ne', hpos1.ne']
          _ ≤ (excess / 2) * 1 := mul_le_mul_of_nonneg_left h1.le (by positivity)
          _ < excess := by linarith
      have hstep1 : ((δq : ℝ) / (D : ℝ)) * log2 (U₁.X : ℝ) ≤
          ((δ + ε) / (D : ℝ)) * log2 (U₁.X : ℝ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδq_lt_eps.le hD0R.le) hlogU_nn
      have hstep2 : ((δ + ε) / (D : ℝ)) * log2 (U₁.X : ℝ) =
          (δ / (D : ℝ)) * log2 (U₁.X : ℝ) + (ε / (D : ℝ)) * log2 (U₁.X : ℝ) := by ring
      dsimp [excess] at hε_bound
      linarith
    have hside1 := hone_side T₁ T₂ hX hQ hA hc
    have hside2 := hone_side T₂ T₁ hX.symm hQ.symm hA.symm (fun x q a => by
      have hc' := hc (Fin.cast hX.symm x) (Fin.cast hQ.symm q) (Fin.cast hA.symm a)
      have h1 : Fin.cast hX (Fin.cast hX.symm x) = x := by ext; rfl
      have h2 : Fin.cast hQ (Fin.cast hQ.symm q) = q := by ext; rfl
      have h3 : Fin.cast hA (Fin.cast hA.symm a) = a := by ext; rfl
      rw [h1, h2, h3, abs_sub_comm] at hc'
      exact hc')
    rw [← hX] at hside2
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩

/-- Uniform finite-grid cost rounding `⌊N * c⌋ / N`. -/
def gridRoundCost (N : ℕ) (c : ℚ) : ℚ :=
  (((c.num.natAbs * N) / c.den : ℕ) : ℚ) / (N : ℚ)

lemma gridRoundCost_zero (N : ℕ) : gridRoundCost N 0 = 0 := by
  simp [gridRoundCost]

lemma gridRoundCost_bounds {N : ℕ} (hN : 0 < N) {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ gridRoundCost N c ∧ gridRoundCost N c ≤ 1 ∧ |c - gridRoundCost N c| ≤ 1 / (N : ℚ) := by
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hden_pos : (0 : ℚ) < (c.den : ℚ) := Nat.cast_pos.mpr c.den_pos
  have hnum_nn : 0 ≤ c.num := Rat.num_nonneg.mpr hc0
  have hnum_eq : (c.num.natAbs : ℚ) = (c.num : ℚ) := by
    have hZ : (c.num.natAbs : ℤ) = c.num := Int.natAbs_of_nonneg hnum_nn
    rw [← Int.cast_natCast, hZ]
  have hc_eq : c = (c.num.natAbs : ℚ) / (c.den : ℚ) := by
    rw [hnum_eq, Rat.num_div_den]
  have hdiv_le :
      ((c.num.natAbs * N / c.den : ℕ) : ℚ) * (c.den : ℚ) ≤ (c.num.natAbs : ℚ) * (N : ℚ) := by
    have hnat : (c.num.natAbs * N / c.den) * c.den ≤ c.num.natAbs * N :=
      Nat.div_mul_le_self _ _
    exact_mod_cast hnat
  have hle_c : gridRoundCost N c ≤ c := by
    dsimp [gridRoundCost]
    rw [div_le_iff₀ hN_pos]
    conv_rhs => rw [hc_eq]
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    exact hdiv_le
  have hc_lt : c < gridRoundCost N c + 1 / (N : ℚ) := by
    dsimp [gridRoundCost]
    have hnat : c.num.natAbs * N < (c.num.natAbs * N / c.den + 1) * c.den := by
      have hdm := Nat.div_add_mod (c.num.natAbs * N) c.den
      have hmod := Nat.mod_lt (c.num.natAbs * N) c.den_pos
      nlinarith
    have hQ : (c.num.natAbs : ℚ) * (N : ℚ) <
        ((c.num.natAbs * N / c.den : ℕ) + 1 : ℚ) * (c.den : ℚ) := by
      exact_mod_cast hnat
    rw [← add_div]
    conv_lhs => rw [hc_eq]
    rw [div_lt_div_iff₀ hden_pos hN_pos]
    exact hQ
  have hnn : 0 ≤ gridRoundCost N c := by
    dsimp [gridRoundCost]
    positivity
  refine ⟨hnn, le_trans hle_c hc1, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hle_c)]
  linarith

/-- Grid-rounded finite-alphabet `LossTable`. -/
def gridLossTable (T : LossTable) (N : ℕ) (hN : 0 < N) : LossTable where
  X := T.X
  Q := T.Q
  A := T.A
  hX := T.hX
  hQ := T.hQ
  hA := T.hA
  c := fun x q a => gridRoundCost N (T.c x q a)
  h_bounds := fun x q a =>
    let hb := gridRoundCost_bounds hN (T.h_bounds x q a).1 (T.h_bounds x q a).2
    ⟨hb.1, hb.2.1⟩
  h_row_min := fun x q => by
    obtain ⟨a0, ha0⟩ := T.h_row_min x q
    exact ⟨a0, by simp [ha0, gridRoundCost_zero]⟩

/-- §18.6 Finite-grid rounding error bound for `R_J`. -/
theorem finite_grid_rounding_error (T : LossTable) {N : ℕ} (hN : 0 < N)
    {D : ℚ} (hD0 : 0 < D) (hD1 : D ≤ 1) :
    |R_J T D hD0.le - R_J (gridLossTable T N hN) D hD0.le| ≤
      (1 / ((N : ℝ) * (D : ℝ))) * log2 (T.X : ℝ) := by
  have hlip := price_perturbation_R_J_lip T (gridLossTable T N hN) rfl rfl rfl hD0 hD1
    (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)) (fun x q a => by
      have hb := (gridRoundCost_bounds hN (T.h_bounds x q a).1 (T.h_bounds x q a).2).2.2
      have hbR : |(T.c x q a : ℝ) - (gridRoundCost N (T.c x q a) : ℝ)| ≤ 1 / (N : ℝ) := by
        have hR := (Rat.cast_le (K := ℝ)).mpr hb
        rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hR
        exact hR
      simpa [gridLossTable] using hbR)
  have heq : ((1 / (N : ℝ)) / (D : ℝ)) = 1 / ((N : ℝ) * (D : ℝ)) := by
    rw [div_div]
  rwa [heq] at hlip

/-- Bisimulation invariance of `R_J` when two `LossTable`s induce the same question row-sets. -/
theorem R_J_eq_of_rowSet_eq (T₁ T₂ : LossTable) (hX : T₁.X = T₂.X) (D : ℚ) (hD0 : 0 ≤ D)
    (h12 : ∀ q₁ : Fin T₁.Q, ∃ q₂ : Fin T₂.Q, ∀ a₂ : Fin T₂.A, ∃ a₁ : Fin T₁.A,
      ∀ x : Fin T₁.X, T₁.c x q₁ a₁ = T₂.c (Fin.cast hX x) q₂ a₂)
    (h21 : ∀ q₂ : Fin T₂.Q, ∃ q₁ : Fin T₁.Q, ∀ a₁ : Fin T₁.A, ∃ a₂ : Fin T₂.A,
      ∀ x : Fin T₁.X, T₂.c (Fin.cast hX x) q₂ a₂ = T₁.c x q₁ a₁) :
    R_J T₁ D hD0 = R_J T₂ D hD0 := by
  classical
  have hK_le : ∀ (U₁ U₂ : LossTable) (hXU : U₁.X = U₂.X),
      (∀ q₂ : Fin U₂.Q, ∃ q₁ : Fin U₁.Q, ∀ a₁ : Fin U₁.A, ∃ a₂ : Fin U₂.A,
        ∀ x : Fin U₁.X, U₂.c (Fin.cast hXU x) q₂ a₂ = U₁.c x q₁ a₁) →
      ∀ b : ℕ+, K_J U₂ b D hD0 ≤ K_J U₁ b D hD0 := by
    intro U₁ U₂ hXU hsim b
    obtain ⟨hKle, hK1, cov, hcov, hfeas⟩ := K_J_spec U₁ b D hD0
    let K := K_J U₁ b D hD0
    let eX : Word U₁.X b.1 ≃ Word U₂.X b.1 :=
      { toFun := fun u i => Fin.cast hXU (u i)
        invFun := fun v i => Fin.cast hXU.symm (v i)
        left_inv := fun u => funext (fun i => by ext; rfl)
        right_inv := fun v => funext (fun i => by ext; rfl) }
    let cov₂ : Fin K → Finset (Word U₂.X b.1) := fun k => (cov k).image eX
    have hcov₂ : ∀ u₂ : Word U₂.X b.1, ∃ k : Fin K, u₂ ∈ cov₂ k := by
      intro u₂
      obtain ⟨k, hk⟩ := hcov (eX.symm u₂)
      exact ⟨k, Finset.mem_image.mpr ⟨eX.symm u₂, hk, eX.apply_symm_apply u₂⟩⟩
    let qPull : Fin U₂.Q → Fin U₁.Q := fun q₂ => Classical.choose (hsim q₂)
    let aPush : ∀ q₂ : Fin U₂.Q, Fin U₁.A → Fin U₂.A := fun q₂ a₁ =>
      Classical.choose ((Classical.choose_spec (hsim q₂)) a₁)
    have haPush_eq : ∀ q₂ a₁ x,
        U₂.c (Fin.cast hXU x) q₂ (aPush q₂ a₁) = U₁.c x (qPull q₂) a₁ := fun q₂ a₁ x =>
      Classical.choose_spec ((Classical.choose_spec (hsim q₂)) a₁) x
    have hfeas₂ : ∀ k : Fin K, ∃ dec : JDecoder U₂ b.1, IsJFeasible U₂ b D (cov₂ k) dec := by
      intro k
      obtain ⟨dec₁, hdec₁⟩ := hfeas k
      let dec₂ : JDecoder U₂ b.1 := fun q₂ i =>
        { probs := fun a₂ => ∑ a₁ : Fin U₁.A,
            if aPush (q₂ i) a₁ = a₂ then (dec₁ (fun j => qPull (q₂ j)) i).probs a₁ else 0
          nonneg := fun a₂ => Finset.sum_nonneg (fun a₁ _ => by
            split_ifs
            · exact (dec₁ _ i).nonneg a₁
            · exact le_rfl)
          sum_one := by
            rw [Finset.sum_comm]
            calc
              ∑ a₁ : Fin U₁.A, ∑ a₂ : Fin U₂.A,
                  (if aPush (q₂ i) a₁ = a₂ then (dec₁ (fun j => qPull (q₂ j)) i).probs a₁ else 0)
                  = ∑ a₁ : Fin U₁.A, (dec₁ (fun j => qPull (q₂ j)) i).probs a₁ :=
                    Finset.sum_congr rfl (fun a₁ _ => by simp)
              _ = 1 := (dec₁ _ i).sum_one }
      refine ⟨dec₂, fun u₂ hu₂ q₂ => ?_⟩
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hu₂
      have h1 := hdec₁ u₁ hu₁ (fun j => qPull (q₂ j))
      have heq : ∑ i : Fin b.1, ∑ a₂ : Fin U₂.A,
            (dec₂ q₂ i).probs a₂ * (U₂.c ((eX u₁) i) (q₂ i) a₂ : ℝ) =
          ∑ i : Fin b.1, ∑ a₁ : Fin U₁.A,
            (dec₁ (fun j => qPull (q₂ j)) i).probs a₁ *
              (U₁.c (u₁ i) (qPull (q₂ i)) a₁ : ℝ) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp [dec₂]
        calc
          ∑ a₂ : Fin U₂.A, (∑ a₁ : Fin U₁.A,
              if aPush (q₂ i) a₁ = a₂ then (dec₁ (fun j => qPull (q₂ j)) i).probs a₁ else 0) *
                (U₂.c ((eX u₁) i) (q₂ i) a₂ : ℝ)
              = ∑ a₂ : Fin U₂.A, ∑ a₁ : Fin U₁.A,
                  (if aPush (q₂ i) a₁ = a₂ then
                    (dec₁ (fun j => qPull (q₂ j)) i).probs a₁ *
                      (U₂.c ((eX u₁) i) (q₂ i) a₂ : ℝ) else 0) := by
                refine Finset.sum_congr rfl (fun a₂ _ => ?_)
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun a₁ _ => by
                  by_cases h : aPush (q₂ i) a₁ = a₂ <;> simp [h])
          _ = ∑ a₁ : Fin U₁.A, ∑ a₂ : Fin U₂.A,
                (if aPush (q₂ i) a₁ = a₂ then
                  (dec₁ (fun j => qPull (q₂ j)) i).probs a₁ *
                    (U₂.c ((eX u₁) i) (q₂ i) a₂ : ℝ) else 0) := Finset.sum_comm
          _ = ∑ a₁ : Fin U₁.A, (dec₁ (fun j => qPull (q₂ j)) i).probs a₁ *
                (U₂.c ((eX u₁) i) (q₂ i) (aPush (q₂ i) a₁) : ℝ) :=
              Finset.sum_congr rfl (fun a₁ _ => by simp)
          _ = ∑ a₁ : Fin U₁.A, (dec₁ (fun j => qPull (q₂ j)) i).probs a₁ *
                (U₁.c (u₁ i) (qPull (q₂ i)) a₁ : ℝ) := by
              refine Finset.sum_congr rfl (fun a₁ _ => ?_)
              dsimp [eX]
              rw [haPush_eq (q₂ i) a₁ (u₁ i)]
      exact le_trans (le_of_eq heq) h1
    have hcov_spec : K ≤ U₂.X ^ b.1 ∨ K_J U₂ b D hD0 ≤ K := by
      rw [← hXU]
      exact Or.inl hKle
    have hJcov : HasJCoverSize U₂ b D K := ⟨hK1, cov₂, hcov₂, hfeas₂⟩
    rcases hcov_spec with hle | hdone
    · exact Nat.find_min' (exists_exact_J_cover U₂ b D hD0) ⟨hXU ▸ hle, hJcov⟩
    · exact hdone
  have h12_K : ∀ b : ℕ+, K_J T₂ b D hD0 ≤ K_J T₁ b D hD0 := hK_le T₁ T₂ hX h21
  have h21_K : ∀ b : ℕ+, K_J T₁ b D hD0 ≤ K_J T₂ b D hD0 :=
    hK_le T₂ T₁ hX.symm (fun q₁ => by
      obtain ⟨q₂, hq₂⟩ := h12 q₁
      refine ⟨q₂, fun a₂ => ?_⟩
      obtain ⟨a₁, ha₁⟩ := hq₂ a₂
      refine ⟨a₁, fun x => ?_⟩
      have h1 := ha₁ (Fin.cast hX.symm x)
      have hcast : Fin.cast hX (Fin.cast hX.symm x) = x := by ext; rfl
      rw [hcast] at h1
      exact h1)
  have hK_eq : ∀ b : ℕ+, K_J T₁ b D hD0 = K_J T₂ b D hD0 := fun b =>
    le_antisymm (h21_K b) (h12_K b)
  unfold R_J
  congr 1
  ext v
  simp [hK_eq]

/-- Integer grid coordinate of a `RatRep` entry in `[0, 1]` at resolution `N`. -/
def gridCostNat (N : ℕ) (r : RatRep) : ℕ :=
  (r.2.1 * N) / r.2.2

/-- Base-`(N + 1)` row code of `(q, a)` inside `LossTableData d`. -/
def tableRowCode (d : LossTableData) (N q a : ℕ) : ℕ :=
  sumRange d.1 (fun x => gridCostNat N (tableDataCost d x q a) * (N + 1) ^ x)

/-- Bitmask of distinct row codes present at question `q`. -/
def tableQuestionMask (d : LossTableData) (N q : ℕ) : ℕ :=
  sumRange ((N + 1) ^ d.1) (fun k =>
    if anyRange d.2.2.1 (fun a => decide (tableRowCode d N q a = k)) then 2 ^ k else 0)

private lemma primrec_tableRowCode_of {α : Type*} [Primcodable α]
    (N : ℕ) {fd : α → LossTableData} {fq fa : α → ℕ}
    (hfd : Primrec fd) (hfq : Primrec fq) (hfa : Primrec fa) :
    Primrec (fun u => tableRowCode (fd u) N (fq u) (fa u)) := by
  unfold tableRowCode
  have hd_X : Primrec (fun d : LossTableData => d.1) := Primrec.fst
  refine primrec_sumRange (hd_X.comp hfd) (Primrec₂.mk ?_)
  have hcost := primrec_tableDataCost.comp
    (Primrec.pair (hfd.comp Primrec.fst)
      (Primrec.pair Primrec.snd
        (Primrec.pair (hfq.comp Primrec.fst) (hfa.comp Primrec.fst))))
  have hg := Primrec.nat_div.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp hcost))
      (Primrec.const N : Primrec (fun _ : α × ℕ => N)))
    (Primrec.snd.comp (Primrec.snd.comp hcost))
  have hpow := primrec_nat_pow.comp
    (Primrec.const (N + 1) : Primrec (fun _ : α × ℕ => N + 1)) Primrec.snd
  exact Primrec.nat_mul.comp hg hpow

private lemma primrec_tableQuestionMask_of {α : Type*} [Primcodable α]
    (N : ℕ) {fd : α → LossTableData} {fq : α → ℕ}
    (hfd : Primrec fd) (hfq : Primrec fq) :
    Primrec (fun a => tableQuestionMask (fd a) N (fq a)) := by
  unfold tableQuestionMask
  have hd_X : Primrec (fun d : LossTableData => d.1) := Primrec.fst
  have hd_A : Primrec (fun d : LossTableData => d.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  refine primrec_sumRange (primrec_nat_pow.comp (Primrec.const (N + 1)) (hd_X.comp hfd))
    (Primrec₂.mk ?_)
  have hlen : Primrec (fun u : α × ℕ => (fd u.1).2.2.1) := hd_A.comp (hfd.comp Primrec.fst)
  have hud : Primrec (fun w : (α × ℕ) × ℕ => fd w.1.1) := hfd.comp (Primrec.fst.comp Primrec.fst)
  have huq : Primrec (fun w : (α × ℕ) × ℕ => fq w.1.1) := hfq.comp (Primrec.fst.comp Primrec.fst)
  have hrow := primrec_tableRowCode_of N hud huq Primrec.snd
  have huk : Primrec (fun w : (α × ℕ) × ℕ => w.1.2) := Primrec.snd.comp Primrec.fst
  have hany : Primrec (fun u : α × ℕ =>
      anyRange (fd u.1).2.2.1 (fun a => decide (tableRowCode (fd u.1) N (fq u.1) a = u.2))) :=
    primrec_anyRange hlen (Primrec₂.mk ((PrimrecRel.decide Primrec.eq).comp hrow huk))
  exact Primrec.ite (Primrec.eq.comp hany (Primrec.const true))
    (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd) (Primrec.const 0)

/-- Canonical grid signature of `LossTableData d` at resolution `N`. -/
def canonGridSig (N : ℕ) (d : LossTableData) : ℕ :=
  let sig := sumRange (2 ^ ((N + 1) ^ d.1)) (fun mask =>
    if anyRange d.2.1 (fun q => decide (tableQuestionMask d N q = mask)) then 2 ^ mask else 0)
  Nat.pair d.1 sig

lemma primrec_canonGridSig (N : ℕ) : Primrec (canonGridSig N) := by
  unfold canonGridSig
  have hd_X : Primrec (fun d : LossTableData => d.1) := Primrec.fst
  have hd_Q : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
  have hterm : Primrec₂ (fun (d : LossTableData) (mask : ℕ) =>
      if anyRange d.2.1 (fun q => decide (tableQuestionMask d N q = mask))
      then 2 ^ mask else 0) := by
    refine Primrec₂.mk ?_
    have hud : Primrec (fun u : (LossTableData × ℕ) × ℕ => u.1.1) := Primrec.fst.comp Primrec.fst
    have hum : Primrec (fun u : (LossTableData × ℕ) × ℕ => u.1.2) := Primrec.snd.comp Primrec.fst
    have hmask := primrec_tableQuestionMask_of N hud Primrec.snd
    have hany : Primrec (fun t : LossTableData × ℕ =>
        anyRange t.1.2.1 (fun q => decide (tableQuestionMask t.1 N q = t.2))) :=
      primrec_anyRange (hd_Q.comp Primrec.fst)
        (Primrec₂.mk ((PrimrecRel.decide Primrec.eq).comp hmask hum))
    exact Primrec.ite (Primrec.eq.comp hany (Primrec.const true))
      (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd) (Primrec.const 0)
  have hsig : Primrec (fun d : LossTableData => sumRange (2 ^ ((N + 1) ^ d.1)) (fun mask =>
      if anyRange d.2.1 (fun q => decide (tableQuestionMask d N q = mask))
      then 2 ^ mask else 0)) :=
    primrec_sumRange
      (primrec_nat_pow.comp (Primrec.const 2) (primrec_nat_pow.comp (Primrec.const (N + 1)) hd_X))
      hterm
  exact Primrec₂.natPair.comp hd_X hsig

lemma sumRange_pow2_lt (K : ℕ) (p : ℕ → Bool) :
    sumRange K (fun k => if p k then 2 ^ k else 0) < 2 ^ K := by
  induction K with
  | zero => simp [sumRange]
  | succ m ih =>
    unfold sumRange at ih ⊢
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    by_cases hm : p m = true
    · simp only [hm, ↓reduceIte]; omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, add_zero]; omega

lemma sumRange_pow2_eq_iff (K : ℕ) (p q : ℕ → Bool) :
    sumRange K (fun k => if p k then 2 ^ k else 0) =
      sumRange K (fun k => if q k then 2 ^ k else 0) →
    ∀ k < K, p k = q k := by
  induction K with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro heq k hk
    unfold sumRange at heq
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton] at heq
    have hlt1 := sumRange_pow2_lt m p
    have hlt2 := sumRange_pow2_lt m q
    have hlast : p m = q m := by
      cases hp : p m <;> cases hq : q m
      · rfl
      · simp [hp, hq] at heq; unfold sumRange at hlt1; omega
      · simp [hp, hq] at heq; unfold sumRange at hlt2; omega
      · rfl
    have hprev : sumRange m (fun j => if p j then 2 ^ j else 0) =
        sumRange m (fun j => if q j then 2 ^ j else 0) := by
      unfold sumRange
      rw [hlast] at heq
      omega
    by_cases hkm : k < m
    · exact ih hprev k hkm
    · have hke : k = m := by omega
      subst hke
      exact hlast


lemma sumRange_pow2_bit (K : ℕ) (p : ℕ → Bool) {k : ℕ} (hk : k < K) :
    (sumRange K (fun j => if p j then 2 ^ j else 0) / 2 ^ k) % 2 = if p k then 1 else 0 := by
  induction K with
  | zero => omega
  | succ m ih =>
    unfold sumRange at ih ⊢
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hlt := sumRange_pow2_lt m p
    unfold sumRange at hlt
    by_cases hkm : k = m
    · subst hkm
      rw [Nat.add_comm, Nat.add_div (pow_pos (by norm_num : 0 < 2) k)]
      have hdiv0 : (List.map (fun j => if p j then 2 ^ j else 0) (List.range k)).sum / 2 ^ k = 0 :=
        Nat.div_eq_of_lt hlt
      have hmod_lt : (List.map (fun j => if p j then 2 ^ j else 0) (List.range k)).sum % 2 ^ k =
          (List.map (fun j => if p j then 2 ^ j else 0) (List.range k)).sum :=
        Nat.mod_eq_of_lt hlt
      have hnot : ¬ (2 ^ k ≤
          (List.map (fun j => if p j then 2 ^ j else 0) (List.range k)).sum) :=
        Nat.not_le.mpr hlt
      by_cases hpk : p k = true
      · simp only [hpk, ↓reduceIte, Nat.div_self (pow_pos (by norm_num : 0 < 2) k),
          Nat.mod_self, add_zero, hdiv0, hmod_lt]
        split_ifs with hbad
        · omega
        · rfl
      · simp [hpk, hdiv0, hmod_lt, hnot]
    · have hkm' : k < m := by omega
      have h2dvd : 2 * 2 ^ k ∣ 2 ^ m := by
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_dvd_pow 2 hkm'
      obtain ⟨q, hq⟩ := h2dvd
      by_cases hpm : p m = true
      · simp only [hpm, ↓reduceIte]
        have hq' : 2 ^ m = 2 ^ k * (2 * q) := by linarith
        rw [hq', Nat.add_mul_div_left _ _ (pow_pos (by norm_num : 0 < 2) k),
          Nat.add_mul_mod_self_left]
        exact ih hkm'
      · simp only [hpm, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih hkm'

private lemma ratRepCanonical_unit_fields {r : RatRep} (hcan : ratRepCanonical r = true)
    (h0 : 0 ≤ ratRepToRat r) (h1 : ratRepToRat r ≤ 1) :
    r.1 = false ∧ 0 < r.2.2 ∧ r.2.1 ≤ r.2.2 ∧
      r.2.1 = (ratRepToRat r).num.natAbs ∧ r.2.2 = (ratRepToRat r).den := by
  have hf := ratRepCanonical_nonneg_fields hcan h0
  have hcan_eq := ratToRatRep_ratRepToRat_of_canonical r hcan
  have hle_num : r.2.1 ≤ r.2.2 := by
    have hdiv_le : (r.2.1 : ℚ) / (r.2.2 : ℚ) ≤ 1 := by
      simpa [ratRepToRat, hf.1, hf.2.ne'] using h1
    have hden_pos : (0 : ℚ) < (r.2.2 : ℚ) := Nat.cast_pos.mpr hf.2
    have hleQ : (r.2.1 : ℚ) ≤ (r.2.2 : ℚ) := (div_le_one hden_pos).mp hdiv_le
    exact_mod_cast hleQ
  have hnum_r : r.2.1 = (ratRepToRat r).num.natAbs := by
    have := congrArg (fun p : RatRep => p.2.1) hcan_eq
    simpa [ratToRatRep] using this.symm
  have hden_r : r.2.2 = (ratRepToRat r).den := by
    have := congrArg (fun p : RatRep => p.2.2) hcan_eq
    simpa [ratToRatRep] using this.symm
  exact ⟨hf.1, hf.2, hle_num, hnum_r, hden_r⟩

lemma tableDataCost_unit_fields {T : LossTable} {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d)
    (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A) :
    let r := tableDataCost d x.1 q.1 a.1
    ratRepCanonical r = true ∧ ratRepToRat r = T.c x q a ∧
    r.1 = false ∧ 0 < r.2.2 ∧ r.2.1 ≤ r.2.2 ∧
    r.2.1 = (T.c x q a).num.natAbs ∧ r.2.2 = (T.c x q a).den := by
  obtain ⟨rs, hdec, hrs_len, hcost⟩ := decodeLossTableData_encodeLossTable T
  rw [hd] at hdec
  simp only [Option.some.injEq] at hdec
  subst hdec
  have hcan : ratRepCanonical (tableDataCost (T.X, T.Q, T.A, rs) x.1 q.1 a.1) = true := by
    have hvalid : validLossTableData (T.X, T.Q, T.A, rs) = true := by
      have hXeq : (Nat.unpair (encodeLossTable T)).1 = T.X := by
        unfold encodeLossTable; rw [Nat.unpair_pair]
      have hQeq : (Nat.unpair (Nat.unpair (encodeLossTable T)).2).1 = T.Q := by
        unfold encodeLossTable; simp only [Nat.unpair_pair]
      have hAeq : (Nat.unpair (Nat.unpair (Nat.unpair (encodeLossTable T)).2).2).1 = T.A := by
        unfold encodeLossTable; simp only [Nat.unpair_pair]
      unfold decodeLossTableData at hd
      dsimp only at hd
      rw [hXeq, hQeq, hAeq] at hd
      cases hrs : decodeRatList
          (decodeNatList (Nat.unpair (Nat.unpair (Nat.unpair (encodeLossTable T)).2).2).2) with
      | none => simp [hrs] at hd
      | some rs' =>
        simp only [hrs] at hd
        by_cases hval : validLossTableData (T.X, T.Q, T.A, rs') = true
        · simp only [hval, ↓reduceIte, Option.some.injEq] at hd
          rw [← hd]
          exact hval
        · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hd
          cases hd
    unfold validLossTableData at hvalid
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
    have hidx : (x.1 * T.Q + q.1) * T.A + a.1 < rs.length := by
      rw [hrs_len, Nat.mul_assoc]
      have h1 : q.1 * T.A + a.1 < T.Q * T.A := by
        have ha : q.1 * T.A + a.1 < (q.1 + 1) * T.A := by nlinarith [a.2]
        have hq : (q.1 + 1) * T.A ≤ T.Q * T.A := Nat.mul_le_mul_right T.A q.2
        linarith
      have h2 : x.1 * (T.Q * T.A) + (q.1 * T.A + a.1) < T.X * (T.Q * T.A) := by
        have hx : (x.1 + 1) * (T.Q * T.A) ≤ T.X * (T.Q * T.A) := Nat.mul_le_mul_right _ x.2
        linarith
      linarith
    have hmem : rs[(x.1 * T.Q + q.1) * T.A + a.1] ∈ rs := List.getElem_mem hidx
    have hget : tableDataCost (T.X, T.Q, T.A, rs) x.1 q.1 a.1 =
        rs[(x.1 * T.Q + q.1) * T.A + a.1] := by
      simp [tableDataCost, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [hget]
    exact (hvalid.1.2 _ hmem).1.1
  have hceq := hcost x q a
  have hb := T.h_bounds x q a
  have hf := ratRepCanonical_unit_fields hcan (by rw [hceq]; exact hb.1) (by rw [hceq]; exact hb.2)
  rw [hceq] at hf
  exact ⟨hcan, hceq, hf⟩

lemma gridCostNat_eq_and_lt {T : LossTable} {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d) {N : ℕ} (_hN : 0 < N)
    (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A) :
    gridCostNat N (tableDataCost d x.1 q.1 a.1) = (T.c x q a).num.natAbs * N / (T.c x q a).den ∧
    gridCostNat N (tableDataCost d x.1 q.1 a.1) < N + 1 := by
  have hf := tableDataCost_unit_fields hd x q a
  have hnum := hf.2.2.2.2.2.1
  have hden := hf.2.2.2.2.2.2
  have hle : (tableDataCost d x.1 q.1 a.1).2.1 ≤ (tableDataCost d x.1 q.1 a.1).2.2 := hf.2.2.2.2.1
  have hden_pos : 0 < (tableDataCost d x.1 q.1 a.1).2.2 := hf.2.2.2.1
  have heq : gridCostNat N (tableDataCost d x.1 q.1 a.1) =
      (T.c x q a).num.natAbs * N / (T.c x q a).den := by
    dsimp [gridCostNat]
    rw [hnum, hden]
  have hlt : gridCostNat N (tableDataCost d x.1 q.1 a.1) < N + 1 := by
    dsimp [gridCostNat]
    rw [Nat.div_lt_iff_lt_mul hden_pos]
    have hmul : (tableDataCost d x.1 q.1 a.1).2.1 * N ≤
        (tableDataCost d x.1 q.1 a.1).2.2 * N := Nat.mul_le_mul_right N hle
    nlinarith
  exact ⟨heq, hlt⟩

lemma tableRowCode_eq_tupleToNat {T : LossTable} {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d) {N : ℕ} (hN : 0 < N)
    (q : Fin T.Q) (a : Fin T.A) :
    tableRowCode d N q.1 a.1 =
      tupleToNat (N + 1) T.X (fun x =>
        ⟨gridCostNat N (tableDataCost d x.1 q.1 a.1),
          (gridCostNat_eq_and_lt hd hN x q a).2⟩) := by
  obtain ⟨rs, hdec, _, _⟩ := decodeLossTableData_encodeLossTable T
  rw [hd] at hdec
  simp only [Option.some.injEq] at hdec
  have hd1 : d.1 = T.X := by rw [hdec]
  unfold tableRowCode tupleToNat
  rw [hd1, sumRange_eq_sum_fin]

lemma tableRowCode_lt {T : LossTable} {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d) {N : ℕ} (hN : 0 < N)
    (q : Fin T.Q) (a : Fin T.A) :
    tableRowCode d N q.1 a.1 < (N + 1) ^ T.X := by
  rw [tableRowCode_eq_tupleToNat hd hN q a]
  exact tupleToNat_lt (Nat.succ_pos N) T.X _

lemma tableQuestionMask_lt {T : LossTable} {d : LossTableData}
    (_hd : decodeLossTableData (encodeLossTable T) = some d) (N q : ℕ) :
    tableQuestionMask d N q < 2 ^ ((N + 1) ^ d.1) :=
  sumRange_pow2_lt ((N + 1) ^ d.1) _

lemma canonGridSig_lt_bound {T : LossTable} {d : LossTableData}
    (hd : decodeLossTableData (encodeLossTable T) = some d) {N m : ℕ} (hm : T.X ≤ m) :
    canonGridSig N d < Nat.pair (m + 1) (2 ^ (2 ^ ((N + 1) ^ m))) + 1 := by
  obtain ⟨rs, hdec, _, _⟩ := decodeLossTableData_encodeLossTable T
  rw [hd] at hdec
  simp only [Option.some.injEq] at hdec
  have hd1 : d.1 = T.X := by rw [hdec]
  unfold canonGridSig
  have hsig_lt : sumRange (2 ^ ((N + 1) ^ d.1)) (fun mask =>
      if anyRange d.2.1 (fun q => decide (tableQuestionMask d N q = mask)) then 2 ^ mask else 0) <
      2 ^ (2 ^ ((N + 1) ^ m)) := by
    have h1 := sumRange_pow2_lt (2 ^ ((N + 1) ^ d.1)) (fun mask =>
      anyRange d.2.1 (fun q => decide (tableQuestionMask d N q = mask)))
    have hpow1 : (N + 1) ^ d.1 ≤ (N + 1) ^ m := by
      rw [hd1]
      exact Nat.pow_le_pow_right (Nat.succ_pos N) hm
    have hpow2 : 2 ^ ((N + 1) ^ d.1) ≤ 2 ^ ((N + 1) ^ m) :=
      Nat.pow_le_pow_right (by norm_num) hpow1
    have hpow3 : 2 ^ (2 ^ ((N + 1) ^ d.1)) ≤ 2 ^ (2 ^ ((N + 1) ^ m)) :=
      Nat.pow_le_pow_right (by norm_num) hpow2
    exact lt_of_lt_of_le h1 hpow3
  have hd_lt : d.1 < m + 1 := by omega
  have hpair_lt : Nat.pair d.1 (sumRange (2 ^ ((N + 1) ^ d.1)) (fun mask =>
      if anyRange d.2.1 (fun q => decide (tableQuestionMask d N q = mask)) then 2 ^ mask else 0)) ≤
      Nat.pair (m + 1) (2 ^ (2 ^ ((N + 1) ^ m))) := by
    have hle1 : d.1 ≤ m + 1 := hd_lt.le
    have hle2 : sumRange (2 ^ ((N + 1) ^ d.1)) (fun mask =>
        if anyRange d.2.1 (fun q => decide (tableQuestionMask d N q = mask)) then 2 ^ mask else 0) ≤
        2 ^ (2 ^ ((N + 1) ^ m)) := hsig_lt.le
    have hmono1 : ∀ {a₁ a₂ b₁ b₂ : ℕ}, a₁ ≤ a₂ → b₁ ≤ b₂ → Nat.pair a₁ b₁ ≤ Nat.pair a₂ b₂ := by
      intro a₁ a₂ b₁ b₂ ha hb
      by_cases h1 : a₁ < b₁ <;> by_cases h2 : a₂ < b₂ <;> simp only [Nat.pair]
      · simp [h1, h2]; nlinarith
      · simp [h1, h2]; nlinarith
      · simp [h1, h2]; nlinarith
      · simp [h1, h2]; nlinarith
    exact hmono1 hle1 hle2
  exact Nat.lt_succ_of_le hpair_lt

theorem R_J_grid_eq_of_canonGridSig_eq (T₁ T₂ : LossTable) {d₁ d₂ : LossTableData}
    (hd1 : decodeLossTableData (encodeLossTable T₁) = some d₁)
    (hd2 : decodeLossTableData (encodeLossTable T₂) = some d₂)
    {N : ℕ} (hN : 0 < N) {D : ℚ} (hD0 : 0 ≤ D)
    (hsig : canonGridSig N d₁ = canonGridSig N d₂) :
    R_J (gridLossTable T₁ N hN) D hD0 = R_J (gridLossTable T₂ N hN) D hD0 := by
  obtain ⟨rs1, hdec1, _, _⟩ := decodeLossTableData_encodeLossTable T₁
  obtain ⟨rs2, hdec2, _, _⟩ := decodeLossTableData_encodeLossTable T₂
  rw [hd1] at hdec1
  rw [hd2] at hdec2
  simp only [Option.some.injEq] at hdec1 hdec2
  have hd1X : d₁.1 = T₁.X := by rw [hdec1]
  have hd1Q : d₁.2.1 = T₁.Q := by rw [hdec1]
  have hd1A : d₁.2.2.1 = T₁.A := by rw [hdec1]
  have hd2X : d₂.1 = T₂.X := by rw [hdec2]
  have hd2Q : d₂.2.1 = T₂.Q := by rw [hdec2]
  have hd2A : d₂.2.2.1 = T₂.A := by rw [hdec2]
  have hpair_eq := Nat.pair_eq_pair.mp hsig
  have hX_d : d₁.1 = d₂.1 := hpair_eq.1
  have hX : (gridLossTable T₁ N hN).X = (gridLossTable T₂ N hN).X := by
    change T₁.X = T₂.X
    rw [← hd1X, ← hd2X, hX_d]
  have hsig_eq :
      sumRange (2 ^ ((N + 1) ^ d₁.1)) (fun mask =>
        if anyRange d₁.2.1 (fun q => decide (tableQuestionMask d₁ N q = mask))
        then 2 ^ mask else 0) =
      sumRange (2 ^ ((N + 1) ^ d₁.1)) (fun mask =>
        if anyRange d₂.2.1 (fun q => decide (tableQuestionMask d₂ N q = mask))
        then 2 ^ mask else 0) := by
    have h := hpair_eq.2
    conv_rhs at h => rw [← hX_d]
    exact h
  have hmask_iff : ∀ mask < 2 ^ ((N + 1) ^ d₁.1),
      anyRange d₁.2.1 (fun q => decide (tableQuestionMask d₁ N q = mask)) =
      anyRange d₂.2.1 (fun q => decide (tableQuestionMask d₂ N q = mask)) :=
    sumRange_pow2_eq_iff (2 ^ ((N + 1) ^ d₁.1)) _ _ hsig_eq
  have hrow_of_mask : ∀ (q₁ : Fin T₁.Q) (q₂ : Fin T₂.Q),
      tableQuestionMask d₁ N q₁.1 = tableQuestionMask d₂ N q₂.1 →
      ∀ a₁ : Fin T₁.A, ∃ a₂ : Fin T₂.A,
        ∀ x : Fin T₁.X,
          (gridLossTable T₂ N hN).c (Fin.cast hX x) q₂ a₂ = (gridLossTable T₁ N hN).c x q₁ a₁ := by
    intro q₁ q₂ hmq a₁
    have hmq' :
        sumRange ((N + 1) ^ d₁.1) (fun k =>
          if anyRange d₁.2.2.1 (fun a => decide (tableRowCode d₁ N q₁.1 a = k)) then 2 ^ k else 0) =
        sumRange ((N + 1) ^ d₁.1) (fun k =>
          if anyRange d₂.2.2.1 (fun a => decide (tableRowCode d₂ N q₂.1 a = k))
          then 2 ^ k else 0) := by
      unfold tableQuestionMask at hmq
      conv_rhs at hmq => rw [← hX_d]
      exact hmq
    have hrow_iff := sumRange_pow2_eq_iff ((N + 1) ^ d₁.1) _ _ hmq'
    have hlt_k : tableRowCode d₁ N q₁.1 a₁.1 < (N + 1) ^ d₁.1 := by
      rw [hd1X]
      exact tableRowCode_lt hd1 hN q₁ a₁
    have hk_eq := hrow_iff (tableRowCode d₁ N q₁.1 a₁.1) hlt_k
    have hlhs_true : anyRange d₁.2.2.1 (fun a =>
        decide (tableRowCode d₁ N q₁.1 a = tableRowCode d₁ N q₁.1 a₁.1)) = true := by
      rw [anyRange_eq_true]
      exact ⟨a₁.1, by rw [hd1A]; exact a₁.2, decide_eq_true rfl⟩
    rw [hlhs_true] at hk_eq
    have hrhs_true : anyRange d₂.2.2.1 (fun a =>
        decide (tableRowCode d₂ N q₂.1 a = tableRowCode d₁ N q₁.1 a₁.1)) = true := hk_eq.symm
    rw [anyRange_eq_true] at hrhs_true
    obtain ⟨a₂_nat, ha2_lt, ha2_eq⟩ := hrhs_true
    rw [hd2A] at ha2_lt
    let a₂ : Fin T₂.A := ⟨a₂_nat, ha2_lt⟩
    refine ⟨a₂, fun x => ?_⟩
    have hcode_eq : tableRowCode d₂ N q₂.1 a₂.1 = tableRowCode d₁ N q₁.1 a₁.1 :=
      of_decide_eq_true ha2_eq
    rw [tableRowCode_eq_tupleToNat hd1 hN q₁ a₁,
      tableRowCode_eq_tupleToNat hd2 hN q₂ a₂] at hcode_eq
    have hdig := congrArg (fun idx => digitAt (N + 1) idx x.1) hcode_eq
    have hdig1 := digitAt_tupleToNat (Nat.succ_pos N) T₁.X
      (fun x' => ⟨gridCostNat N (tableDataCost d₁ x'.1 q₁.1 a₁.1),
        (gridCostNat_eq_and_lt hd1 hN x' q₁ a₁).2⟩) x
    have hdig2 := digitAt_tupleToNat (Nat.succ_pos N) T₂.X
      (fun x' => ⟨gridCostNat N (tableDataCost d₂ x'.1 q₂.1 a₂.1),
        (gridCostNat_eq_and_lt hd2 hN x' q₂ a₂).2⟩) (Fin.cast hX x)
    dsimp only [Fin.cast] at hdig2
    rw [hdig1, hdig2] at hdig
    have hval : gridCostNat N (tableDataCost d₂ x.1 q₂.1 a₂.1) =
        gridCostNat N (tableDataCost d₁ x.1 q₁.1 a₁.1) := hdig
    have hcast1 := (gridCostNat_eq_and_lt hd1 hN x q₁ a₁).1
    have hcast2 := (gridCostNat_eq_and_lt hd2 hN (Fin.cast hX x) q₂ a₂).1
    dsimp only [Fin.cast] at hcast2
    have hnat_eq :
        (T₂.c (Fin.cast hX x) q₂ a₂).num.natAbs * N / (T₂.c (Fin.cast hX x) q₂ a₂).den =
        (T₁.c x q₁ a₁).num.natAbs * N / (T₁.c x q₁ a₁).den := by
      calc
        (T₂.c (Fin.cast hX x) q₂ a₂).num.natAbs * N / (T₂.c (Fin.cast hX x) q₂ a₂).den
            = gridCostNat N (tableDataCost d₂ x.1 q₂.1 a₂.1) := hcast2.symm
        _ = gridCostNat N (tableDataCost d₁ x.1 q₁.1 a₁.1) := hval
        _ = (T₁.c x q₁ a₁).num.natAbs * N / (T₁.c x q₁ a₁).den := hcast1
    dsimp [gridLossTable, gridRoundCost]
    exact congrArg (fun n : ℕ => (n : ℚ) / (N : ℚ)) hnat_eq
  refine R_J_eq_of_rowSet_eq (gridLossTable T₁ N hN) (gridLossTable T₂ N hN) hX D hD0 ?_ ?_
  · intro q₁
    have hlt_m : tableQuestionMask d₁ N q₁.1 < 2 ^ ((N + 1) ^ d₁.1) :=
      tableQuestionMask_lt hd1 N q₁.1
    have heq_m := hmask_iff (tableQuestionMask d₁ N q₁.1) hlt_m
    have hlhs : anyRange d₁.2.1 (fun q =>
        decide (tableQuestionMask d₁ N q = tableQuestionMask d₁ N q₁.1)) = true := by
      rw [anyRange_eq_true]
      exact ⟨q₁.1, by rw [hd1Q]; exact q₁.2, decide_eq_true rfl⟩
    rw [hlhs] at heq_m
    have hrhs : anyRange d₂.2.1 (fun q =>
        decide (tableQuestionMask d₂ N q = tableQuestionMask d₁ N q₁.1)) = true := heq_m.symm
    rw [anyRange_eq_true] at hrhs
    obtain ⟨q₂_nat, hq2_lt, hq2_eq⟩ := hrhs
    rw [hd2Q] at hq2_lt
    let q₂ : Fin T₂.Q := ⟨q₂_nat, hq2_lt⟩
    refine ⟨q₂, fun a₂ => ?_⟩
    have hmq : tableQuestionMask d₂ N q₂.1 = tableQuestionMask d₁ N q₁.1 :=
      of_decide_eq_true hq2_eq
    have hmq'' :
        sumRange ((N + 1) ^ d₂.1) (fun k =>
          if anyRange d₂.2.2.1 (fun a => decide (tableRowCode d₂ N q₂.1 a = k)) then 2 ^ k else 0) =
        sumRange ((N + 1) ^ d₂.1) (fun k =>
          if anyRange d₁.2.2.1 (fun a => decide (tableRowCode d₁ N q₁.1 a = k))
          then 2 ^ k else 0) := by
      unfold tableQuestionMask at hmq
      conv_rhs at hmq => rw [hX_d]
      exact hmq
    have hrow_iff := sumRange_pow2_eq_iff ((N + 1) ^ d₂.1) _ _ hmq''
    have hlt_k : tableRowCode d₂ N q₂.1 a₂.1 < (N + 1) ^ d₂.1 := by
      rw [hd2X]
      exact tableRowCode_lt hd2 hN q₂ a₂
    have hk_eq := hrow_iff (tableRowCode d₂ N q₂.1 a₂.1) hlt_k
    have hlhs_true : anyRange d₂.2.2.1 (fun a =>
        decide (tableRowCode d₂ N q₂.1 a = tableRowCode d₂ N q₂.1 a₂.1)) = true := by
      rw [anyRange_eq_true]
      exact ⟨a₂.1, by rw [hd2A]; exact a₂.2, decide_eq_true rfl⟩
    rw [hlhs_true] at hk_eq
    have hrhs_true : anyRange d₁.2.2.1 (fun a =>
        decide (tableRowCode d₁ N q₁.1 a = tableRowCode d₂ N q₂.1 a₂.1)) = true := hk_eq.symm
    rw [anyRange_eq_true] at hrhs_true
    obtain ⟨a₁_nat, ha1_lt, ha1_eq⟩ := hrhs_true
    rw [hd1A] at ha1_lt
    let a₁ : Fin T₁.A := ⟨a₁_nat, ha1_lt⟩
    refine ⟨a₁, fun x => ?_⟩
    have hcode_eq : tableRowCode d₁ N q₁.1 a₁.1 = tableRowCode d₂ N q₂.1 a₂.1 :=
      of_decide_eq_true ha1_eq
    rw [tableRowCode_eq_tupleToNat hd1 hN q₁ a₁,
      tableRowCode_eq_tupleToNat hd2 hN q₂ a₂] at hcode_eq
    have hdig := congrArg (fun idx => digitAt (N + 1) idx x.1) hcode_eq
    have hdig1 := digitAt_tupleToNat (Nat.succ_pos N) T₁.X
      (fun x' => ⟨gridCostNat N (tableDataCost d₁ x'.1 q₁.1 a₁.1),
        (gridCostNat_eq_and_lt hd1 hN x' q₁ a₁).2⟩) x
    have hdig2 := digitAt_tupleToNat (Nat.succ_pos N) T₂.X
      (fun x' => ⟨gridCostNat N (tableDataCost d₂ x'.1 q₂.1 a₂.1),
        (gridCostNat_eq_and_lt hd2 hN x' q₂ a₂).2⟩) (Fin.cast hX x)
    dsimp only [Fin.cast] at hdig2
    rw [hdig1, hdig2] at hdig
    let x1 : Fin T₁.X := ⟨x.1, x.2⟩
    have hval : gridCostNat N (tableDataCost d₁ x.1 q₁.1 a₁.1) =
        gridCostNat N (tableDataCost d₂ x.1 q₂.1 a₂.1) := hdig
    have hcast1 := (gridCostNat_eq_and_lt hd1 hN x1 q₁ a₁).1
    have hcast2 := (gridCostNat_eq_and_lt hd2 hN (Fin.cast hX x) q₂ a₂).1
    dsimp only [Fin.cast] at hcast2
    have hnat_eq :
        (T₁.c x1 q₁ a₁).num.natAbs * N / (T₁.c x1 q₁ a₁).den =
        (T₂.c (Fin.cast hX x) q₂ a₂).num.natAbs * N / (T₂.c (Fin.cast hX x) q₂ a₂).den := by
      calc
        (T₁.c x1 q₁ a₁).num.natAbs * N / (T₁.c x1 q₁ a₁).den
            = gridCostNat N (tableDataCost d₁ x.1 q₁.1 a₁.1) := hcast1.symm
        _ = gridCostNat N (tableDataCost d₂ x.1 q₂.1 a₂.1) := hval
        _ = (T₂.c (Fin.cast hX x) q₂ a₂).num.natAbs * N /
            (T₂.c (Fin.cast hX x) q₂ a₂).den := hcast2
    dsimp [gridLossTable, gridRoundCost]
    exact congrArg (fun n : ℕ => (n : ℚ) / (N : ℚ)) hnat_eq
  · intro q₂
    have hlt_m : tableQuestionMask d₂ N q₂.1 < 2 ^ ((N + 1) ^ d₁.1) := by
      rw [hX_d]
      exact tableQuestionMask_lt hd2 N q₂.1
    have heq_m := hmask_iff (tableQuestionMask d₂ N q₂.1) hlt_m
    have hrhs : anyRange d₂.2.1 (fun q =>
        decide (tableQuestionMask d₂ N q = tableQuestionMask d₂ N q₂.1)) = true := by
      rw [anyRange_eq_true]
      exact ⟨q₂.1, by rw [hd2Q]; exact q₂.2, decide_eq_true rfl⟩
    rw [hrhs] at heq_m
    have hlhs : anyRange d₁.2.1 (fun q =>
        decide (tableQuestionMask d₁ N q = tableQuestionMask d₂ N q₂.1)) = true := heq_m
    rw [anyRange_eq_true] at hlhs
    obtain ⟨q₁_nat, hq1_lt, hq1_eq⟩ := hlhs
    rw [hd1Q] at hq1_lt
    let q₁ : Fin T₁.Q := ⟨q₁_nat, hq1_lt⟩
    refine ⟨q₁, fun a₁ => ?_⟩
    exact hrow_of_mask q₁ q₂ (of_decide_eq_true hq1_eq) a₁

/-- Canonical deduplicated table at grid resolution `N`: removes duplicate actions and
    questions while preserving `R_J` on `gridLossTable T N hN`. -/
noncomputable def canonDeduplicateTable (T : LossTable) (N : ℕ) (hN : 0 < N) : LossTable := by
  classical
  let d := (decodeLossTableData (encodeLossTable T)).getD (1, 1, 1, [])
  let M_row : ℕ := (N + 1) ^ T.X
  let masks : List ℕ := (List.range (2 ^ M_row)).filter (fun m =>
    anyRange T.Q (fun q => decide (tableQuestionMask d N q = m)))
  let Q' : ℕ := masks.length
  let A' : ℕ := M_row
  have hQ'_pos : 0 < Q' := by
    obtain ⟨rs, hdec, _, _⟩ := decodeLossTableData_encodeLossTable T
    have hd_eq : d = (T.X, T.Q, T.A, rs) := by simp [d, hdec]
    have hm0 : tableQuestionMask d N 0 < 2 ^ M_row := by
      have := tableQuestionMask_lt hdec N 0
      rwa [hd_eq]
    have hmem : tableQuestionMask d N 0 ∈ masks := by
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr hm0, ?_⟩
      rw [anyRange_eq_true]
      exact ⟨0, T.hQ, decide_eq_true rfl⟩
    exact List.length_pos_of_mem hmem
  have hA'_pos : 0 < A' := pow_pos (Nat.succ_pos N) T.X
  let rowVec : ℕ → Fin T.X → ℚ := fun r x =>
    ((digitAt (N + 1) r x.1 : ℕ) : ℚ) / (N : ℚ)
  let pickInMask : ℕ → ℕ := fun m =>
    ((List.range M_row).find? (fun r => decide (0 < (m / 2 ^ r) % 2))).getD 0
  let actualRow : Fin Q' → Fin A' → ℕ := fun q a =>
    let m := masks[q.1]
    if 0 < (m / 2 ^ a.1) % 2 then a.1 else pickInMask m
  refine
    { X := T.X
      Q := Q'
      A := A'
      hX := T.hX
      hQ := hQ'_pos
      hA := hA'_pos
      c := fun x q a => rowVec (actualRow q a) x
      h_bounds := ?_
      h_row_min := ?_ }
  · intro x q a
    dsimp [rowVec]
    have hN_posQ : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN_posQ.le, ?_⟩
    have hdig_lt : digitAt (N + 1) (actualRow q a) x.1 < N + 1 :=
      digitAt_lt (Nat.succ_pos N) _ _
    have hdig_le : digitAt (N + 1) (actualRow q a) x.1 ≤ N := Nat.le_of_lt_succ hdig_lt
    rw [div_le_one hN_posQ]
    exact_mod_cast hdig_le
  · intro x q
    obtain ⟨rs, hdec, _, _⟩ := decodeLossTableData_encodeLossTable T
    have hd_eq : d = (T.X, T.Q, T.A, rs) := by simp [d, hdec]
    have hmem : masks[q.1] ∈ masks := List.getElem_mem q.2
    rw [List.mem_filter] at hmem
    rw [anyRange_eq_true] at hmem
    obtain ⟨q0, hq0_lt, hq0_eq⟩ := hmem.2
    obtain ⟨a0, ha0⟩ := T.h_row_min x ⟨q0, hq0_lt⟩
    let r0 := tableRowCode d N q0 a0.1
    have hr0_lt : r0 < M_row := by
      dsimp [r0]
      rw [hd_eq]
      exact tableRowCode_lt hdec hN ⟨q0, hq0_lt⟩ a0
    have hbit : 0 < (masks[q.1] / 2 ^ r0) % 2 := by
      rw [← of_decide_eq_true hq0_eq]
      unfold tableQuestionMask
      rw [hd_eq]
      have hbit_eq := sumRange_pow2_bit M_row
        (fun k => anyRange T.A (fun a => decide (tableRowCode (T.X, T.Q, T.A, rs) N q0 a = k)))
        hr0_lt
      have hany : anyRange T.A (fun a =>
          decide (tableRowCode (T.X, T.Q, T.A, rs) N q0 a = r0)) = true := by
        rw [anyRange_eq_true]
        refine ⟨a0.1, a0.2, decide_eq_true ?_⟩
        dsimp [r0]
        rw [hd_eq]
      rw [hany] at hbit_eq
      dsimp [M_row] at hbit_eq ⊢
      rw [hbit_eq]
      exact Nat.zero_lt_one
    refine ⟨⟨r0, hr0_lt⟩, ?_⟩
    dsimp [actualRow, rowVec]
    simp only [hbit, ↓reduceIte]
    have hd_r0 : r0 = tableRowCode (T.X, T.Q, T.A, rs) N q0 a0.1 := by dsimp [r0]; rw [hd_eq]
    rw [hd_r0, tableRowCode_eq_tupleToNat hdec hN ⟨q0, hq0_lt⟩ a0,
      digitAt_tupleToNat (Nat.succ_pos N) T.X _ x]
    have hg0 := (gridCostNat_eq_and_lt hdec hN x ⟨q0, hq0_lt⟩ a0).1
    dsimp only
    rw [hg0, ha0]
    simp

theorem R_J_canonDeduplicate (T : LossTable) {N : ℕ} (hN : 0 < N)
    (D : ℚ) (hD0 : 0 ≤ D) :
    R_J (canonDeduplicateTable T N hN) D hD0 = R_J (gridLossTable T N hN) D hD0 := by
  obtain ⟨rs, hdec, _, _⟩ := decodeLossTableData_encodeLossTable T
  let d := (decodeLossTableData (encodeLossTable T)).getD (1, 1, 1, [])
  have hd_eq : d = (T.X, T.Q, T.A, rs) := by simp [d, hdec]
  let M_row : ℕ := (N + 1) ^ T.X
  let masks : List ℕ := (List.range (2 ^ M_row)).filter (fun m =>
    anyRange T.Q (fun q => decide (tableQuestionMask d N q = m)))
  have hbit_iff : ∀ q0 : Fin T.Q, ∀ r : ℕ, r < M_row →
      ((tableQuestionMask d N q0.1 / 2 ^ r) % 2 = 1 ↔
        ∃ a0 : Fin T.A, tableRowCode d N q0.1 a0.1 = r) := by
    intro q0 r hr
    unfold tableQuestionMask
    rw [hd_eq]
    have hbit := sumRange_pow2_bit M_row
      (fun k => anyRange T.A (fun a => decide (tableRowCode (T.X, T.Q, T.A, rs) N q0.1 a = k)))
      hr
    dsimp [M_row] at hbit ⊢
    rw [hbit]
    constructor
    · intro h1
      have hany : anyRange T.A (fun a =>
          decide (tableRowCode (T.X, T.Q, T.A, rs) N q0.1 a = r)) = true := by
        cases h : anyRange T.A (fun a =>
            decide (tableRowCode (T.X, T.Q, T.A, rs) N q0.1 a = r)) with
        | true => rfl
        | false => simp [h] at h1
      rw [anyRange_eq_true] at hany
      obtain ⟨a0, ha0, heq⟩ := hany
      exact ⟨⟨a0, ha0⟩, of_decide_eq_true heq⟩
    · rintro ⟨a0, ha0⟩
      have hany : anyRange T.A (fun a =>
          decide (tableRowCode (T.X, T.Q, T.A, rs) N q0.1 a = r)) = true := by
        rw [anyRange_eq_true]
        exact ⟨a0.1, a0.2, decide_eq_true ha0⟩
      simp [hany]
  have hmatch_row : ∀ (q0 : Fin T.Q) (a0 : Fin T.A) (x : Fin T.X),
      ((digitAt (N + 1) (tableRowCode d N q0.1 a0.1) x.1 : ℕ) : ℚ) / (N : ℚ) =
        (gridLossTable T N hN).c x q0 a0 := by
    intro q0 a0 x
    rw [hd_eq, tableRowCode_eq_tupleToNat hdec hN q0 a0,
      digitAt_tupleToNat (Nat.succ_pos N) T.X _ x]
    dsimp only
    rw [(gridCostNat_eq_and_lt hdec hN x q0 a0).1]
    rfl
  refine R_J_eq_of_rowSet_eq (canonDeduplicateTable T N hN) (gridLossTable T N hN) rfl D hD0 ?_ ?_
  · intro q1
    have hmem : masks[q1.1] ∈ masks := List.getElem_mem q1.2
    rw [List.mem_filter, anyRange_eq_true] at hmem
    obtain ⟨q0_nat, hq0_lt, hq0_eq⟩ := hmem.2
    let q0 : Fin T.Q := ⟨q0_nat, hq0_lt⟩
    refine ⟨q0, fun a0 => ?_⟩
    let r0 := tableRowCode d N q0.1 a0.1
    have hr0_lt : r0 < M_row := by
      dsimp [r0]; rw [hd_eq]; exact tableRowCode_lt hdec hN q0 a0
    have hbit1 : (masks[q1.1] / 2 ^ r0) % 2 = 1 := by
      rw [← of_decide_eq_true hq0_eq]
      exact (hbit_iff q0 r0 hr0_lt).mpr ⟨a0, rfl⟩
    refine ⟨⟨r0, hr0_lt⟩, fun x => ?_⟩
    have h1 : 0 < (masks[q1.1] / 2 ^ r0) % 2 := by omega
    change ((digitAt (N + 1) (if 0 < (masks[q1.1] / 2 ^ r0) % 2 then r0 else _) x.1 : ℕ) : ℚ) /
        (N : ℚ) = (gridLossTable T N hN).c x q0 a0
    simp only [h1, ↓reduceIte]
    exact hmatch_row q0 a0 x
  · intro q0
    have hm_lt : tableQuestionMask d N q0.1 < 2 ^ M_row := by
      have := tableQuestionMask_lt hdec N q0.1
      rwa [hd_eq]
    have hmem : tableQuestionMask d N q0.1 ∈ masks := by
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr hm_lt, ?_⟩
      rw [anyRange_eq_true]
      exact ⟨q0.1, q0.2, decide_eq_true rfl⟩
    obtain ⟨q1_nat, hq1_lt, hq1_eq⟩ := List.mem_iff_getElem.mp hmem
    let q1 : Fin (canonDeduplicateTable T N hN).Q := ⟨q1_nat, hq1_lt⟩
    refine ⟨q1, fun a1 => ?_⟩
    let pickInMask : ℕ → ℕ := fun m =>
      ((List.range M_row).find? (fun r => decide (0 < (m / 2 ^ r) % 2))).getD 0
    let r_act : ℕ := if 0 < (masks[q1.1] / 2 ^ a1.1) % 2 then a1.1 else pickInMask masks[q1.1]
    have hr_act_lt_and_bit : r_act < M_row ∧ (masks[q1.1] / 2 ^ r_act) % 2 = 1 := by
      by_cases ha : 0 < (masks[q1.1] / 2 ^ a1.1) % 2
      · have hmod_lt : (masks[q1.1] / 2 ^ a1.1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        dsimp [r_act]
        simp only [ha, ↓reduceIte]
        exact ⟨a1.2, by omega⟩
      · have h0_lt : ∃ r ∈ List.range M_row, decide (0 < (masks[q1.1] / 2 ^ r) % 2) = true := by
          obtain ⟨a0_ex⟩ := (⟨⟨0, T.hA⟩⟩ : Nonempty (Fin T.A))
          let r0 := tableRowCode d N q0.1 a0_ex.1
          have hr0_lt : r0 < M_row := by
            dsimp [r0]; rw [hd_eq]; exact tableRowCode_lt hdec hN q0 a0_ex
          have hb1 := (hbit_iff q0 r0 hr0_lt).mpr ⟨a0_ex, rfl⟩
          change ∃ r ∈ List.range M_row, decide (0 < (masks[q1_nat] / 2 ^ r) % 2) = true
          rw [hq1_eq]
          exact ⟨r0, List.mem_range.mpr hr0_lt, decide_eq_true (by omega)⟩
        obtain ⟨r_ex, hr_ex_mem, hr_ex_ok⟩ := h0_lt
        have hsome : ∃ r_f, (List.range M_row).find?
            (fun r => decide (0 < (masks[q1.1] / 2 ^ r) % 2)) = some r_f := by
          cases hf : (List.range M_row).find?
              (fun r => decide (0 < (masks[q1.1] / 2 ^ r) % 2)) with
          | none =>
            have hf_none := List.find?_eq_none.mp hf r_ex hr_ex_mem
            rw [hr_ex_ok] at hf_none
            simp at hf_none
          | some rf => exact ⟨rf, rfl⟩
        obtain ⟨rf, hrf⟩ := hsome
        have hrf_mem : rf ∈ List.range M_row := List.mem_of_find?_eq_some hrf
        have hrf_ok : decide (0 < (masks[q1.1] / 2 ^ rf) % 2) = true :=
          List.find?_some (p := fun r => decide (0 < (masks[q1.1] / 2 ^ r) % 2)) hrf
        have hmod_lt : (masks[q1.1] / 2 ^ rf) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hrf_pos : 0 < (masks[q1.1] / 2 ^ rf) % 2 := of_decide_eq_true hrf_ok
        have hpick_eq : pickInMask masks[q1.1] = rf := by
          dsimp [pickInMask]
          rw [hrf]
          rfl
        refine ⟨?_, ?_⟩
        · dsimp [r_act]
          simp only [ha, ↓reduceIte, hpick_eq]
          exact List.mem_range.mp hrf_mem
        · dsimp [r_act]
          simp only [ha, ↓reduceIte, hpick_eq]
          omega
    have hbit_q0 : (tableQuestionMask d N q0.1 / 2 ^ r_act) % 2 = 1 := by
      have hq1' : masks[q1.1] = tableQuestionMask d N q0.1 := hq1_eq
      rw [← hq1']
      exact hr_act_lt_and_bit.2
    obtain ⟨a0, ha0⟩ := (hbit_iff q0 r_act hr_act_lt_and_bit.1).mp hbit_q0
    refine ⟨a0, fun x => ?_⟩
    change (gridLossTable T N hN).c (Fin.cast rfl x) q0 a0 =
      ((digitAt (N + 1) r_act x.1 : ℕ) : ℚ) / (N : ℚ)
    rw [← ha0]
    exact (hmatch_row q0 a0 x).symm

private lemma primrec_tableLookupLt (N : ℕ) (qTable : List RatRep) (r : RatRep) :
    Primrec (fun x => match decodeLossTableData x with
      | none => false
      | some d => ratRepLt (qTable.getD (canonGridSig N d) (false, 0, 1)) r) := by
  have hsome : Primrec₂ (fun (_ : ℕ) (d : LossTableData) =>
      ratRepLt (qTable.getD (canonGridSig N d) (false, 0, 1)) r) := by
    refine Primrec₂.mk ?_
    have hget : Primrec (fun p : ℕ × LossTableData =>
        qTable.getD (canonGridSig N p.2) (false, 0, 1)) :=
      (Primrec.list_getD (false, 0, 1)).comp (Primrec.const qTable)
        ((primrec_canonGridSig N).comp Primrec.snd)
    exact primrec_ratRepLt.comp hget (Primrec.const r)
  have hstep := Primrec.option_casesOn primrec_decodeLossTableData (Primrec.const false) hsome
  exact hstep.of_eq (fun x => by cases decodeLossTableData x <;> rfl)

/-- §18.6 Bounded-alphabet nonuniform decidability (unconditional, no `S`):
    for any fixed alphabet bound `m`, `0 < D ≤ 1`, threshold `r`, and margin `e > 0`,
    there exists a computable decider `ComputableOnLossTable` classifying all `T` with
    `T.X ≤ m` up to `±e`. -/
theorem bounded_alphabet_nonuniform_decidability_core
    (m : ℕ) (hm : 0 < m) (D r e : ℚ) (hD0 : 0 < D) (hD1 : D ≤ 1) (he : 0 < e) :
    ∃ P : LossTable → Prop, ComputableOnLossTable mathlibComputableModel P ∧
      ∀ T : LossTable, T.X ≤ m →
        (R_J T D hD0.le < (r : ℝ) - (e : ℝ) → P T) ∧
        ((r : ℝ) + (e : ℝ) < R_J T D hD0.le → ¬ P T) := by
  classical
  let _ := hm
  let m_eff : ℕ := max m 2
  have hm_eff_pos : 0 < m_eff := lt_of_lt_of_le (by norm_num) (le_max_right m 2)
  have hlog_pos : 0 < log2 (m_eff : ℝ) := by
    have h2 : (2 : ℝ) ≤ (m_eff : ℝ) := by exact_mod_cast le_max_right m 2
    have hlog2 : log2 (2 : ℝ) = 1 := by unfold log2; rw [div_self log_two_pos.ne']
    linarith [log2_le_log2 (by norm_num : (0 : ℝ) < 2) h2]
  have hD0R : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD0
  have he0R : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr he
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * log2 (m_eff : ℝ) / ((D : ℝ) * (e : ℝ)))
  have hN_posR : (0 : ℝ) < (N : ℝ) := by
    have hpos : 0 < 2 * log2 (m_eff : ℝ) / ((D : ℝ) * (e : ℝ)) := by positivity
    linarith
  have hN : 0 < N := by exact_mod_cast hN_posR
  have hN_err : (1 / ((N : ℝ) * (D : ℝ))) * log2 (m_eff : ℝ) < (e : ℝ) / 2 := by
    have h1 := (div_lt_iff₀ (mul_pos hD0R he0R)).mp hN_gt
    rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (mul_pos hN_posR hD0R) (by norm_num)]
    linarith
  let B_bound : ℕ := Nat.pair (m + 1) (2 ^ (2 ^ ((N + 1) ^ m))) + 1
  let inImg : ℕ → Prop := fun s =>
    ∃ T : LossTable, T.X ≤ m ∧ ∃ d, decodeLossTableData (encodeLossTable T) = some d ∧
      canonGridSig N d = s
  have hq_ex : ∀ s : ℕ, ∃ q : ℚ,
      inImg s → ∃ T : LossTable, T.X ≤ m ∧
        (∃ d, decodeLossTableData (encodeLossTable T) = some d ∧ canonGridSig N d = s) ∧
        |R_J (gridLossTable T N hN) D hD0.le - (q : ℝ)| < (e : ℝ) / 2 := by
    intro s
    by_cases hs : inImg s
    · obtain ⟨T, hTm, d, hd, hsig⟩ := hs
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show R_J (gridLossTable T N hN) D hD0.le - (e : ℝ) / 2 <
          R_J (gridLossTable T N hN) D hD0.le + (e : ℝ) / 2 by linarith)
      refine ⟨q, fun _ => ⟨T, hTm, ⟨d, hd, hsig⟩, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩⟩
    · exact ⟨0, fun h => (hs h).elim⟩
  let q_fn : ℕ → ℚ := fun s => Classical.choose (hq_ex s)
  have hq_spec : ∀ s, inImg s → ∃ T : LossTable, T.X ≤ m ∧
      (∃ d, decodeLossTableData (encodeLossTable T) = some d ∧ canonGridSig N d = s) ∧
      |R_J (gridLossTable T N hN) D hD0.le - (q_fn s : ℝ)| < (e : ℝ) / 2 :=
    fun s => Classical.choose_spec (hq_ex s)
  let qTable : List RatRep := (List.range B_bound).map (fun s => ratToRatRep (q_fn s))
  let dec : ℕ → Bool := fun x =>
    match decodeLossTableData x with
    | none => false
    | some d =>
      let s := canonGridSig N d
      ratRepLt (qTable.getD s (false, 0, 1)) (ratToRatRep r)
  have hdec_comp : mathlibComputableModel.ComputablePred1 dec :=
    (primrec_tableLookupLt N qTable (ratToRatRep r)).to_comp
  refine ⟨fun T => dec (encodeLossTable T) = true, ⟨dec, hdec_comp, fun _ => Iff.rfl⟩, ?_⟩
  intro T hTm
  obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T
  let d := (T.X, T.Q, T.A, rs)
  let s := canonGridSig N d
  have hs_lt : s < B_bound := canonGridSig_lt_bound hdec hTm
  have hs_in : inImg s := ⟨T, hTm, d, hdec, rfl⟩
  obtain ⟨T_s, _, ⟨d_s, hd_s, hsig_s⟩, hq_err_s⟩ := hq_spec s hs_in
  have hgrid_eq := R_J_grid_eq_of_canonGridSig_eq T T_s hdec hd_s hN hD0.le hsig_s.symm
  have hround := finite_grid_rounding_error T hN hD0 hD1
  have hlog_le : log2 (T.X : ℝ) ≤ log2 (m_eff : ℝ) := by
    refine log2_le_log2 (Nat.cast_pos.mpr T.hX) ?_
    exact_mod_cast le_trans hTm (le_max_left m 2)
  have hround_e : |R_J T D hD0.le - R_J (gridLossTable T N hN) D hD0.le| < (e : ℝ) / 2 := by
    have hmul : (1 / ((N : ℝ) * (D : ℝ))) * log2 (T.X : ℝ) ≤
        (1 / ((N : ℝ) * (D : ℝ))) * log2 (m_eff : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith
  have htot : |R_J T D hD0.le - (q_fn s : ℝ)| < (e : ℝ) := by
    have htri := abs_sub_le (R_J T D hD0.le) (R_J (gridLossTable T N hN) D hD0.le) (q_fn s : ℝ)
    rw [hgrid_eq] at htri hround_e
    linarith
  have hqTable_get : qTable.getD s (false, 0, 1) = ratToRatRep (q_fn s) := by
    dsimp [qTable]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs_lt]
    rfl
  have hdec_iff : dec (encodeLossTable T) = true ↔ (q_fn s : ℝ) < (r : ℝ) := by
    dsimp [dec]
    rw [hdec]
    change ratRepLt (qTable.getD s (false, 0, 1)) (ratToRatRep r) = true ↔ (q_fn s : ℝ) < (r : ℝ)
    rw [hqTable_get, ratRepLt_iff, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
    exact Rat.cast_lt.symm
  constructor
  · intro hlt
    rw [hdec_iff]
    have := (abs_sub_lt_iff.mp htot).2
    linarith
  · intro hgt
    dsimp only
    rw [hdec_iff]
    have := (abs_sub_lt_iff.mp htot).1
    linarith

/-! ## Section 4: Parallel Products, Margin Amplification & Index Reductions (§7.2, §20) -/

/-- `m`-fold parallel product `LossTable` with coordinate-averaged loss. -/
def parallelProduct (T : LossTable) (m : ℕ+) : LossTable where
  X := T.X ^ m.1
  Q := T.Q ^ m.1
  A := T.A ^ m.1
  hX := pow_pos T.hX m.1
  hQ := pow_pos T.hQ m.1
  hA := pow_pos T.hA m.1
  c := fun x q a =>
    let xv := natToTuple T.hX m.1 x.1
    let qv := natToTuple T.hQ m.1 q.1
    let av := natToTuple T.hA m.1 a.1
    (∑ j : Fin m.1, T.c (xv j) (qv j) (av j)) / (m.1 : ℚ)
  h_bounds := fun x q a => by
    have hm_pos : (0 : ℚ) < (m.1 : ℚ) := Nat.cast_pos.mpr m.2
    refine ⟨div_nonneg (Finset.sum_nonneg (fun j _ => (T.h_bounds _ _ _).1)) hm_pos.le, ?_⟩
    rw [div_le_one hm_pos]
    calc
      ∑ j : Fin m.1, T.c (natToTuple T.hX m.1 x.1 j) (natToTuple T.hQ m.1 q.1 j)
          (natToTuple T.hA m.1 a.1 j)
          ≤ ∑ _j : Fin m.1, (1 : ℚ) := Finset.sum_le_sum (fun j _ => (T.h_bounds _ _ _).2)
      _ = (m.1 : ℚ) := by simp
  h_row_min := fun x q => by
    let xv := natToTuple T.hX m.1 x.1
    let qv := natToTuple T.hQ m.1 q.1
    let av : Fin m.1 → Fin T.A := fun j => Classical.choose (T.h_row_min (xv j) (qv j))
    let aIdx := tupleToNat T.A m.1 av
    have ha_lt : aIdx < T.A ^ m.1 := tupleToNat_lt T.hA m.1 av
    refine ⟨⟨aIdx, ha_lt⟩, ?_⟩
    have hsum0 : ∑ j : Fin m.1, T.c (xv j) (qv j)
        (natToTuple T.hA m.1 aIdx j) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hj_eq : natToTuple T.hA m.1 aIdx j = av j := by
        simpa [aIdx] using congrFun (natToTuple_tupleToNat T.hA m.1 av) j
      rw [hj_eq]
      exact Classical.choose_spec (T.h_row_min (xv j) (qv j))
    dsimp [xv, qv, av] at hsum0 ⊢
    rw [hsum0, zero_div]

def wordProdEquiv (base : ℕ) (hbase : 0 < base) (m b : ℕ) :
    Word (base ^ m) b ≃ Word base (m * b) where
  toFun := fun u k =>
    natToTuple hbase m (u ⟨k.1 / m, Nat.div_lt_of_lt_mul k.2⟩).1
      ⟨k.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hm => by
        have hk0 : k.1 < 0 * b := hm ▸ k.2
        rw [zero_mul] at hk0
        exact absurd hk0 (Nat.not_lt_zero _)))⟩
  invFun := fun v i =>
    ⟨tupleToNat base m (fun j => v ⟨i.1 * m + j.1, by
        have h1 : i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
        have h2 : (i.1 + 1) * m ≤ b * m := Nat.mul_le_mul_right m i.2
        linarith⟩),
      tupleToNat_lt hbase m _⟩
  left_inv := fun u => by
    funext i
    ext
    have h_inner : (fun j : Fin m => natToTuple hbase m
        (u ⟨(i.1 * m + j.1) / m, Nat.div_lt_of_lt_mul (by
          have h1 : i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
          have h2 : (i.1 + 1) * m ≤ b * m := Nat.mul_le_mul_right m i.2
          linarith)⟩).1
        ⟨(i.1 * m + j.1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hm => by
          subst hm; exact Nat.not_lt_zero j.1 j.2))⟩) =
        natToTuple hbase m (u i).1 := by
      funext j
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hm => by subst hm; exact Nat.not_lt_zero _ j.2)
      have hdiv : (i.1 * m + j.1) / m = i.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j.2, zero_add]
      have hmod : (i.1 * m + j.1) % m = j.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      have hi_eq : (⟨(i.1 * m + j.1) / m, Nat.div_lt_of_lt_mul (by
          have h1 : i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
          have h2 : (i.1 + 1) * m ≤ b * m := Nat.mul_le_mul_right m i.2
          linarith)⟩ : Fin b) = i := Fin.ext hdiv
      rw [hi_eq]
      congr 1
      exact Fin.ext hmod
    dsimp only
    rw [h_inner]
    exact tupleToNat_natToTuple hbase m (u i).1 (u i).2
  right_inv := fun v => by
    funext k
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hm => by
      have hk0 : k.1 < 0 * b := hm ▸ k.2
      rw [zero_mul] at hk0
      exact absurd hk0 (Nat.not_lt_zero _))
    have hlt_b : k.1 / m < b := Nat.div_lt_of_lt_mul k.2
    have hlt_m : k.1 % m < m := Nat.mod_lt _ hm_pos
    have hnat := natToTuple_tupleToNat hbase m (fun j : Fin m => v ⟨(k.1 / m) * m + j.1, by
      have h1 : (k.1 / m) * m + j.1 < (k.1 / m) * m + m := Nat.add_lt_add_left j.2 _
      have h2 : (k.1 / m + 1) * m ≤ b * m := Nat.mul_le_mul_right m hlt_b
      linarith⟩)
    have hpt := congrFun hnat ⟨k.1 % m, hlt_m⟩
    dsimp only
    rw [hpt]
    exact congrArg v (Fin.ext (Nat.div_add_mod' k.1 m))

theorem K_J_parallelProduct_eq (T : LossTable) (m b : ℕ+) (D : ℚ) (hD0 : 0 ≤ D) :
    K_J (parallelProduct T m) b D hD0 =
      K_J T ⟨m.1 * b.1, Nat.mul_pos m.2 b.2⟩ D hD0 := by
  classical
  let mb : ℕ+ := ⟨m.1 * b.1, Nat.mul_pos m.2 b.2⟩
  let eX := wordProdEquiv T.X T.hX m.1 b.1
  let eQ := wordProdEquiv T.Q T.hQ m.1 b.1
  let eA := wordEquivFin T.A m.1 T.hA
  let idxPair : Fin b.1 × Fin m.1 ≃ Fin mb.1 :=
    { toFun := fun ij => ⟨ij.1.1 * m.1 + ij.2.1, by
        have h1 : ij.1.1 * m.1 + ij.2.1 < ij.1.1 * m.1 + m.1 := Nat.add_lt_add_left ij.2.2 _
        have h2 : (ij.1.1 + 1) * m.1 ≤ b.1 * m.1 := Nat.mul_le_mul_right m.1 ij.1.2
        change ij.1.1 * m.1 + ij.2.1 < m.1 * b.1
        nlinarith⟩
      invFun := fun k =>
        (⟨k.1 / m.1, Nat.div_lt_of_lt_mul k.2⟩,
         ⟨k.1 % m.1, Nat.mod_lt _ m.2⟩)
      left_inv := fun ij => by
        ext
        · simp [Nat.add_comm, Nat.add_mul_div_right _ _ m.2, Nat.div_eq_of_lt ij.2.2]
        · simp [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ij.2.2]
      right_inv := fun k => Fin.ext (Nat.div_add_mod' k.1 m.1) }
  have hle1 : K_J (parallelProduct T m) b D hD0 ≤ K_J T mb D hD0 := by
    obtain ⟨hKle, hK1, cov, hcov, hfeas⟩ := K_J_spec T mb D hD0
    let K := K_J T mb D hD0
    let cov' : Fin K → Finset (Word (parallelProduct T m).X b.1) := fun k =>
      (cov k).image eX.symm
    have hcov' : ∀ u' : Word (parallelProduct T m).X b.1, ∃ k : Fin K, u' ∈ cov' k := by
      intro u'
      obtain ⟨k, hk⟩ := hcov (eX u')
      exact ⟨k, Finset.mem_image.mpr ⟨eX u', hk, eX.left_inv u'⟩⟩
    have hfeas' : ∀ k : Fin K,
        ∃ dec : JDecoder (parallelProduct T m) b.1,
          IsJFeasible (parallelProduct T m) b D (cov' k) dec := by
      intro k
      obtain ⟨dec1, hdec1⟩ := hfeas k
      let dec' : JDecoder (parallelProduct T m) b.1 := fun q' i =>
        { probs := fun a => ∏ j : Fin m.1,
            (dec1 (eQ q') (idxPair (i, j))).probs (eA.symm a j)
          nonneg := fun a => Finset.prod_nonneg (fun j _ => (dec1 _ _).nonneg _)
          sum_one := by
            calc
              ∑ a : Fin (T.A ^ m.1), ∏ j : Fin m.1,
                  (dec1 (eQ q') (idxPair (i, j))).probs (eA.symm a j)
                  = ∑ av : Word T.A m.1, ∏ j : Fin m.1,
                      (dec1 (eQ q') (idxPair (i, j))).probs (av j) :=
                    Fintype.sum_equiv eA.symm _ _ (fun _ => rfl)
              _ = ∏ j : Fin m.1, ∑ a : Fin T.A,
                    (dec1 (eQ q') (idxPair (i, j))).probs a :=
                    (Fintype.prod_sum (fun j a => (dec1 (eQ q') (idxPair (i, j))).probs a)).symm
              _ = 1 := Finset.prod_eq_one (fun j _ => (dec1 _ _).sum_one) }
      refine ⟨dec', fun u' hu' q' => ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
      have h1 := hdec1 u hu (eQ q')
      have hm_posR : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr m.2
      have heq_loss : ∑ i : Fin b.1, ∑ a : Fin (parallelProduct T m).A,
            (dec' q' i).probs a * ((parallelProduct T m).c ((eX.symm u) i) (q' i) a : ℝ) =
          (∑ k' : Fin mb.1, ∑ a : Fin T.A,
            (dec1 (eQ q') k').probs a * (T.c (u k') (eQ q' k') a : ℝ)) / (m.1 : ℝ) := by
        have hstep_i : ∀ i : Fin b.1, ∑ a : Fin (parallelProduct T m).A,
              (dec' q' i).probs a * ((parallelProduct T m).c ((eX.symm u) i) (q' i) a : ℝ) =
            (∑ j : Fin m.1, ∑ a : Fin T.A,
              (dec1 (eQ q') (idxPair (i, j))).probs a *
                (T.c (u (idxPair (i, j))) (eQ q' (idxPair (i, j))) a : ℝ)) / (m.1 : ℝ) := by
          intro i
          let Pj : Fin m.1 → Fin T.A → ℝ := fun j a =>
            (dec1 (eQ q') (idxPair (i, j))).probs a
          have hPj : ∀ j, ∑ a : Fin T.A, Pj j a = 1 := fun j => (dec1 _ _).sum_one
          have hcast_eq : ∑ a : Fin (parallelProduct T m).A,
                (dec' q' i).probs a * ((parallelProduct T m).c ((eX.symm u) i) (q' i) a : ℝ) =
              ∑ av : Word T.A m.1, (∏ j : Fin m.1, Pj j (av j)) *
                ((∑ j : Fin m.1, (T.c (natToTuple T.hX m.1 ((eX.symm u) i).1 j)
                  (natToTuple T.hQ m.1 (q' i).1 j) (av j) : ℝ)) / (m.1 : ℝ)) := by
            refine Fintype.sum_equiv eA.symm _ _ (fun a => ?_)
            dsimp [dec', Pj, parallelProduct]
            push_cast
            rfl
          rw [hcast_eq]
          simp_rw [mul_div_assoc']
          rw [← finset_sum_div]
          congr 1
          have hswap : ∑ av : Word T.A m.1, (∏ j : Fin m.1, Pj j (av j)) *
                ∑ j : Fin m.1, (T.c (natToTuple T.hX m.1 ((eX.symm u) i).1 j)
                  (natToTuple T.hQ m.1 (q' i).1 j) (av j) : ℝ) =
              ∑ j : Fin m.1, ∑ av : Word T.A m.1, (∏ j' : Fin m.1, Pj j' (av j')) *
                (T.c (natToTuple T.hX m.1 ((eX.symm u) i).1 j)
                  (natToTuple T.hQ m.1 (q' i).1 j) (av j) : ℝ) := by
            calc
              ∑ av : Word T.A m.1, (∏ j : Fin m.1, Pj j (av j)) *
                  ∑ j : Fin m.1, (T.c (natToTuple T.hX m.1 ((eX.symm u) i).1 j)
                    (natToTuple T.hQ m.1 (q' i).1 j) (av j) : ℝ)
                  = ∑ av : Word T.A m.1, ∑ j : Fin m.1, (∏ j' : Fin m.1, Pj j' (av j')) *
                      (T.c (natToTuple T.hX m.1 ((eX.symm u) i).1 j)
                        (natToTuple T.hQ m.1 (q' i).1 j) (av j) : ℝ) :=
                    Finset.sum_congr rfl (fun av _ => Finset.mul_sum _ _ _)
              _ = _ := Finset.sum_comm
          rw [hswap]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          let Pj' : Fin m.1 → Fin T.A → ℝ := fun j' a =>
            if j' = j then Pj j' a * (T.c (natToTuple T.hX m.1 ((eX.symm u) i).1 j)
              (natToTuple T.hQ m.1 (q' i).1 j) a : ℝ) else Pj j' a
          have hprod : ∀ av : Word T.A m.1, (∏ j' : Fin m.1, Pj j' (av j')) *
              (T.c (natToTuple T.hX m.1 ((eX.symm u) i).1 j)
                (natToTuple T.hQ m.1 (q' i).1 j) (av j) : ℝ) = ∏ j' : Fin m.1, Pj' j' (av j') := by
            intro av
            rw [← Finset.mul_prod_erase Finset.univ (fun j' => Pj j' (av j')) (Finset.mem_univ j)]
            rw [← Finset.mul_prod_erase Finset.univ (fun j' => Pj' j' (av j')) (Finset.mem_univ j)]
            have hrest : ∏ j' ∈ Finset.univ.erase j, Pj' j' (av j') =
                ∏ j' ∈ Finset.univ.erase j, Pj j' (av j') :=
              Finset.prod_congr rfl (fun j' hj' => by
                simp [Pj', (Finset.mem_erase.mp hj').1])
            rw [hrest]
            dsimp [Pj']
            simp only [↓reduceIte]
            ring
          simp_rw [hprod]
          rw [← Fintype.prod_sum Pj', ← Finset.mul_prod_erase Finset.univ
            (fun j' => ∑ a : Fin T.A, Pj' j' a) (Finset.mem_univ j)]
          have hother : ∏ j' ∈ Finset.univ.erase j, ∑ a : Fin T.A, Pj' j' a = 1 :=
            Finset.prod_eq_one (fun j' hj' => by
              have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
              have heq : ∑ a : Fin T.A, Pj' j' a = ∑ a : Fin T.A, Pj j' a :=
                Finset.sum_congr rfl (fun a _ => by simp [Pj', hne])
              rw [heq, hPj j'])
          rw [hother, mul_one]
          have hux : natToTuple T.hX m.1 ((eX.symm u) i).1 j = u (idxPair (i, j)) := by
            dsimp [eX, wordProdEquiv]
            simpa [idxPair] using congrFun (natToTuple_tupleToNat T.hX m.1 (fun j' : Fin m.1 =>
              u ⟨i.1 * m.1 + j'.1, (idxPair (i, j')).2⟩)) j
          have hqx : natToTuple T.hQ m.1 (q' i).1 j = eQ q' (idxPair (i, j)) := by
            dsimp [eQ, wordProdEquiv, idxPair]
            have hdiv : (i.1 * m.1 + j.1) / m.1 = i.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ m.2, Nat.div_eq_of_lt j.2, zero_add]
            have hmod : (i.1 * m.1 + j.1) % m.1 = j.1 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
            have hi_eq : (⟨(i.1 * m.1 + j.1) / m.1,
                Nat.div_lt_of_lt_mul (idxPair (i, j)).2⟩ : Fin b.1) = i := Fin.ext hdiv
            rw [hi_eq]
            congr 1
            exact Fin.ext hmod.symm
          refine Finset.sum_congr rfl (fun a _ => ?_)
          dsimp [Pj', Pj]
          simp only [↓reduceIte]
          rw [hux, hqx]
        rw [Finset.sum_congr rfl (fun i _ => hstep_i i), ← finset_sum_div]
        congr 1
        have hpair : (∑ i : Fin b.1, ∑ j : Fin m.1, ∑ a : Fin T.A,
            (dec1 (eQ q') (idxPair (i, j))).probs a *
              (T.c (u (idxPair (i, j))) (eQ q' (idxPair (i, j))) a : ℝ)) =
            ∑ ij : Fin b.1 × Fin m.1, ∑ a : Fin T.A,
              (dec1 (eQ q') (idxPair ij)).probs a *
                (T.c (u (idxPair ij)) (eQ q' (idxPair ij)) a : ℝ) := by
          rw [Fintype.sum_prod_type]
        rw [hpair, Fintype.sum_equiv idxPair _ (fun k' : Fin mb.1 =>
          ∑ a : Fin T.A, (dec1 (eQ q') k').probs a * (T.c (u k') (eQ q' k') a : ℝ))
          (fun _ => rfl)]
      rw [heq_loss, div_le_iff₀ hm_posR]
      calc
        ∑ k' : Fin mb.1, ∑ a : Fin T.A, (dec1 (eQ q') k').probs a * (T.c (u k') (eQ q' k') a : ℝ)
            ≤ (mb.1 : ℝ) * (D : ℝ) := h1
        _ = (b.1 : ℝ) * (D : ℝ) * (m.1 : ℝ) := by
            dsimp [mb]
            push_cast
            ring
    have hcov_spec : K ≤ (parallelProduct T m).X ^ b.1 ∨
        K_J (parallelProduct T m) b D hD0 ≤ K := by
      left
      change K ≤ (T.X ^ m.1) ^ b.1
      rw [← pow_mul]
      exact hKle
    have hJcov : HasJCoverSize (parallelProduct T m) b D K := ⟨hK1, cov', hcov', hfeas'⟩
    rcases hcov_spec with hle | hdone
    · exact Nat.find_min' (exists_exact_J_cover (parallelProduct T m) b D hD0) ⟨hle, hJcov⟩
    · exact hdone
  have hle2 : K_J T mb D hD0 ≤ K_J (parallelProduct T m) b D hD0 := by
    obtain ⟨hKle, hK1, cov', hcov', hfeas'⟩ := K_J_spec (parallelProduct T m) b D hD0
    let K := K_J (parallelProduct T m) b D hD0
    let cov : Fin K → Finset (Word T.X mb.1) := fun k => (cov' k).image eX
    have hcov : ∀ u : Word T.X mb.1, ∃ k : Fin K, u ∈ cov k := by
      intro u
      obtain ⟨k, hk⟩ := hcov' (eX.symm u)
      exact ⟨k, Finset.mem_image.mpr ⟨eX.symm u, hk, eX.right_inv u⟩⟩
    have hfeas : ∀ k : Fin K, ∃ dec : JDecoder T mb.1, IsJFeasible T mb D (cov k) dec := by
      intro k
      obtain ⟨dec', hdec'⟩ := hfeas' k
      let dec : JDecoder T mb.1 := fun q k' =>
        let ij := idxPair.symm k'
        { probs := fun a => ∑ av : Fin (T.A ^ m.1),
            if natToTuple T.hA m.1 av.1 ij.2 = a then (dec' (eQ.symm q) ij.1).probs av else 0
          nonneg := fun a => Finset.sum_nonneg (fun av _ => by
            split_ifs
            · exact (dec' _ _).nonneg av
            · exact le_rfl)
          sum_one := by
            rw [Finset.sum_comm]
            calc
              ∑ av : Fin (T.A ^ m.1), ∑ a : Fin T.A,
                  (if natToTuple T.hA m.1 av.1 ij.2 = a then
                    (dec' (eQ.symm q) ij.1).probs av else 0)
                  = ∑ av : Fin (T.A ^ m.1), (dec' (eQ.symm q) ij.1).probs av :=
                    Finset.sum_congr rfl (fun av _ => by simp)
              _ = 1 := (dec' _ _).sum_one }
      refine ⟨dec, fun u hu q => ?_⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      have h1 := hdec' u' hu' (eQ.symm q)
      have hm_posR : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr m.2
      have heq_loss : ∑ k' : Fin mb.1, ∑ a : Fin T.A,
            (dec q k').probs a * (T.c (eX u' k') (q k') a : ℝ) =
          (m.1 : ℝ) * ∑ i : Fin b.1, ∑ av : Fin (parallelProduct T m).A,
            (dec' (eQ.symm q) i).probs av *
              ((parallelProduct T m).c (u' i) (eQ.symm q i) av : ℝ) := by
        have heq1 :
            (∑ k' : Fin mb.1, ∑ a : Fin T.A,
              (dec q k').probs a * (T.c (eX u' k') (q k') a : ℝ)) =
            ∑ ij : Fin b.1 × Fin m.1, ∑ a : Fin T.A,
              (dec q (idxPair ij)).probs a * (T.c (eX u' (idxPair ij)) (q (idxPair ij)) a : ℝ) :=
          (Fintype.sum_equiv idxPair _ _ (fun _ => rfl)).symm
        rw [heq1, Fintype.sum_prod_type]
        have hstep_i : ∀ i : Fin b.1,
            (∑ j : Fin m.1, ∑ a : Fin T.A, (dec q (idxPair (i, j))).probs a *
              (T.c (eX u' (idxPair (i, j))) (q (idxPair (i, j))) a : ℝ)) =
            (m.1 : ℝ) * ∑ av : Fin (parallelProduct T m).A,
              (dec' (eQ.symm q) i).probs av *
                ((parallelProduct T m).c (u' i) (eQ.symm q i) av : ℝ) := by
          intro i
          have hinner_j : ∀ j : Fin m.1, ∑ a : Fin T.A, (dec q (idxPair (i, j))).probs a *
              (T.c (eX u' (idxPair (i, j))) (q (idxPair (i, j))) a : ℝ) =
              ∑ av : Fin (T.A ^ m.1), (dec' (eQ.symm q) i).probs av *
                (T.c (natToTuple T.hX m.1 (u' i).1 j) (natToTuple T.hQ m.1 (eQ.symm q i).1 j)
                  (natToTuple T.hA m.1 av.1 j) : ℝ) := by
            intro j
            dsimp [dec]
            have hij : idxPair.symm (idxPair (i, j)) = (i, j) := idxPair.left_inv (i, j)
            rw [hij]
            calc
              ∑ a : Fin T.A, (∑ av : Fin (T.A ^ m.1),
                  if natToTuple T.hA m.1 av.1 j = a then (dec' (eQ.symm q) i).probs av else 0) *
                    (T.c (eX u' (idxPair (i, j))) (q (idxPair (i, j))) a : ℝ)
                  = ∑ a : Fin T.A, ∑ av : Fin (T.A ^ m.1),
                      (if natToTuple T.hA m.1 av.1 j = a then
                        (dec' (eQ.symm q) i).probs av *
                          (T.c (eX u' (idxPair (i, j))) (q (idxPair (i, j))) a : ℝ) else 0) := by
                    refine Finset.sum_congr rfl (fun a _ => ?_)
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl (fun av _ => by
                      by_cases h : natToTuple T.hA m.1 av.1 j = a <;> simp [h])
              _ = ∑ av : Fin (T.A ^ m.1), ∑ a : Fin T.A,
                    (if natToTuple T.hA m.1 av.1 j = a then
                      (dec' (eQ.symm q) i).probs av *
                        (T.c (eX u' (idxPair (i, j))) (q (idxPair (i, j))) a : ℝ) else 0) :=
                  Finset.sum_comm
              _ = ∑ av : Fin (T.A ^ m.1), (dec' (eQ.symm q) i).probs av *
                    (T.c (eX u' (idxPair (i, j))) (q (idxPair (i, j)))
                      (natToTuple T.hA m.1 av.1 j) : ℝ) :=
                  Finset.sum_congr rfl (fun av _ => by simp)
              _ = _ := by
                  refine Finset.sum_congr rfl (fun av _ => ?_)
                  have hux : eX u' (idxPair (i, j)) = natToTuple T.hX m.1 (u' i).1 j := by
                    dsimp [eX, wordProdEquiv, idxPair]
                    have hdiv : (i.1 * m.1 + j.1) / m.1 = i.1 := by
                      rw [Nat.add_comm, Nat.add_mul_div_right _ _ m.2, Nat.div_eq_of_lt j.2,
                        zero_add]
                    have hmod : (i.1 * m.1 + j.1) % m.1 = j.1 := by
                      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
                    have hi_eq : (⟨(i.1 * m.1 + j.1) / m.1,
                        Nat.div_lt_of_lt_mul (idxPair (i, j)).2⟩ : Fin b.1) = i := Fin.ext hdiv
                    rw [hi_eq]
                    congr 1
                    exact Fin.ext hmod
                  have hqx : q (idxPair (i, j)) = natToTuple T.hQ m.1 (eQ.symm q i).1 j := by
                    dsimp [eQ, wordProdEquiv]
                    simpa [idxPair] using (congrFun (natToTuple_tupleToNat T.hQ m.1
                      (fun j' : Fin m.1 => q (idxPair (i, j')))) j).symm
                  rw [hux, hqx]
          rw [Finset.sum_congr rfl (fun j _ => hinner_j j), Finset.sum_comm]
          have hrhs : (m.1 : ℝ) * ∑ av : Fin (parallelProduct T m).A,
                (dec' (eQ.symm q) i).probs av *
                ((parallelProduct T m).c (u' i) (eQ.symm q i) av : ℝ) =
              ∑ av : Fin (parallelProduct T m).A, (dec' (eQ.symm q) i).probs av *
                ∑ j : Fin m.1, (T.c (natToTuple T.hX m.1 (u' i).1 j)
                  (natToTuple T.hQ m.1 (eQ.symm q i).1 j) (natToTuple T.hA m.1 av.1 j) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun av _ => ?_)
            dsimp [parallelProduct]
            push_cast
            calc (m.1 : ℝ) * ((dec' (eQ.symm q) i).probs av *
                  ((∑ j : Fin m.1, (T.c (natToTuple T.hX m.1 (u' i).1 j)
                    (natToTuple T.hQ m.1 (eQ.symm q i).1 j)
                    (natToTuple T.hA m.1 av.1 j) : ℝ)) / (m.1 : ℝ)))
                = (dec' (eQ.symm q) i).probs av *
                    ((∑ j : Fin m.1, (T.c (natToTuple T.hX m.1 (u' i).1 j)
                      (natToTuple T.hQ m.1 (eQ.symm q i).1 j)
                      (natToTuple T.hA m.1 av.1 j) : ℝ)) *
                      ((m.1 : ℝ) / (m.1 : ℝ))) := by ring
              _ = (dec' (eQ.symm q) i).probs av *
                    ∑ j : Fin m.1, (T.c (natToTuple T.hX m.1 (u' i).1 j)
                      (natToTuple T.hQ m.1 (eQ.symm q i).1 j)
                      (natToTuple T.hA m.1 av.1 j) : ℝ) := by
                  rw [div_self hm_posR.ne', mul_one]
          rw [hrhs]
          refine Finset.sum_congr rfl (fun av _ => (Finset.mul_sum _ _ _).symm)
        rw [Finset.sum_congr rfl (fun i _ => hstep_i i), ← Finset.mul_sum]
      rw [heq_loss]
      calc
        (m.1 : ℝ) * ∑ i : Fin b.1, ∑ av : Fin (parallelProduct T m).A,
            (dec' (eQ.symm q) i).probs av * ((parallelProduct T m).c (u' i) (eQ.symm q i) av : ℝ)
            ≤ (m.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hm_posR.le
        _ = (mb.1 : ℝ) * (D : ℝ) := by dsimp [mb]; push_cast; ring
    have hcov_spec : K ≤ T.X ^ mb.1 ∨ K_J T mb D hD0 ≤ K := by
      left
      change K ≤ T.X ^ (m.1 * b.1)
      rw [pow_mul]
      exact hKle
    have hJcov : HasJCoverSize T mb D K := ⟨hK1, cov, hcov, hfeas⟩
    rcases hcov_spec with hle | hdone
    · exact Nat.find_min' (exists_exact_J_cover T mb D hD0) ⟨hle, hJcov⟩
    · exact hdone
  exact le_antisymm hle1 hle2

/-- Parallel product rate scaling: `R_J(T^{⊗ m}, D) = m * R_J(T, D)`. -/
theorem parallel_product_rate_scaling (T : LossTable) (m : ℕ+) (D : ℚ) (hD0 : 0 ≤ D) :
    R_J (parallelProduct T m) D hD0 = (m.1 : ℝ) * R_J T D hD0 := by
  have ht1 := (fekete_rate_tendsto (parallelProduct T m) D hD0).1
  have ht2 := (fekete_rate_tendsto T D hD0).1
  have hmul_tend : Filter.Tendsto (fun n : ℕ => m.1 * n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨B, fun n hn => ?_⟩
    have hm1 : 1 ≤ m.1 := m.2
    nlinarith
  have ht2' := ht2.comp hmul_tend
  have ht_scaled := ht2'.const_mul (m.1 : ℝ)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (if hn : 0 < n then log2 (K_J (parallelProduct T m) ⟨n, hn⟩ D hD0 : ℝ) / (n : ℝ) else 0) =
      (m.1 : ℝ) * (if hmn : 0 < m.1 * n then
        log2 (K_J T ⟨m.1 * n, hmn⟩ D hD0 : ℝ) / ((m.1 * n : ℕ) : ℝ) else 0) := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn => ?_⟩
    have hn0 : 0 < n := hn
    have hmn : 0 < m.1 * n := Nat.mul_pos m.2 hn
    simp only [hn0, ↓reduceDIte, hmn]
    rw [K_J_parallelProduct_eq T m ⟨n, hn0⟩ D hD0]
    have hm_posR : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr m.2
    push_cast
    field_simp [hm_posR.ne']
  have ht_eq := ht1.congr' hev
  exact tendsto_nhds_unique ht_eq ht_scaled

/-- Margin amplification by parallel product: any positive separation `Δ > 0`
    can be amplified strictly above `2 * e` by `m`-fold parallel product. -/
theorem margin_amplification (T : LossTable) (D r0 Δ e : ℚ) (hD0 : 0 ≤ D)
    (hΔ : 0 < Δ) (he : 0 < e) :
    ∃ m : ℕ+, 2 * (e : ℝ) < (m.1 : ℝ) * (Δ : ℝ) ∧
      (R_J T D hD0 ≤ (r0 : ℝ) → R_J (parallelProduct T m) D hD0 ≤ (m.1 : ℝ) * (r0 : ℝ)) ∧
      ((r0 : ℝ) + (Δ : ℝ) ≤ R_J T D hD0 →
        (m.1 : ℝ) * (r0 : ℝ) + 2 * (e : ℝ) < R_J (parallelProduct T m) D hD0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (e : ℝ) / (Δ : ℝ))
  have hk_pos : 0 < k := by
    have hpos : 0 < 2 * (e : ℝ) / (Δ : ℝ) := by
      have heR : (0 : ℝ) < (e : ℝ) := Rat.cast_pos.mpr he
      have hΔR : (0 : ℝ) < (Δ : ℝ) := Rat.cast_pos.mpr hΔ
      positivity
    exact_mod_cast (lt_trans hpos hk)
  let m : ℕ+ := ⟨k, hk_pos⟩
  have hamp : 2 * (e : ℝ) < (m.1 : ℝ) * (Δ : ℝ) := by
    have hΔR : (0 : ℝ) < (Δ : ℝ) := Rat.cast_pos.mpr hΔ
    exact (div_lt_iff₀ hΔR).mp hk
  refine ⟨m, hamp, fun hle => ?_, fun hge => ?_⟩
  · rw [parallel_product_rate_scaling T m D hD0]
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  · rw [parallel_product_rate_scaling T m D hD0]
    have hm_posR : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr m.2
    have hmul := mul_le_mul_of_nonneg_left hge hm_posR.le
    linarith

private lemma parallelProduct_entries_eq (T : LossTable) (m : ℕ+) {rs : List RatRep}
    (hcost : ∀ (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A),
      ratRepToRat (tableDataCost (T.X, T.Q, T.A, rs) x.1 q.1 a.1) = T.c x q a) :
    (List.range ((T.X ^ m.1) * (T.Q ^ m.1) * (T.A ^ m.1))).map (fun idx =>
      let x := idx / ((T.Q ^ m.1) * (T.A ^ m.1))
      let rem := idx % ((T.Q ^ m.1) * (T.A ^ m.1))
      let q := rem / (T.A ^ m.1)
      let a := rem % (T.A ^ m.1)
      let s := ratSumRange m.1 (fun j =>
        tableDataCost (T.X, T.Q, T.A, rs)
          (digitAt T.X x j) (digitAt T.Q q j) (digitAt T.A a j))
      encodeRatRep (ratRepDiv s (false, m.1, 1))) =
      ((List.finRange (parallelProduct T m).X).map fun x =>
        ((List.finRange (parallelProduct T m).Q).map fun q =>
          (List.finRange (parallelProduct T m).A).map fun a =>
            encodeRat ((parallelProduct T m).c x q a)).foldr (· ++ ·) []).foldr
        (· ++ ·) [] := by
  let P := parallelProduct T m
  have hlenR : P.X * P.Q * P.A = T.X ^ m.1 * T.Q ^ m.1 * T.A ^ m.1 := rfl
  have hlen_rhs :
      (((List.finRange P.X).map fun x =>
        ((List.finRange P.Q).map fun q =>
          (List.finRange P.A).map fun a =>
            encodeRat (P.c x q a)).foldr (· ++ ·) []).foldr (· ++ ·) []).length =
        P.X * P.Q * P.A := by
    rw [flatten_map_finRange_length P.X _ (P.Q * P.A)
      (fun _ => flatten_map_finRange_length P.Q _ P.A (fun _ => by simp))]
    ring
  refine List.ext_getElem ?_ ?_
  · rw [List.length_map, List.length_range, hlen_rhs]; rfl
  · intro idx h1 h2
    rw [List.length_map, List.length_range] at h1
    have hQA_pos : 0 < T.Q ^ m.1 * T.A ^ m.1 := Nat.mul_pos (pow_pos T.hQ m.1) (pow_pos T.hA m.1)
    have hA_pos : 0 < T.A ^ m.1 := pow_pos T.hA m.1
    let x := idx / (T.Q ^ m.1 * T.A ^ m.1)
    let rem := idx % (T.Q ^ m.1 * T.A ^ m.1)
    let q := rem / (T.A ^ m.1)
    let a := rem % (T.A ^ m.1)
    have hx_lt : x < P.X := Nat.div_lt_of_lt_mul
      (by rw [Nat.mul_comm (T.Q ^ m.1 * T.A ^ m.1), ← Nat.mul_assoc]; exact h1)
    have hrem_lt : rem < T.Q ^ m.1 * T.A ^ m.1 := Nat.mod_lt _ hQA_pos
    have hq_lt : q < P.Q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_lt)
    have ha_lt : a < P.A := Nat.mod_lt _ hA_pos
    have hidx_eq : (x * P.Q + q) * P.A + a = idx := by
      have h1' := Nat.div_add_mod idx (T.Q ^ m.1 * T.A ^ m.1)
      have h2' := Nat.div_add_mod rem (T.A ^ m.1)
      dsimp [P, parallelProduct, x, rem, q, a] at *
      nlinarith
    have hget_rhs := encodeLossTable_entries_get P ⟨x, hx_lt⟩ ⟨q, hq_lt⟩ ⟨a, ha_lt⟩
    rw [hidx_eq] at hget_rhs
    have hget_rhs' :
        (((List.finRange P.X).map fun x' =>
          ((List.finRange P.Q).map fun q' =>
            (List.finRange P.A).map fun a' =>
              encodeRat (P.c x' q' a')).foldr (· ++ ·) []).foldr (· ++ ·) [])[idx] =
          encodeRat (P.c ⟨x, hx_lt⟩ ⟨q, hq_lt⟩ ⟨a, ha_lt⟩) := by
      dsimp only at hget_rhs
      rw [List.getElem?_eq_getElem h2] at hget_rhs
      exact Option.some.inj hget_rhs
    rw [hget_rhs']
    have hget_lhs :
        ((List.range (T.X ^ m.1 * T.Q ^ m.1 * T.A ^ m.1)).map (fun idx' =>
          let x' := idx' / (T.Q ^ m.1 * T.A ^ m.1)
          let rem' := idx' % (T.Q ^ m.1 * T.A ^ m.1)
          let q' := rem' / (T.A ^ m.1)
          let a' := rem' % (T.A ^ m.1)
          let s := ratSumRange m.1 (fun j =>
            tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X x' j) (digitAt T.Q q' j)
              (digitAt T.A a' j))
          encodeRatRep (ratRepDiv s (false, m.1, 1))))[idx] =
        encodeRatRep (ratRepDiv (ratSumRange m.1 (fun j =>
          tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X x j) (digitAt T.Q q j)
            (digitAt T.A a j))) (false, m.1, 1)) := by
      simp only [List.getElem_map, List.getElem_range]
      rfl
    rw [hget_lhs]
    let r := ratRepDiv (ratSumRange m.1 (fun j =>
      tableDataCost (T.X, T.Q, T.A, rs) (digitAt T.X x j) (digitAt T.Q q j)
        (digitAt T.A a j))) (false, m.1, 1)
    have hr_can : ratRepCanonical r = true := by
      dsimp [r, ratRepDiv]
      have hm0 : (false, m.1, 1).2.1 = 0 ∨ (false, m.1, 1).2.2 = 0 → False := by
        intro h; rcases h with h | h <;> simp_all [m.2.ne']
      have hfalse : ¬ ((false, m.1, 1).2.1 = 0 ∨ (false, m.1, 1).2.2 = 0) := hm0
      simp only [hfalse, ↓reduceIte, ratRepMul]
      exact ratRepCanonical_normRatRep _ _ _
    have hr_eq : ratRepToRat r = P.c ⟨x, hx_lt⟩ ⟨q, hq_lt⟩ ⟨a, ha_lt⟩ := by
      dsimp [r]
      rw [ratRepToRat_div, ratRepToRat_ratSumRange]
      have hm_rat : ratRepToRat (false, m.1, 1) = (m.1 : ℚ) := by simp [ratRepToRat]
      rw [hm_rat]
      dsimp [P, parallelProduct]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hx' : (⟨digitAt T.X x j.1, digitAt_lt T.hX x j.1⟩ : Fin T.X) =
          natToTuple T.hX m.1 x j := rfl
      have hq' : (⟨digitAt T.Q q j.1, digitAt_lt T.hQ q j.1⟩ : Fin T.Q) =
          natToTuple T.hQ m.1 q j := rfl
      have ha' : (⟨digitAt T.A a j.1, digitAt_lt T.hA a j.1⟩ : Fin T.A) =
          natToTuple T.hA m.1 a j := rfl
      rw [← hx', ← hq', ← ha']
      exact hcost ⟨digitAt T.X x j.1, digitAt_lt T.hX x j.1⟩
        ⟨digitAt T.Q q j.1, digitAt_lt T.hQ q j.1⟩ ⟨digitAt T.A a j.1, digitAt_lt T.hA a j.1⟩
    rw [encodeRat_eq_encodeRatRep, ← hr_eq, ratToRatRep_ratRepToRat_of_canonical r hr_can]

private lemma primrec_parallelEntry (m : ℕ+) :
    Primrec₂ (fun (d : LossTableData) (idx : ℕ) =>
      let X := d.1
      let Q := d.2.1
      let A := d.2.2.1
      let Qm := Q ^ m.1
      let Am := A ^ m.1
      let x := idx / (Qm * Am)
      let rem := idx % (Qm * Am)
      let q := rem / Am
      let a := rem % Am
      let s := ratSumRange m.1 (fun j =>
        tableDataCost d (digitAt X x j) (digitAt Q q j) (digitAt A a j))
      encodeRatRep (ratRepDiv s (false, m.1, 1))) := by
  refine Primrec₂.mk ?_
  have hd_X : Primrec (fun d : LossTableData => d.1) := Primrec.fst
  have hd_Q : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
  have hd_A : Primrec (fun d : LossTableData => d.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pd : Primrec (fun p : LossTableData × ℕ => p.1) := Primrec.fst
  have pidx : Primrec (fun p : LossTableData × ℕ => p.2) := Primrec.snd
  have pQm : Primrec (fun p : LossTableData × ℕ => p.1.2.1 ^ m.1) :=
    primrec_nat_pow.comp (hd_Q.comp pd) (Primrec.const m.1)
  have pAm : Primrec (fun p : LossTableData × ℕ => p.1.2.2.1 ^ m.1) :=
    primrec_nat_pow.comp (hd_A.comp pd) (Primrec.const m.1)
  have pQA := Primrec.nat_mul.comp pQm pAm
  have px := Primrec.nat_div.comp pidx pQA
  have prem := Primrec.nat_mod.comp pidx pQA
  have pq := Primrec.nat_div.comp prem pAm
  have pa := Primrec.nat_mod.comp prem pAm
  have hterm : Primrec₂ (fun (p : LossTableData × ℕ) (j : ℕ) =>
      tableDataCost p.1 (digitAt p.1.1 (p.2 / (p.1.2.1 ^ m.1 * p.1.2.2.1 ^ m.1)) j)
        (digitAt p.1.2.1 ((p.2 % (p.1.2.1 ^ m.1 * p.1.2.2.1 ^ m.1)) / p.1.2.2.1 ^ m.1) j)
        (digitAt p.1.2.2.1 ((p.2 % (p.1.2.1 ^ m.1 * p.1.2.2.1 ^ m.1)) % p.1.2.2.1 ^ m.1) j)) := by
    refine Primrec₂.mk ?_
    have qp : Primrec (fun q : (LossTableData × ℕ) × ℕ => q.1) := Primrec.fst
    have qj : Primrec (fun q : (LossTableData × ℕ) × ℕ => q.2) := Primrec.snd
    have qxi := primrec_digitAt.comp (Primrec.pair (hd_X.comp (pd.comp qp))
      (Primrec.pair (px.comp qp) qj))
    have qqi := primrec_digitAt.comp (Primrec.pair (hd_Q.comp (pd.comp qp))
      (Primrec.pair (pq.comp qp) qj))
    have qai := primrec_digitAt.comp (Primrec.pair (hd_A.comp (pd.comp qp))
      (Primrec.pair (pa.comp qp) qj))
    exact primrec_tableDataCost.comp (Primrec.pair (pd.comp qp)
      (Primrec.pair qxi (Primrec.pair qqi qai)))
  have hs := primrec_ratSumRange (Primrec.const m.1) hterm
  have hr := primrec_ratRepDiv.comp hs (Primrec.const (false, m.1, 1))
  exact primrec_encodeRatRep.comp hr

lemma parallelProduct_computable_fn (m : ℕ+) :
    ∃ f : ℕ → ℕ, mathlibComputableModel.ComputableFn f ∧
      ∀ T : LossTable, f (encodeLossTable T) = encodeLossTable (parallelProduct T m) := by
  let step : LossTableData → ℕ := fun d =>
    let X := d.1
    let Q := d.2.1
    let A := d.2.2.1
    let Xm := X ^ m.1
    let Qm := Q ^ m.1
    let Am := A ^ m.1
    let entries := (List.range (Xm * Qm * Am)).map (fun idx =>
      let x := idx / (Qm * Am)
      let rem := idx % (Qm * Am)
      let q := rem / Am
      let a := rem % Am
      let s := ratSumRange m.1 (fun j =>
        tableDataCost d (digitAt X x j) (digitAt Q q j) (digitAt A a j))
      let r := ratRepDiv s (false, m.1, 1)
      encodeRatRep r)
    Nat.pair Xm (Nat.pair Qm (Nat.pair Am (encodeNatList entries)))
  have hstep_prim : Primrec step := by
    have hd_X : Primrec (fun d : LossTableData => d.1) := Primrec.fst
    have hd_Q : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
    have hd_A : Primrec (fun d : LossTableData => d.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hXm : Primrec (fun d : LossTableData => d.1 ^ m.1) :=
      primrec_nat_pow.comp hd_X (Primrec.const m.1)
    have hQm : Primrec (fun d : LossTableData => d.2.1 ^ m.1) :=
      primrec_nat_pow.comp hd_Q (Primrec.const m.1)
    have hAm : Primrec (fun d : LossTableData => d.2.2.1 ^ m.1) :=
      primrec_nat_pow.comp hd_A (Primrec.const m.1)
    have hlen := Primrec.nat_mul.comp (Primrec.nat_mul.comp hXm hQm) hAm
    have hentries := Primrec.list_map (Primrec.list_range.comp hlen) (primrec_parallelEntry m)
    exact Primrec₂.natPair.comp hXm (Primrec₂.natPair.comp hQm
      (Primrec₂.natPair.comp hAm (primrec_encodeNatList.comp hentries)))
  let f : ℕ → ℕ := fun x =>
    match decodeLossTableData x with
    | none => 0
    | some d => step d
  have hf_prim : Primrec f := by
    have h1 := Primrec.option_casesOn primrec_decodeLossTableData (Primrec.const 0)
      (Primrec.to₂ (hstep_prim.comp Primrec.snd))
    exact h1.of_eq (fun x => by dsimp [f]; cases decodeLossTableData x <;> rfl)
  refine ⟨f, hf_prim.to_comp, fun T => ?_⟩
  obtain ⟨rs, hdec, _, hcost⟩ := decodeLossTableData_encodeLossTable T
  dsimp [f]
  rw [hdec]
  dsimp [step]
  have hL := parallelProduct_entries_eq T m hcost
  rw [hL]
  unfold encodeLossTable
  rfl

/-- Index set of codes whose domain is cofinite in `ℕ` (`Cof`). -/
def CofSet (C : ComputableModel) : ℕ → Prop :=
  fun e =>
    let _ := C
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) n).Dom

/-- Finite-injury marker state `(enumList, markersList)` for `Σ⁰₃ ≤_m CofSet`. -/
def markerStep (R : ℕ → ℕ → ℕ → ℕ → Bool) (x s : ℕ)
    (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let enum := st.1
  let markers := st.2
  let fresh := max (enum.foldr max 0) (markers.foldr max 0) + 1
  let trig := (List.range markers.length).find? (fun i =>
    allRange (markers.getD i 0 + 1) (fun j =>
      anyRange (s + 1) (fun k => R x i j k)))
  match trig with
  | none => (enum, markers ++ [fresh])
  | some i =>
    let mi := markers.getD i 0
    let kept := markers.take i
    let newAdd := (List.range (mi + 1)).filter (fun n => !(kept.contains n))
    let tailLen := markers.length - i + 1
    let newMarkers := kept ++ (List.range tailLen).map (fun t => fresh + t)
    (enum ++ newAdd, newMarkers)

/-- Iterate `markerStep` for `s` stages starting from `([], [0])`. -/
def markerState (R : ℕ → ℕ → ℕ → ℕ → Bool) (x s : ℕ) : List ℕ × List ℕ :=
  Nat.rec ([], [0]) (fun k acc => markerStep R x k acc) s

private lemma primrec_listFoldrMax : Primrec (fun L : List ℕ => L.foldr max 0) := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) =>
      if p.1 ≤ p.2 then p.2 else p.1) :=
    Primrec₂.mk (Primrec.ite
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep).of_eq (fun L => by
    induction L with
    | nil => rfl
    | cons a L ih =>
      dsimp only [id] at ih ⊢
      rw [List.foldr_cons, List.foldr_cons, ih, Nat.max_def])

private lemma primrec_markerFresh :
    Primrec (fun u : (ℕ × ℕ) × List ℕ × List ℕ =>
      max (u.2.1.foldr max 0) (u.2.2.foldr max 0) + 1) := by
  have uenum : Primrec (fun u : (ℕ × ℕ) × List ℕ × List ℕ => u.2.1) :=
    Primrec.fst.comp Primrec.snd
  have umark : Primrec (fun u : (ℕ × ℕ) × List ℕ × List ℕ => u.2.2) :=
    Primrec.snd.comp Primrec.snd
  have h1 := primrec_listFoldrMax.comp uenum
  have h2 := primrec_listFoldrMax.comp umark
  have hmax := Primrec.ite (Primrec.nat_le.comp h1 h2) h2 h1
  exact (Primrec.succ.comp hmax).of_eq (fun u => by simp [Nat.max_def])

private lemma primrec_markerAny {R : ℕ → ℕ → ℕ → ℕ → Bool}
    (hR : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => R t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    Primrec (fun t : ℕ × ℕ × ℕ × ℕ =>
      anyRange (t.1 + 1) (fun k => R t.2.1 t.2.2.1 t.2.2.2 k)) := by
  refine primrec_anyRange (Primrec.succ.comp Primrec.fst) (Primrec₂.mk ?_)
  have qx : Primrec (fun w : (ℕ × ℕ × ℕ × ℕ) × ℕ => w.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have qi : Primrec (fun w : (ℕ × ℕ × ℕ × ℕ) × ℕ => w.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have qj : Primrec (fun w : (ℕ × ℕ × ℕ × ℕ) × ℕ => w.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact hR.comp (Primrec.pair qx (Primrec.pair qi (Primrec.pair qj Primrec.snd)))

private lemma primrec_markerRpred {R : ℕ → ℕ → ℕ → ℕ → Bool}
    (hR : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => R t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    Primrec₂ (fun (u : (ℕ × ℕ) × List ℕ × List ℕ) (i : ℕ) =>
      allRange (u.2.2.getD i 0 + 1) (fun j =>
        anyRange (u.1.2 + 1) (fun k => R u.1.1 i j k))) := by
  have hm : Primrec (fun p : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hlen : Primrec (fun p : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ => p.1.2.2.getD p.2 0 + 1) :=
    Primrec.succ.comp ((Primrec.list_getD 0).comp hm Primrec.snd)
  have hany : Primrec₂ (fun (p : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ) (j : ℕ) =>
      anyRange (p.1.1.2 + 1) (fun k => R p.1.1.1 p.2 j k)) := by
    refine Primrec₂.mk ?_
    have qb : Primrec (fun w : (((ℕ × ℕ) × List ℕ × List ℕ) × ℕ) × ℕ => w.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have qx : Primrec (fun w : (((ℕ × ℕ) × List ℕ × List ℕ) × ℕ) × ℕ => w.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have qi : Primrec (fun w : (((ℕ × ℕ) × List ℕ × List ℕ) × ℕ) × ℕ => w.1.2) :=
      Primrec.snd.comp Primrec.fst
    exact (primrec_markerAny hR).comp
      (Primrec.pair qb (Primrec.pair qx (Primrec.pair qi Primrec.snd)))
  exact Primrec₂.mk (primrec_allRange hlen hany)

private lemma primrec_markerTrig {R : ℕ → ℕ → ℕ → ℕ → Bool}
    (hR : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => R t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    Primrec (fun u : (ℕ × ℕ) × List ℕ × List ℕ =>
      (List.range u.2.2.length).find? (fun i =>
        allRange (u.2.2.getD i 0 + 1) (fun j =>
          anyRange (u.1.2 + 1) (fun k => R u.1.1 i j k)))) := by
  let U := (ℕ × ℕ) × List ℕ × List ℕ
  have umark : Primrec (fun u : U => u.2.2) := Primrec.snd.comp Primrec.snd
  have hmap : Primrec₂ (fun (u : U) (i : ℕ) =>
      (i, allRange (u.2.2.getD i 0 + 1) (fun j =>
        anyRange (u.1.2 + 1) (fun k => R u.1.1 i j k)))) :=
    Primrec₂.mk (Primrec.pair Primrec.snd
      ((primrec_markerRpred hR).comp Primrec.fst Primrec.snd))
  have hfold_step : Primrec₂ (fun (_ : U) (b : (ℕ × Bool) × Option ℕ) =>
      if b.1.2 = true then some b.1.1 else b.2) :=
    Primrec₂.mk (Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const true))
      (Primrec.option_some.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd))
  have hfold := Primrec.list_foldr
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp umark)) hmap)
    (Primrec.const (none : Option ℕ)) hfold_step
  exact hfold.of_eq (fun u => by
    have hgen : ∀ (L : List ℕ) (p : ℕ → Bool),
        (L.map (fun i => (i, p i))).foldr
          (fun b acc => if b.2 = true then some b.1 else acc) none = L.find? p := by
      intro L p; induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.map_cons, List.foldr_cons, List.find?_cons, ih]
        cases p a <;> rfl
    exact hgen _ _)

private lemma primrec_markerKeptElem :
    Primrec₂ (fun (v : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ) (n : ℕ) =>
      (v.1.2.2.take v.2).any (fun m => decide (m = n))) := by
  let U := (ℕ × ℕ) × List ℕ × List ℕ
  have umark : Primrec (fun u : U => u.2.2) := Primrec.snd.comp Primrec.snd
  have skept : Primrec (fun v : U × ℕ => v.1.2.2.take v.2) :=
    Primrec.list_take.comp Primrec.snd (umark.comp Primrec.fst)
  exact Primrec₂.mk (Primrec.list_any (skept.comp Primrec.fst)
    (Primrec₂.mk ((PrimrecRel.decide Primrec.eq).comp
      Primrec.snd (Primrec.snd.comp Primrec.fst))))

private lemma primrec_markerNewAdd :
    Primrec (fun v : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ =>
      (List.range (v.1.2.2.getD v.2 0 + 1)).filter (fun n => !(v.1.2.2.take v.2).contains n)) := by
  let U := (ℕ × ℕ) × List ℕ × List ℕ
  have umark : Primrec (fun u : U => u.2.2) := Primrec.snd.comp Primrec.snd
  have smi := (Primrec.list_getD 0).comp (umark.comp Primrec.fst) Primrec.snd
  have hfilter_step : Primrec₂ (fun (v : U × ℕ) (p : ℕ × List ℕ) =>
      if (v.1.2.2.take v.2).any (fun m => decide (m = p.1)) then p.2 else p.1 :: p.2) :=
    Primrec₂.mk (Primrec.ite
      (Primrec.eq.comp
        (primrec_markerKeptElem.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.const true))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  have snewAdd := Primrec.list_foldr
    (Primrec.list_range.comp (Primrec.succ.comp smi))
    (Primrec.const ([] : List ℕ)) hfilter_step
  have hfold_flt : ∀ (L : List ℕ) (p : ℕ → Bool),
      L.foldr (fun n acc => if p n then acc else n :: acc) [] = L.filter (fun n => !(p n)) := by
    intro L p; induction L with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.foldr_cons, List.filter_cons, ih]
      cases p a <;> rfl
  exact snewAdd.of_eq (fun v => by
    dsimp only
    rw [hfold_flt _ (fun n => (List.take v.2 v.1.2.2).any (fun m => decide (m = n)))]
    simp only [Nat.succ_eq_add_one]
    refine List.filter_congr (fun n _ => ?_)
    congr 1
    by_cases hmem : n ∈ List.take v.2 v.1.2.2
    · have h1 : (List.take v.2 v.1.2.2).any (fun m => decide (m = n)) = true :=
        List.any_eq_true.mpr ⟨n, hmem, decide_eq_true rfl⟩
      have h2 : (List.take v.2 v.1.2.2).contains n = true := by simpa using hmem
      rw [h1, h2]
    · have h1 : (List.take v.2 v.1.2.2).any (fun m => decide (m = n)) = false := by
        cases h : (List.take v.2 v.1.2.2).any (fun m => decide (m = n))
        · rfl
        · rw [List.any_eq_true] at h
          rcases h with ⟨m, hm, he⟩
          exact False.elim (hmem ((of_decide_eq_true he) ▸ hm))
      have h2 : (List.take v.2 v.1.2.2).contains n = false := by
        cases h : (List.take v.2 v.1.2.2).contains n
        · rfl
        · exfalso; apply hmem; simpa using h
      rw [h1, h2])

private lemma primrec_markerNewMarkers :
    Primrec (fun v : ((ℕ × ℕ) × List ℕ × List ℕ) × ℕ =>
      v.1.2.2.take v.2 ++
        (List.range (v.1.2.2.length - v.2 + 1)).map
          (fun t => (max (v.1.2.1.foldr max 0) (v.1.2.2.foldr max 0) + 1) + t)) := by
  let U := (ℕ × ℕ) × List ℕ × List ℕ
  have umark : Primrec (fun u : U => u.2.2) := Primrec.snd.comp Primrec.snd
  have skept : Primrec (fun v : U × ℕ => v.1.2.2.take v.2) :=
    Primrec.list_take.comp Primrec.snd (umark.comp Primrec.fst)
  have stail : Primrec (fun v : U × ℕ => v.1.2.2.length - v.2 + 1) :=
    Primrec.succ.comp (Primrec.nat_sub.comp (Primrec.list_length.comp (umark.comp Primrec.fst))
      Primrec.snd)
  have hmap_step : Primrec₂ (fun (v : U × ℕ) (t : ℕ) =>
      (max (v.1.2.1.foldr max 0) (v.1.2.2.foldr max 0) + 1) + t) :=
    Primrec₂.mk (Primrec.nat_add.comp
      (primrec_markerFresh.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact Primrec.list_append.comp skept (Primrec.list_map (Primrec.list_range.comp stail) hmap_step)

private lemma primrec_markerSome :
    Primrec₂ (fun (u : (ℕ × ℕ) × List ℕ × List ℕ) (i : ℕ) =>
      let mi := u.2.2.getD i 0
      let kept := u.2.2.take i
      let newAdd := (List.range (mi + 1)).filter (fun n => !(kept.contains n))
      let tailLen := u.2.2.length - i + 1
      let fresh := max (u.2.1.foldr max 0) (u.2.2.foldr max 0) + 1
      let newMarkers := kept ++ (List.range tailLen).map (fun t => fresh + t)
      (u.2.1 ++ newAdd, newMarkers)) := by
  let U := (ℕ × ℕ) × List ℕ × List ℕ
  have uenum : Primrec (fun u : U => u.2.1) := Primrec.fst.comp Primrec.snd
  exact Primrec₂.mk (Primrec.pair
    (Primrec.list_append.comp (uenum.comp Primrec.fst) primrec_markerNewAdd)
    primrec_markerNewMarkers)

private lemma primrec_markerStep {R : ℕ → ℕ → ℕ → ℕ → Bool}
    (hR : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => R t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    Primrec (fun u : (ℕ × ℕ) × List ℕ × List ℕ => markerStep R u.1.1 u.1.2 u.2) := by
  let U := (ℕ × ℕ) × List ℕ × List ℕ
  have uenum : Primrec (fun u : U => u.2.1) := Primrec.fst.comp Primrec.snd
  have umark : Primrec (fun u : U => u.2.2) := Primrec.snd.comp Primrec.snd
  have unone := Primrec.pair uenum (Primrec.list_append.comp umark
    (Primrec.list_cons.comp primrec_markerFresh (Primrec.const [])))
  exact (Primrec.option_casesOn (primrec_markerTrig hR) unone primrec_markerSome).of_eq
    (fun u => by
      unfold markerStep
      dsimp only
      cases (List.range u.2.2.length).find? (fun i =>
          allRange (u.2.2.getD i 0 + 1) (fun j => anyRange (u.1.2 + 1) (fun k => R u.1.1 i j k)))
        <;> rfl)

private lemma primrec_markerState {R : ℕ → ℕ → ℕ → ℕ → Bool}
    (hR : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => R t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    Primrec (fun p : ℕ × ℕ => markerState R p.1 p.2) := by
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (ka : ℕ × (List ℕ × List ℕ)) =>
      markerStep R p.1 ka.1 ka.2) :=
    Primrec₂.mk ((primrec_markerStep hR).comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)))
  have hrec := Primrec.nat_rec' Primrec.snd (Primrec.const (([], [0]) : List ℕ × List ℕ)) hstep
  exact hrec.of_eq (fun p => by
    unfold markerState
    induction p.2 with
    | zero => rfl
    | succ k ih => exact congrArg (markerStep R p.1 k) ih)

private lemma list_foldr_max_ge {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxL
    · exact le_max_left _ _
    · exact le_trans (ih hxL) (le_max_right _ _)

private lemma markerStep_none {R : ℕ → ℕ → ℕ → ℕ → Bool} {x s : ℕ} {st : List ℕ × List ℕ}
    (h : (List.range st.2.length).find? (fun i =>
      allRange (st.2.getD i 0 + 1) (fun j => anyRange (s + 1) (fun k => R x i j k))) = none) :
    markerStep R x s st =
      (st.1, st.2 ++ [max (st.1.foldr max 0) (st.2.foldr max 0) + 1]) := by
  unfold markerStep; dsimp only; rw [h]

private lemma markerStep_some {R : ℕ → ℕ → ℕ → ℕ → Bool} {x s i : ℕ} {st : List ℕ × List ℕ}
    (h : (List.range st.2.length).find? (fun j =>
      allRange (st.2.getD j 0 + 1) (fun l => anyRange (s + 1) (fun k => R x j l k))) = some i) :
    markerStep R x s st =
      (st.1 ++ (List.range (st.2.getD i 0 + 1)).filter (fun n => !((st.2.take i).contains n)),
        st.2.take i ++ (List.range (st.2.length - i + 1)).map
          (fun t => (max (st.1.foldr max 0) (st.2.foldr max 0) + 1) + t)) := by
  unfold markerStep; dsimp only; rw [h]

private lemma markerState_invariants (R : ℕ → ℕ → ℕ → ℕ → Bool) (x s : ℕ) :
    (markerState R x s).2.length = s + 1 ∧
    (∀ a b, a < b → b < (markerState R x s).2.length →
      (markerState R x s).2.getD a 0 < (markerState R x s).2.getD b 0) ∧
    (∀ i < (markerState R x s).2.length, (markerState R x s).2.getD i 0 ∉ (markerState R x s).1) ∧
    (∀ i < (markerState R x s).2.length,
      (markerState R x s).2.getD i 0 ≤ (markerState R x (s + 1)).2.getD i 0) ∧
    (∀ n ∈ (markerState R x s).1, n ∈ (markerState R x (s + 1)).1) := by
  have h3 : ∀ s, (markerState R x s).2.length = s + 1 ∧
      (∀ a b, a < b → b < (markerState R x s).2.length →
        (markerState R x s).2.getD a 0 < (markerState R x s).2.getD b 0) ∧
      (∀ i < (markerState R x s).2.length,
        (markerState R x s).2.getD i 0 ∉ (markerState R x s).1) := by
    intro s
    induction s with
    | zero =>
      refine ⟨rfl, fun a b hab hb => by change b < 1 at hb; omega,
        fun i _ => List.not_mem_nil⟩
    | succ m ih =>
      rcases ih with ⟨hlen, hinc, hmiss⟩
      have hstep_eq : markerState R x (m + 1) = markerStep R x m (markerState R x m) := rfl
      rw [hstep_eq]
      set enum := (markerState R x m).1
      set markers := (markerState R x m).2
      set fresh := max (enum.foldr max 0) (markers.foldr max 0) + 1
      have hfresh_enum : ∀ z ∈ enum, z < fresh := fun z hz => by
        have h1 := list_foldr_max_ge hz
        have h2 : enum.foldr max 0 ≤ max (enum.foldr max 0) (markers.foldr max 0) := le_max_left _ _
        dsimp [fresh]; omega
      have hfresh_mark : ∀ z ∈ markers, z < fresh := fun z hz => by
        have h1 := list_foldr_max_ge hz
        have h2 : markers.foldr max 0 ≤ max (enum.foldr max 0) (markers.foldr max 0) :=
          le_max_right _ _
        dsimp [fresh]; omega
      cases htrig : (List.range markers.length).find? (fun i =>
          allRange (markers.getD i 0 + 1) (fun j => anyRange (m + 1) (fun k => R x i j k))) with
      | none =>
        rw [markerStep_none htrig]
        change (markers ++ [fresh]).length = m + 2 ∧
          (∀ a b, a < b → b < (markers ++ [fresh]).length →
            (markers ++ [fresh]).getD a 0 < (markers ++ [fresh]).getD b 0) ∧
          (∀ i < (markers ++ [fresh]).length, (markers ++ [fresh]).getD i 0 ∉ enum)
        refine ⟨by rw [List.length_append, List.length_singleton, hlen], ?_, ?_⟩
        · intro a b hab hb
          simp only [List.length_append, List.length_singleton] at hb
          have ha_lt : a < markers.length := by omega
          have hgetA : (markers ++ [fresh]).getD a 0 = markers.getD a 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ha_lt,
              ← List.getD_eq_getElem?_getD]
          rw [hgetA]
          by_cases hb_lt : b < markers.length
          · have hgetB : (markers ++ [fresh]).getD b 0 = markers.getD b 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hb_lt,
                ← List.getD_eq_getElem?_getD]
            rw [hgetB]
            exact hinc a b hab hb_lt
          · have hbe : b = markers.length := by omega
            subst hbe
            have hgetB : (markers ++ [fresh]).getD markers.length 0 = fresh := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
              rfl
            rw [hgetB]
            have ha_mem : markers.getD a 0 ∈ markers := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt]
              exact List.getElem_mem ha_lt
            exact hfresh_mark _ ha_mem
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hi_lt : i < markers.length
          · have hget : (markers ++ [fresh]).getD i 0 = markers.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_lt,
                ← List.getD_eq_getElem?_getD]
            rw [hget]
            exact hmiss i hi_lt
          · have hie : i = markers.length := by omega
            subst hie
            have hget : (markers ++ [fresh]).getD markers.length 0 = fresh := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
              rfl
            rw [hget]
            intro hmem
            have := hfresh_enum fresh hmem
            omega
      | some i =>
        rw [markerStep_some htrig]
        have hi_mem : i ∈ List.range markers.length := List.mem_of_find?_eq_some htrig
        have hi_lt : i < markers.length := List.mem_range.mp hi_mem
        set mi := markers.getD i 0
        set kept := markers.take i
        set newAdd := (List.range (mi + 1)).filter (fun n => !(kept.contains n))
        set tailLen := markers.length - i + 1
        set newMarkers := kept ++ (List.range tailLen).map (fun t => fresh + t)
        change newMarkers.length = m + 2 ∧
          (∀ a b, a < b → b < newMarkers.length →
            newMarkers.getD a 0 < newMarkers.getD b 0) ∧
          (∀ j < newMarkers.length, newMarkers.getD j 0 ∉ enum ++ newAdd)
        have hkept_len : kept.length = i := List.length_take_of_le hi_lt.le
        have hnewLen : newMarkers.length = m + 2 := by
          dsimp [newMarkers]
          rw [List.length_append, hkept_len, List.length_map, List.length_range]
          omega
        refine ⟨hnewLen, ?_, ?_⟩
        · intro a b hab hb
          rw [hnewLen] at hb
          by_cases hb_kept : b < i
          · have ha_kept : a < i := lt_trans hab hb_kept
            have hgetA : newMarkers.getD a 0 = markers.getD a 0 := by
              dsimp [newMarkers, kept]
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hkept_len]; exact ha_kept),
                List.getElem?_take_of_lt ha_kept, ← List.getD_eq_getElem?_getD]
            have hgetB : newMarkers.getD b 0 = markers.getD b 0 := by
              dsimp [newMarkers, kept]
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hkept_len]; exact hb_kept),
                List.getElem?_take_of_lt hb_kept, ← List.getD_eq_getElem?_getD]
            rw [hgetA, hgetB]
            exact hinc a b hab (lt_trans hb_kept hi_lt)
          · have hbi : i ≤ b := le_of_not_gt hb_kept
            have hb_sub : b - i < tailLen := by omega
            have hgetB : newMarkers.getD b 0 = fresh + (b - i) := by
              dsimp [newMarkers]
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [hkept_len]; exact hbi),
                hkept_len, List.getElem?_map, List.getElem?_range hb_sub]
              rfl
            rw [hgetB]
            by_cases ha_kept : a < i
            · have hgetA : newMarkers.getD a 0 = markers.getD a 0 := by
                dsimp [newMarkers, kept]
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [hkept_len]; exact ha_kept),
                  List.getElem?_take_of_lt ha_kept, ← List.getD_eq_getElem?_getD]
              rw [hgetA]
              have ha_mem : markers.getD a 0 ∈ markers := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_trans ha_kept hi_lt)]
                exact List.getElem_mem (lt_trans ha_kept hi_lt)
              have := hfresh_mark _ ha_mem
              omega
            · have hai : i ≤ a := le_of_not_gt ha_kept
              have ha_sub : a - i < tailLen := by omega
              have hgetA : newMarkers.getD a 0 = fresh + (a - i) := by
                dsimp [newMarkers]
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by rw [hkept_len]; exact hai),
                  hkept_len, List.getElem?_map, List.getElem?_range ha_sub]
                rfl
              rw [hgetA]
              omega
        · intro j hj
          rw [hnewLen] at hj
          by_cases hj_kept : j < i
          · have hgetJ : newMarkers.getD j 0 = markers.getD j 0 := by
              dsimp [newMarkers, kept]
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hkept_len]; exact hj_kept),
                List.getElem?_take_of_lt hj_kept, ← List.getD_eq_getElem?_getD]
            rw [hgetJ]
            intro hmem
            rw [List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact hmiss j (lt_trans hj_kept hi_lt) h1
            · rw [List.mem_filter] at h2
              have hmem_kept : markers.getD j 0 ∈ kept := by
                dsimp [kept]
                rw [List.mem_iff_getElem]
                refine ⟨j, by rw [List.length_take_of_le hi_lt.le]; exact hj_kept, ?_⟩
                rw [List.getElem_take, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (lt_trans hj_kept hi_lt)]
                rfl
              have hcont : kept.contains (markers.getD j 0) = true :=
                List.contains_iff_mem.mpr hmem_kept
              have h2' := h2.2
              simp only [Bool.not_eq_true'] at h2'
              change kept.contains (markers.getD j 0) = false at h2'
              rw [hcont] at h2'
              exact Bool.noConfusion h2'
          · have hji : i ≤ j := le_of_not_gt hj_kept
            have hj_sub : j - i < tailLen := by omega
            have hgetJ : newMarkers.getD j 0 = fresh + (j - i) := by
              dsimp [newMarkers]
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [hkept_len]; exact hji),
                hkept_len, List.getElem?_map, List.getElem?_range hj_sub]
              rfl
            rw [hgetJ]
            intro hmem
            rw [List.mem_append] at hmem
            rcases hmem with h1 | h2
            · have := hfresh_enum _ h1; omega
            · rw [List.mem_filter] at h2
              have hle_mi : fresh + (j - i) ≤ mi := Nat.lt_succ_iff.mp (List.mem_range.mp h2.1)
              have hmi_mem : mi ∈ markers := by
                dsimp [mi]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
                exact List.getElem_mem hi_lt
              have := hfresh_mark mi hmi_mem
              omega
  rcases h3 s with ⟨hlen, hinc, hmiss⟩
  refine ⟨hlen, hinc, hmiss, ?_, ?_⟩
  · intro i hi
    have hstep_eq : markerState R x (s + 1) = markerStep R x s (markerState R x s) := rfl
    rw [hstep_eq]
    set enum := (markerState R x s).1
    set markers := (markerState R x s).2
    set fresh := max (enum.foldr max 0) (markers.foldr max 0) + 1
    have hfresh_mark : ∀ z ∈ markers, z < fresh := fun z hz => by
      have h1 := list_foldr_max_ge hz
      have h2 : markers.foldr max 0 ≤ max (enum.foldr max 0) (markers.foldr max 0) :=
        le_max_right _ _
      dsimp [fresh]; omega
    cases htrig : (List.range markers.length).find? (fun j =>
        allRange (markers.getD j 0 + 1) (fun l => anyRange (s + 1) (fun k => R x j l k))) with
    | none =>
      rw [markerStep_none htrig]
      change markers.getD i 0 ≤ (markers ++ [fresh]).getD i 0
      conv_rhs =>
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
    | some j =>
      rw [markerStep_some htrig]
      change markers.getD i 0 ≤ ((markers.take j) ++
        (List.range (markers.length - j + 1)).map (fun t => fresh + t)).getD i 0
      have hj_lt : j < markers.length := List.mem_range.mp (List.mem_of_find?_eq_some htrig)
      have hkept_len : (markers.take j).length = j := List.length_take_of_le hj_lt.le
      by_cases hij : i < j
      · conv_rhs =>
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hkept_len]; exact hij),
            List.getElem?_take_of_lt hij, ← List.getD_eq_getElem?_getD]
      · have hji : j ≤ i := le_of_not_gt hij
        have hisub : i - j < markers.length - j + 1 := by omega
        have hget : ((markers.take j) ++
            (List.range (markers.length - j + 1)).map (fun t => fresh + t)).getD i 0 =
            fresh + (i - j) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hkept_len]; exact hji),
            hkept_len, List.getElem?_map, List.getElem?_range hisub]
          rfl
        rw [hget]
        have hi_mem : markers.getD i 0 ∈ markers := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          exact List.getElem_mem hi
        have := hfresh_mark _ hi_mem
        omega
  · intro n hn
    have hstep_eq : markerState R x (s + 1) = markerStep R x s (markerState R x s) := rfl
    rw [hstep_eq]
    cases htrig : (List.range (markerState R x s).2.length).find? (fun j =>
        allRange ((markerState R x s).2.getD j 0 + 1) (fun l =>
          anyRange (s + 1) (fun k => R x j l k))) with
    | none => rw [markerStep_none htrig]; exact hn
    | some j => rw [markerStep_some htrig]; exact List.mem_append_left _ hn

private lemma list_range_find?_min (N : ℕ) (p : ℕ → Bool) {z : ℕ}
    (hz : (List.range N).find? p = some z) : ∀ w < z, p w = false := by
  intro w hw
  induction N generalizing z with
  | zero => simp at hz
  | succ m ih =>
    rw [List.range_succ, List.find?_append] at hz
    cases hm : (List.range m).find? p with
    | some y =>
      rw [hm] at hz
      simp only [Option.some_or, Option.some.injEq] at hz
      subst hz
      exact ih hm hw
    | none =>
      rw [hm] at hz
      simp only [Option.none_or, List.find?_singleton] at hz
      split_ifs at hz with hpm
      · simp only [Option.some.injEq] at hz
        subst hz
        by_contra hbad
        have hpt : p w = true := by
          cases h : p w
          · exact absurd h hbad
          · rfl
        have hnone := List.find?_eq_none.mp hm w (List.mem_range.mpr hw)
        rw [hpt] at hnone
        simp at hnone

/-- §20.2 Reduction from arbitrary `Σ⁰₃` predicates to cofinite-domain c.e. indices. -/
theorem cofinite_or_noncomputable_index_reduction (S : ℕ → Prop)
    (hS : Sigma03 mathlibComputableModel S) :
    ManyOneReducible mathlibComputableModel S (CofSet mathlibComputableModel) := by
  classical
  obtain ⟨R, hR_comp, hR_spec⟩ := hS
  have hR_code_ex : ∃ cR : Nat.Partrec.Code,
      ∀ (x i j k : ℕ),
        cR.eval (Encodable.encode (x, i, j, k)) = Part.some (Encodable.encode (R x i j k)) := by
    have hcomp_enc : Computable
        (fun t : ℕ × ℕ × ℕ × ℕ => Encodable.encode (R t.1 t.2.1 t.2.2.1 t.2.2.2)) :=
      Computable.encode.comp hR_comp
    have hpart : Nat.Partrec (fun n : ℕ =>
        let t := Encodable.decode (α := ℕ × ℕ × ℕ × ℕ) n
        match t with
        | some t' => Part.some (Encodable.encode (R t'.1 t'.2.1 t'.2.2.1 t'.2.2.2))
        | none => Part.some 0) := by
      have htot := Computable.option_casesOn (Computable.decode (α := ℕ × ℕ × ℕ × ℕ))
        (Computable.const 0) (Computable.to₂ (hcomp_enc.comp Computable.snd))
      exact (Partrec.nat_iff.mp htot.partrec).of_eq (fun n => by simp)
    obtain ⟨cR, hcR⟩ := Nat.Partrec.Code.exists_code.mp hpart
    refine ⟨cR, fun x i j k => ?_⟩
    rw [hcR]
    simp
  obtain ⟨cR, hcR⟩ := hR_code_ex
  let eR : ℕ := Encodable.encode cR
  let R_prim : ℕ → ℕ → ℕ → ℕ → Bool := fun x i j tk =>
    let k := (Nat.unpair tk).1
    let t := (Nat.unpair tk).2
    decide (evalStep eR (Encodable.encode (x, i, j, k)) t = some (Encodable.encode true))
  have hR_prim_ok : Primrec (fun u : ℕ × ℕ × ℕ × ℕ => R_prim u.1 u.2.1 u.2.2.1 u.2.2.2) := by
    let U := ℕ × ℕ × ℕ × ℕ
    have ux : Primrec (fun u : U => u.1) := Primrec.fst
    have ui : Primrec (fun u : U => u.2.1) := Primrec.fst.comp Primrec.snd
    have uj : Primrec (fun u : U => u.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have utk : Primrec (fun u : U => u.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have uk := Primrec.fst.comp (Primrec.unpair.comp utk)
    have ut := Primrec.snd.comp (Primrec.unpair.comp utk)
    have henc := Primrec.encode.comp (Primrec.pair ux (Primrec.pair ui (Primrec.pair uj uk)))
    have hev := evalStep_primrec.comp (Primrec.pair (Primrec.pair (Primrec.const eR) henc) ut)
    exact (PrimrecRel.decide Primrec.eq).comp
      hev (Primrec.const (some (Encodable.encode true)))
  have hR_prim_iff : ∀ x i j, (∃ k, R x i j k = true) ↔ (∃ tk, R_prim x i j tk = true) := by
    intro x i j
    constructor
    · rintro ⟨k, hk⟩
      have hmem : Encodable.encode true ∈ cR.eval (Encodable.encode (x, i, j, k)) := by
        rw [hcR, hk]
        exact Part.mem_some _
      obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
      refine ⟨Nat.pair k t, ?_⟩
      dsimp [R_prim]
      rw [Nat.unpair_pair]
      exact decide_eq_true (by unfold evalStep; rwa [Denumerable.ofNat_encode])
    · rintro ⟨tk, htk⟩
      dsimp [R_prim] at htk
      have hev := of_decide_eq_true htk
      unfold evalStep at hev
      rw [Denumerable.ofNat_encode] at hev
      have hmem := Nat.Partrec.Code.evaln_sound hev
      have henc : Nat.pair x (Nat.pair i (Nat.pair j (Nat.unpair tk).1)) =
          Encodable.encode (x, i, j, (Nat.unpair tk).1) := rfl
      rw [henc, hcR] at hmem
      have hmem' : (1 : ℕ) = Encodable.encode true := rfl
      rw [hmem'] at hmem
      have heq := Encodable.encode_injective (Part.mem_some_iff.mp hmem).symm
      exact ⟨(Nat.unpair tk).1, heq⟩
  have hS_prim : ∀ x, S x ↔ ∃ i, ∀ j, ∃ tk, R_prim x i j tk = true := by
    intro x
    rw [hR_spec x]
    exact exists_congr (fun i => forall_congr' (fun j => hR_prim_iff x i j))
  let f_pred : ℕ → ℕ → Bool := fun xn s =>
    decide ((Nat.unpair xn).2 ∈ (markerState R_prim (Nat.unpair xn).1 s).1)
  have hf_prim : Primrec₂ f_pred := by
    refine Primrec₂.mk ?_
    have hm := (primrec_markerState hR_prim_ok).comp (Primrec.pair
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd)
    have hany : Primrec₂ (fun xn s =>
        (markerState R_prim (Nat.unpair xn).1 s).1.any
          (fun m => decide (m = (Nat.unpair xn).2))) :=
      Primrec.to₂ (Primrec.list_any (Primrec.fst.comp hm)
        (Primrec.to₂ ((PrimrecRel.decide Primrec.eq).comp
          Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))))
    exact Primrec₂.of_eq hany (fun xn s => by
      dsimp [f_pred]
      cases h : decide ((Nat.unpair xn).2 ∈ (markerState R_prim (Nat.unpair xn).1 s).1)
      · have hn : (Nat.unpair xn).2 ∉ (markerState R_prim (Nat.unpair xn).1 s).1 := by
          cases h0 : decide ((Nat.unpair xn).2 ∈ (markerState R_prim (Nat.unpair xn).1 s).1) <;>
            simp_all
        symm
        by_contra htrue
        have htrue' : (markerState R_prim (Nat.unpair xn).1 s).1.any
            (fun m => decide (m = (Nat.unpair xn).2)) = true := by
          cases h1 : (markerState R_prim (Nat.unpair xn).1 s).1.any
              (fun m => decide (m = (Nat.unpair xn).2)) <;> simp_all
        rw [List.any_eq_true] at htrue'
        rcases htrue' with ⟨m, hm_mem, hm_eq⟩
        rw [decide_eq_true_eq] at hm_eq; subst hm_eq; exact hn hm_mem
      · have hm_mem : (Nat.unpair xn).2 ∈ (markerState R_prim (Nat.unpair xn).1 s).1 :=
          of_decide_eq_true h
        rw [List.any_eq_true]
        exact ⟨_, hm_mem, decide_eq_true rfl⟩)
  have hf_part : Nat.Partrec (fun xn => Nat.rfind (f_pred xn)) :=
    Partrec.nat_iff.mp (Partrec.rfind (hf_prim.to_comp.partrec₂))
  obtain ⟨c_global, hc_global⟩ := Nat.Partrec.Code.exists_code.mp hf_part
  let idxFn : ℕ → ℕ := fun x => Encodable.encode (Nat.Partrec.Code.curry c_global x)
  have hidx_comp : mathlibComputableModel.ComputableFn idxFn :=
    (Primrec.encode.comp (Nat.Partrec.Code.primrec₂_curry.comp
      (Primrec.const c_global) Primrec.id)).to_comp
  have hdom_iff : ∀ x n,
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (idxFn x)) n).Dom ↔
        ∃ s, n ∈ (markerState R_prim x s).1 := by
    intro x n
    dsimp [idxFn]
    rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, hc_global]
    dsimp only
    rw [Nat.rfind_dom]
    constructor
    · rintro ⟨s, hs, _⟩
      have htrue : f_pred (Nat.pair x n) s = true := hs.2
      dsimp [f_pred] at htrue
      rw [Nat.unpair_pair] at htrue
      exact ⟨s, of_decide_eq_true htrue⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, ⟨trivial, ?_⟩, fun _ => ⟨⟩⟩
      dsimp [f_pred]
      rw [Nat.unpair_pair]
      exact decide_eq_true hs
  have hmono_enum : ∀ x {s₁ s₂ n : ℕ}, s₁ ≤ s₂ →
      n ∈ (markerState R_prim x s₁).1 → n ∈ (markerState R_prim x s₂).1 := by
    intro x s₁ s₂ n hle hn
    induction hle with
    | refl => exact hn
    | @step m _ ih => exact (markerState_invariants R_prim x m).2.2.2.2 n ih
  have hmono_mark : ∀ x i {s₁ s₂ : ℕ}, i ≤ s₁ → s₁ ≤ s₂ →
      (markerState R_prim x s₁).2.getD i 0 ≤ (markerState R_prim x s₂).2.getD i 0 := by
    intro x i s₁ s₂ hi hle
    induction hle with
    | refl => exact le_rfl
    | @step m hm ih =>
      have hsm : s₁ ≤ m := hm
      have hm_len : i < (markerState R_prim x m).2.length := by
        rw [(markerState_invariants R_prim x m).1]; omega
      exact le_trans ih ((markerState_invariants R_prim x m).2.2.2.1 i hm_len)
  let trigAt : ℕ → ℕ → Option ℕ := fun x s =>
    let markers := (markerState R_prim x s).2
    (List.range markers.length).find? (fun i =>
      allRange (markers.getD i 0 + 1) (fun j => anyRange (s + 1) (fun k => R_prim x i j k)))
  have hstab : ∀ x t : ℕ, (∀ i' < t, ∃ j, ∀ k, R_prim x i' j k = false) →
      ∃ S : ℕ, t ≤ S ∧ ∀ s ≥ S, ∀ i' < t, trigAt x s ≠ some i' := by
    intro x t
    induction t with
    | zero => intro _; exact ⟨0, le_rfl, fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ m ih =>
      intro hno
      obtain ⟨S0, hS0_ge, hS0⟩ := ih (fun i' hi' => hno i' (Nat.lt_succ_of_lt hi'))
      obtain ⟨j_m, hj_m⟩ := hno m (Nat.lt_succ_self m)
      let S1 := max S0 m
      have hno_above : ∀ s ≥ S1, m < (markerState R_prim x s).2.length ∧
          (∀ m_val, (markerState R_prim x s).2.getD m 0 = m_val →
            j_m ≤ m_val → trigAt x s ≠ some m) := by
        intro s hs
        have hm_len : m < (markerState R_prim x s).2.length := by
          rw [(markerState_invariants R_prim x s).1]; omega
        refine ⟨hm_len, fun m_val hval hjm htrig => ?_⟩
        have hfind := List.find?_some htrig
        rw [allRange_iff] at hfind
        have hj_in : j_m < (markerState R_prim x s).2.getD m 0 + 1 := by omega
        have hany := hfind j_m hj_in
        rw [anyRange_eq_true] at hany
        obtain ⟨k, _, hk⟩ := hany
        have hf := hj_m k
        rw [hk] at hf
        exact Bool.false_ne_true hf.symm
      have hinc_step : ∀ s ≥ S1, trigAt x s = some m →
          (markerState R_prim x s).2.getD m 0 < (markerState R_prim x (s + 1)).2.getD m 0 := by
        intro s hs htrig
        have hstep_eq : markerState R_prim x (s + 1) =
            markerStep R_prim x s (markerState R_prim x s) := rfl
        rw [hstep_eq]
        dsimp [trigAt] at htrig
        rw [markerStep_some htrig]
        dsimp only
        set markers := (markerState R_prim x s).2
        set fresh := max ((markerState R_prim x s).1.foldr max 0) (markers.foldr max 0) + 1
        have hm_len : m < markers.length := (hno_above s hs).1
        have hkept_len : (markers.take m).length = m := List.length_take_of_le hm_len.le
        have hget : ((markers.take m) ++
            (List.range (markers.length - m + 1)).map (fun u => fresh + u)).getD m 0 = fresh := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hkept_len]),
            hkept_len, Nat.sub_self, List.getElem?_map, List.getElem?_range (Nat.succ_pos _)]
          simp
        rw [hget]
        have hm_mem : markers.getD m 0 ∈ markers := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_len]
          exact List.getElem_mem hm_len
        have h1 := list_foldr_max_ge hm_mem
        have h2 : markers.foldr max 0 ≤
            max ((markerState R_prim x s).1.foldr max 0) (markers.foldr max 0) := le_max_right _ _
        dsimp [fresh]; omega
      have hbound_trigs : ∀ k s, S1 ≤ s → j_m ≤ k + (markerState R_prim x s).2.getD m 0 →
          ∃ S' ≥ s, ∀ s' ≥ S', trigAt x s' ≠ some m := by
        intro k
        induction k with
        | zero =>
          intro s hs hge
          refine ⟨s, le_rfl, fun s' hs' => ?_⟩
          have hle_m : (markerState R_prim x s).2.getD m 0 ≤
              (markerState R_prim x s').2.getD m 0 :=
            hmono_mark x m (le_trans (le_max_right S0 m) hs) hs'
          exact (hno_above s' (le_trans hs hs')).2 _ rfl (by omega)
        | succ k' ihk =>
          intro s hs hge
          by_cases h_never : ∀ s' ≥ s, trigAt x s' ≠ some m
          · exact ⟨s, le_rfl, h_never⟩
          · push Not at h_never
            obtain ⟨s_hit, hs_hit_ge, h_hit⟩ := h_never
            have hlt_hit := hinc_step s_hit (le_trans hs hs_hit_ge) h_hit
            have hle_hit : (markerState R_prim x s).2.getD m 0 ≤
                (markerState R_prim x s_hit).2.getD m 0 :=
              hmono_mark x m (le_trans (le_max_right S0 m) hs) hs_hit_ge
            obtain ⟨S', hS'_ge, hS'⟩ := ihk (s_hit + 1) (by omega) (by omega)
            exact ⟨S', by omega, hS'⟩
      obtain ⟨S', hS'_ge, hS'⟩ := hbound_trigs j_m (max S1 (m + 1)) (le_max_left _ _) (by omega)
      refine ⟨S', le_trans (le_max_right S1 (m + 1)) hS'_ge, fun s hs i' hi' => ?_⟩
      by_cases him : i' < m
      · exact hS0 s (by omega) i' him
      · have hie : i' = m := by omega
        subst hie
        exact hS' s hs
  refine ⟨idxFn, hidx_comp, fun x => ?_⟩
  rw [hS_prim x]
  constructor
  · rintro ⟨i_witness, hi_witness⟩
    have hex : ∃ i, ∀ j, ∃ tk, R_prim x i j tk = true := ⟨i_witness, hi_witness⟩
    let i0 := Nat.find hex
    have hi0 : ∀ j, ∃ k, R_prim x i0 j k = true := Nat.find_spec hex
    have hi0_min : ∀ i' < i0, ∃ j, ∀ k, R_prim x i' j k = false := by
      intro i' hi'
      have hnot := Nat.find_min hex hi'
      push Not at hnot
      obtain ⟨j, hj⟩ := hnot
      exact ⟨j, fun k => by cases h : R_prim x i' j k <;> simp_all⟩
    obtain ⟨S_star, hS_ge, hS_no⟩ := hstab x i0 hi0_min
    have hkept_const : ∀ s ≥ S_star, (markerState R_prim x s).2.take i0 =
        (markerState R_prim x S_star).2.take i0 := by
      intro s hs
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
      induction d with
      | zero => simp
      | succ d' ihd =>
        have hd_ge : S_star ≤ S_star + d' := Nat.le_add_right _ _
        rw [← ihd hd_ge, ← Nat.add_assoc]
        have hstep_eq : markerState R_prim x (S_star + d' + 1) =
            markerStep R_prim x (S_star + d') (markerState R_prim x (S_star + d')) := rfl
        rw [hstep_eq]
        set markers := (markerState R_prim x (S_star + d')).2
        have hlen_ge : i0 ≤ markers.length := by
          rw [(markerState_invariants R_prim x (S_star + d')).1]; omega
        cases htr : (List.range markers.length).find? (fun i =>
            allRange (markers.getD i 0 + 1) (fun j =>
              anyRange (S_star + d' + 1) (fun k => R_prim x i j k))) with
        | none =>
          rw [markerStep_none htr]
          change (markers ++ _).take i0 = markers.take i0
          exact List.take_append_of_le_length hlen_ge
        | some i_hit =>
          rw [markerStep_some htr]
          change ((markers.take i_hit) ++
              (List.range (markers.length - i_hit + 1)).map _).take i0 = markers.take i0
          have hi_ge : i0 ≤ i_hit := by
            by_contra hlt
            exact hS_no (S_star + d') hd_ge i_hit (lt_of_not_ge hlt) htr
          have hkl : (markers.take i_hit).length = i_hit :=
            List.length_take_of_le (List.mem_range.mp (List.mem_of_find?_eq_some htr)).le
          rw [List.take_append_of_le_length (by omega), List.take_take, min_eq_left hi_ge]
    let kept0 := (markerState R_prim x S_star).2.take i0
    let M0 := kept0.foldr max 0 + 1
    refine ⟨M0, fun n hn => ?_⟩
    rw [hdom_iff]
    have htrig_unbounded : ∀ S_cur ≥ S_star,
        ∃ s_hit ≥ S_cur, trigAt x s_hit = some i0 := by
      intro S_cur hSc
      by_contra hno_hit
      push Not at hno_hit
      have hm_const : ∀ s ≥ S_cur,
          (markerState R_prim x s).2.getD i0 0 = (markerState R_prim x S_cur).2.getD i0 0 := by
        intro s hs
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
        induction d with
        | zero => simp
        | succ d' ihd =>
          have hd_ge : S_cur ≤ S_cur + d' := Nat.le_add_right _ _
          rw [← ihd hd_ge, ← Nat.add_assoc]
          have hstep_eq : markerState R_prim x (S_cur + d' + 1) =
              markerStep R_prim x (S_cur + d') (markerState R_prim x (S_cur + d')) := rfl
          rw [hstep_eq]
          set markers := (markerState R_prim x (S_cur + d')).2
          have hi0_lt : i0 < markers.length := by
            rw [(markerState_invariants R_prim x (S_cur + d')).1]; omega
          cases htr : (List.range markers.length).find? (fun i =>
              allRange (markers.getD i 0 + 1) (fun j =>
                anyRange (S_cur + d' + 1) (fun k => R_prim x i j k))) with
          | none =>
            rw [markerStep_none htr]
            change (markers ++ _).getD i0 0 = markers.getD i0 0
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi0_lt,
              ← List.getD_eq_getElem?_getD]
          | some i_hit =>
            rw [markerStep_some htr]
            change ((markers.take i_hit) ++ _).getD i0 0 = markers.getD i0 0
            have hne1 : i_hit ≠ i0 := fun heq => hno_hit (S_cur + d') hd_ge (by rwa [← heq])
            have hge1 : i0 ≤ i_hit := by
              by_contra hlt
              exact hS_no (S_cur + d') (le_trans hSc hd_ge) i_hit (lt_of_not_ge hlt) htr
            have hgt1 : i0 < i_hit := lt_of_le_of_ne hge1 hne1.symm
            have hkl : (markers.take i_hit).length = i_hit :=
              List.length_take_of_le (List.mem_range.mp (List.mem_of_find?_eq_some htr)).le
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              List.getElem?_take_of_lt hgt1, ← List.getD_eq_getElem?_getD]
      let m0 := (markerState R_prim x S_cur).2.getD i0 0
      have hk_ex : ∀ j : Fin (m0 + 1), ∃ k : ℕ, R_prim x i0 j.1 k = true := fun j => hi0 j.1
      let K_max := Finset.univ.sup' (fin_univ_nonempty (Nat.succ_pos m0))
        (fun j : Fin (m0 + 1) => Classical.choose (hk_ex j))
      let s_big := max S_cur K_max
      have hs_big_ge : S_cur ≤ s_big := le_max_left _ _
      have hi0_lt : i0 < (markerState R_prim x s_big).2.length := by
        rw [(markerState_invariants R_prim x s_big).1]; omega
      have hpred_i0 : allRange ((markerState R_prim x s_big).2.getD i0 0 + 1)
          (fun j => anyRange (s_big + 1) (fun k => R_prim x i0 j k)) = true := by
        rw [allRange_iff]
        intro j hj
        rw [hm_const s_big hs_big_ge] at hj
        rw [anyRange_eq_true]
        let k_j := Classical.choose (hk_ex ⟨j, hj⟩)
        have hk_le : k_j ≤ K_max :=
          Finset.le_sup' (fun j' : Fin (m0 + 1) => Classical.choose (hk_ex j')) (Finset.mem_univ _)
        exact ⟨k_j, by omega, Classical.choose_spec (hk_ex ⟨j, hj⟩)⟩
      have hfind_ex : ∃ i_hit, trigAt x s_big = some i_hit := by
        cases htr : trigAt x s_big with
        | none =>
          have hf := List.find?_eq_none.mp htr i0 (List.mem_range.mpr hi0_lt)
          rw [hpred_i0] at hf
          simp at hf
        | some i_hit => exact ⟨i_hit, rfl⟩
      obtain ⟨i_hit, hi_hit⟩ := hfind_ex
      have hlt_i0 : i_hit ≤ i0 := by
        by_contra hgt
        have hlt' : i0 < i_hit := lt_of_not_ge hgt
        have hf := list_range_find?_min _ _ hi_hit i0 hlt'
        rw [hpred_i0] at hf
        simp at hf
      have hge_i0 : i0 ≤ i_hit := by
        by_contra hlt
        exact hS_no s_big (le_trans hSc hs_big_ge) i_hit (lt_of_not_ge hlt) hi_hit
      have heq_i0 : i_hit = i0 := le_antisymm hlt_i0 hge_i0
      subst heq_i0
      exact False.elim (hno_hit s_big hs_big_ge hi_hit)
    have hhit_inc : ∀ s ≥ S_star, trigAt x s = some i0 →
        (markerState R_prim x s).2.getD i0 0 < (markerState R_prim x (s + 1)).2.getD i0 0 := by
      intro s hs htr
      have hstep_eq : markerState R_prim x (s + 1) =
          markerStep R_prim x s (markerState R_prim x s) := rfl
      rw [hstep_eq]
      dsimp [trigAt] at htr
      rw [markerStep_some htr]
      dsimp only
      set markers := (markerState R_prim x s).2
      set fresh := max ((markerState R_prim x s).1.foldr max 0) (markers.foldr max 0) + 1
      have hi0_lt : i0 < markers.length := by
        rw [(markerState_invariants R_prim x s).1]; omega
      have hkl : (markers.take i0).length = i0 := List.length_take_of_le hi0_lt.le
      have hget : ((markers.take i0) ++
          (List.range (markers.length - i0 + 1)).map (fun u => fresh + u)).getD i0 0 = fresh := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hkl]), hkl,
          Nat.sub_self, List.getElem?_map, List.getElem?_range (Nat.succ_pos _)]
        simp
      rw [hget]
      have hm_mem : markers.getD i0 0 ∈ markers := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0_lt]
        exact List.getElem_mem hi0_lt
      have h1 := list_foldr_max_ge hm_mem
      have h2 : markers.foldr max 0 ≤
          max ((markerState R_prim x s).1.foldr max 0) (markers.foldr max 0) := le_max_right _ _
      dsimp [fresh]; omega
    have hge_hit : ∀ k S_cur, S_star ≤ S_cur →
        ∃ s_hit ≥ S_cur, trigAt x s_hit = some i0 ∧
          k ≤ (markerState R_prim x s_hit).2.getD i0 0 := by
      intro k
      induction k with
      | zero =>
        intro S_cur hSc
        obtain ⟨s_hit, hs_ge, hs_hit⟩ := htrig_unbounded S_cur hSc
        exact ⟨s_hit, hs_ge, hs_hit, Nat.zero_le _⟩
      | succ k' ihk =>
        intro S_cur hSc
        obtain ⟨s1, hs1_ge, hs1_hit, hk1⟩ := ihk S_cur hSc
        have hlt1 := hhit_inc s1 (le_trans hSc hs1_ge) hs1_hit
        obtain ⟨s2, hs2_ge, hs2_hit⟩ := htrig_unbounded (s1 + 1) (by omega)
        have hmono2 : (markerState R_prim x (s1 + 1)).2.getD i0 0 ≤
            (markerState R_prim x s2).2.getD i0 0 :=
          hmono_mark x i0 (by omega) hs2_ge
        exact ⟨s2, by omega, hs2_hit, by omega⟩
    obtain ⟨s_hit, hs_ge, hs_hit, hn_le⟩ := hge_hit n S_star le_rfl
    refine ⟨s_hit + 1, ?_⟩
    have hstep_eq : markerState R_prim x (s_hit + 1) =
        markerStep R_prim x s_hit (markerState R_prim x s_hit) := rfl
    rw [hstep_eq]
    dsimp [trigAt] at hs_hit
    rw [markerStep_some hs_hit]
    dsimp only
    simp only [List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true']
    right
    refine ⟨by omega, ?_⟩
    rw [hkept_const s_hit hs_ge]
    by_contra hbad
    have hcont : kept0.contains n = true := by
      cases h : kept0.contains n with
      | false => exfalso; exact hbad h
      | true => rfl
    have hn_mem := List.contains_iff_mem.mp hcont
    have hle_max := list_foldr_max_ge hn_mem
    dsimp [M0] at hn
    omega
  · rintro ⟨N, hN⟩
    by_contra hnot
    have hno_all : ∀ i', ∃ j, ∀ k, R_prim x i' j k = false := by
      intro i'
      by_contra hbad
      push Not at hbad
      exact hnot ⟨i', fun j => let ⟨k, hk⟩ := hbad j; ⟨k, Bool.eq_true_of_not_eq_false hk⟩⟩
    obtain ⟨S_N, hSN_ge, hSN⟩ := hstab x (N + 1) (fun i' _ => hno_all i')
    let M_N : ℕ := (markerState R_prim x S_N).2.getD N 0
    have hMN_ge : N ≤ M_N := by
      have hlen_N : N < (markerState R_prim x S_N).2.length := by
        rw [(markerState_invariants R_prim x S_N).1]; omega
      have hinc := (markerState_invariants R_prim x S_N).2.1
      have h_ind : ∀ a < (markerState R_prim x S_N).2.length,
          a ≤ (markerState R_prim x S_N).2.getD a 0 := by
        intro a ha
        induction a with
        | zero => exact Nat.zero_le _
        | succ m ihm =>
          have hm_lt : m < (markerState R_prim x S_N).2.length := by omega
          have hlt := hinc m (m + 1) (Nat.lt_succ_self m) ha
          have hm := ihm hm_lt
          omega
      exact h_ind N hlen_N
    have hSN_inv : ∀ d : ℕ,
        (markerState R_prim x (S_N + d)).2.getD N 0 = M_N ∧
        M_N ∉ (markerState R_prim x (S_N + d)).1 := by
      intro d
      induction d with
      | zero =>
        refine ⟨rfl, ?_⟩
        have hlen_N : N < (markerState R_prim x S_N).2.length := by
          rw [(markerState_invariants R_prim x S_N).1]; omega
        exact (markerState_invariants R_prim x S_N).2.2.1 N hlen_N
      | succ d' ihd =>
        rw [← Nat.add_assoc]
        have hstep_eq : markerState R_prim x (S_N + d' + 1) =
            markerStep R_prim x (S_N + d') (markerState R_prim x (S_N + d')) := rfl
        rw [hstep_eq]
        set markers := (markerState R_prim x (S_N + d')).2
        have hN_lt : N < markers.length := by
          rw [(markerState_invariants R_prim x (S_N + d')).1]; omega
        cases htr : (List.range markers.length).find? (fun i =>
            allRange (markers.getD i 0 + 1) (fun j =>
              anyRange (S_N + d' + 1) (fun k => R_prim x i j k))) with
        | none =>
          rw [markerStep_none htr]
          refine ⟨?_, ihd.2⟩
          change (markers ++ _).getD N 0 = M_N
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hN_lt,
            ← List.getD_eq_getElem?_getD]
          exact ihd.1
        | some i_hit =>
          rw [markerStep_some htr]
          have hi_ge : N + 1 ≤ i_hit := by
            by_contra hlt
            exact hSN (S_N + d') (Nat.le_add_right _ _) i_hit (lt_of_not_ge hlt) htr
          have hN_lt_i : N < i_hit := by omega
          have hkl : (markers.take i_hit).length = i_hit :=
            List.length_take_of_le (List.mem_range.mp (List.mem_of_find?_eq_some htr)).le
          refine ⟨?_, ?_⟩
          · change ((markers.take i_hit) ++ _).getD N 0 = M_N
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hkl]; exact hN_lt_i),
              List.getElem?_take_of_lt hN_lt_i, ← List.getD_eq_getElem?_getD]
            exact ihd.1
          · rw [List.mem_append]
            rintro (h1 | h2)
            · exact ihd.2 h1
            · rw [List.mem_filter] at h2
              have hmem_kept : M_N ∈ markers.take i_hit := by
                rw [← ihd.1, List.mem_iff_getElem]
                refine ⟨N, by rw [hkl]; exact hN_lt_i, ?_⟩
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hN_lt]
              have hcont : (markers.take i_hit).contains M_N = true :=
                List.contains_iff_mem.mpr hmem_kept
              have h2' := h2.2
              simp only [Bool.not_eq_true'] at h2'
              change (markers.take i_hit).contains M_N = false at h2'
              rw [hcont] at h2'
              exact Bool.noConfusion h2'
    have hdom := (hdom_iff x M_N).mp (hN M_N hMN_ge)
    obtain ⟨s, hs_mem⟩ := hdom
    have hbad := hmono_enum x (le_max_right S_N s) hs_mem
    have h_eq : max S_N s = S_N + (max S_N s - S_N) := by omega
    rw [h_eq] at hbad
    exact (hSN_inv (max S_N s - S_N)).2 hbad

/-- §20.5 Liouville transcendence criterion: any real number allowing infinitely fast
    non-exact rational approximations `|α - p/q| < q^(-n)` is transcendental over `ℚ`. -/
theorem Liouville_transcendence_criterion (α : ℝ)
    (hLiouville : ∀ n : ℕ, ∃ (p : ℤ) (q : ℕ), 1 < q ∧ α ≠ (p : ℝ) / (q : ℝ) ∧
      |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) ^ n)) :
    ¬ IsAlgebraic ℚ α := by
  intro halg
  obtain ⟨q0, hq0_ne, hq0_root⟩ := halg
  let D : ℤ := ∏ i ∈ Finset.range (q0.natDegree + 1), ((q0.coeff i).den : ℤ)
  have hD_pos : 0 < D := Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (q0.coeff i).den_pos)
  let P : Polynomial ℤ := ∑ i ∈ Finset.range (q0.natDegree + 1),
    Polynomial.C ((q0.coeff i).num * (D / (q0.coeff i).den)) * Polynomial.X ^ i
  have hP_map : Polynomial.map (algebraMap ℤ ℚ) P = Polynomial.C (D : ℚ) * q0 := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp [P]
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : j < q0.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Int.cast_mul]
        have hdvd : ((q0.coeff j).den : ℤ) ∣ D :=
          Finset.dvd_prod_of_mem (fun i => ((q0.coeff i).den : ℤ))
            (Finset.mem_range.mpr hj)
        have hmul_div : ((D / (q0.coeff j).den : ℤ) : ℚ) = (D : ℚ) / ((q0.coeff j).den : ℚ) := by
          have hdenQ : ((q0.coeff j).den : ℚ) ≠ 0 := by exact_mod_cast (q0.coeff j).den_nz
          rw [Int.cast_div hdvd hdenQ]
          simp
        rw [hmul_div]
        have hqd : ((q0.coeff j).num : ℚ) / ((q0.coeff j).den : ℚ) = q0.coeff j :=
          Rat.num_div_den (q0.coeff j)
        calc
          ((q0.coeff j).num : ℚ) * ((D : ℚ) / ((q0.coeff j).den : ℚ))
              = (D : ℚ) * (((q0.coeff j).num : ℚ) / ((q0.coeff j).den : ℚ)) := by ring
          _ = (D : ℚ) * q0.coeff j := by rw [hqd]
      · intro i _ hij
        have hji : j ≠ i := fun h => hij h.symm
        simp only [Polynomial.coeff_C_mul_X_pow, hji, ↓reduceIte]
      · intro hj'; exact (hj' (Finset.mem_range.mpr hj)).elim
    · have hj_ge : q0.natDegree < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj_ge, mul_zero]
      rw [Finset.sum_eq_zero (fun i hi => ?_)]
      · simp
      · have hij : j ≠ i := by
          have := Finset.mem_range.mp hi
          omega
        simp only [Polynomial.coeff_C_mul_X_pow, hij, ↓reduceIte]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hP_map
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hc0 : Polynomial.C (D : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hD0
    rcases mul_eq_zero.mp hP_map.symm with hC | hq0'
    · exact hc0 hC
    · exact hq0_ne hq0'
  have hP_root : Polynomial.aeval α P = 0 := by
    have hmap : Polynomial.aeval α P =
        Polynomial.aeval α (Polynomial.map (algebraMap ℤ ℚ) P) := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [hmap, hP_map, map_mul, hq0_root, mul_zero]
  let d : ℕ := P.natDegree
  let PR : Polynomial ℝ := Polynomial.map (algebraMap ℤ ℝ) P
  have hPR_ne : PR ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr hP_ne
  let S_roots : Finset ℝ := PR.roots.toFinset.erase α
  let δ_root : ℝ := if hS : S_roots.Nonempty then
    S_roots.inf' hS (fun r => |α - r|) else 1
  have hδ_pos : 0 < δ_root := by
    dsimp [δ_root]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      intro r hr
      exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hr).1))
    · exact zero_lt_one
  let C_P : ℝ := (∑ j ∈ Finset.range (d + 1),
    |(P.coeff j : ℝ)| * (j : ℝ) * (|α| + 1) ^ (j - 1)) + 1
  have hC_pos : 0 < C_P := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (d + 1),
        |(P.coeff j : ℝ)| * (j : ℝ) * (|α| + 1) ^ (j - 1) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    linarith
  obtain ⟨n2, hn2⟩ := exists_nat_gt C_P
  obtain ⟨n3, hn3⟩ := exists_nat_one_div_lt hδ_pos
  let n : ℕ := max (d + n2 + 1) (n3 + 1)
  obtain ⟨p, q, hq1, hne_pq, happrox⟩ := hLiouville n
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le_q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq_pow_ge : ((n + 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ n := by
    have h2 : 2 ^ n ≥ n + 1 := by
      clear hLiouville hn2 hn3 happrox
      induction n with
      | zero => norm_num
      | succ m ihm =>
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ']
        omega
    have h2R : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2
    exact le_trans h2R (pow_le_pow_left₀ (by norm_num) h2_le_q n)
  have h_not_root : Polynomial.aeval ((p : ℝ) / (q : ℝ)) P ≠ 0 := by
    intro h0
    have heval0 : PR.eval ((p : ℝ) / (q : ℝ)) = 0 := by
      dsimp [PR]
      rw [Polynomial.eval_map]
      exact h0
    have hmem_roots : (p : ℝ) / (q : ℝ) ∈ S_roots := by
      rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_roots hPR_ne]
      exact ⟨hne_pq.symm, heval0⟩
    have hle_dist : δ_root ≤ |α - (p : ℝ) / (q : ℝ)| := by
      have hS : S_roots.Nonempty := ⟨_, hmem_roots⟩
      dsimp [δ_root]
      simp only [hS, ↓reduceDIte]
      exact Finset.inf'_le (fun r => |α - r|) hmem_roots
    have hn_ge : n3 + 1 ≤ n := le_max_right _ _
    have hq_n_ge : ((n3 + 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ n :=
      le_trans (by exact_mod_cast (by omega : n3 + 1 ≤ n + 1)) hq_pow_ge
    have h1_div_lt : 1 / ((q : ℝ) ^ n) < δ_root := by
      have hpos_n : (0 : ℝ) < ((n3 + 1 : ℕ) : ℝ) := by positivity
      have hle_div : 1 / ((q : ℝ) ^ n) ≤ 1 / ((n3 + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hpos_n hq_n_ge
      have hn3' : 1 / ((n3 : ℝ) + 1) < δ_root := hn3
      push_cast at hle_div
      linarith
    linarith
  let P_int_val : ℤ := ∑ j ∈ Finset.range (d + 1),
    P.coeff j * p ^ j * (q : ℤ) ^ (d - j)
  have hP_int_ne : P_int_val ≠ 0 := by
    intro h0
    apply h_not_root
    have h_eq : (q : ℝ) ^ d * Polynomial.aeval ((p : ℝ) / (q : ℝ)) P = (P_int_val : ℝ) := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum]
      push_cast [P_int_val]
      simp only [zsmul_eq_mul]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (q : ℝ) ^ d = (q : ℝ) ^ j * (q : ℝ) ^ (d - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hj_le]
      rw [hpow, div_pow]
      have hqj_ne : (q : ℝ) ^ j ≠ 0 := (pow_pos hqR_pos j).ne'
      calc (q : ℝ) ^ j * (q : ℝ) ^ (d - j) *
            ((P.coeff j : ℝ) * ((p : ℝ) ^ j / (q : ℝ) ^ j))
          = (P.coeff j : ℝ) * (p : ℝ) ^ j * (q : ℝ) ^ (d - j) *
              ((q : ℝ) ^ j / (q : ℝ) ^ j) := by ring
        _ = (P.coeff j : ℝ) * (p : ℝ) ^ j * (q : ℝ) ^ (d - j) := by
          rw [div_self hqj_ne, mul_one]
    rw [h0, Int.cast_zero] at h_eq
    rcases mul_eq_zero.mp h_eq with hqd0 | hres
    · exact absurd hqd0 (pow_pos hqR_pos d).ne'
    · exact hres
  have h_lower : 1 / (q : ℝ) ^ d ≤ |Polynomial.aeval ((p : ℝ) / (q : ℝ)) P| := by
    have h1_le : (1 : ℝ) ≤ |(P_int_val : ℝ)| := by
      have : 1 ≤ P_int_val.natAbs := Int.natAbs_pos.mpr hP_int_ne
      have h1' : (1 : ℝ) ≤ (P_int_val.natAbs : ℝ) := by exact_mod_cast this
      simpa [← Int.cast_abs] using h1'
    have h_eq : |(q : ℝ) ^ d * Polynomial.aeval ((p : ℝ) / (q : ℝ)) P| = |(P_int_val : ℝ)| := by
      congr 1
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum]
      push_cast [P_int_val]
      simp only [zsmul_eq_mul]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (q : ℝ) ^ d = (q : ℝ) ^ j * (q : ℝ) ^ (d - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hj_le]
      rw [hpow, div_pow]
      have hqj_ne : (q : ℝ) ^ j ≠ 0 := (pow_pos hqR_pos j).ne'
      calc (q : ℝ) ^ j * (q : ℝ) ^ (d - j) *
            ((P.coeff j : ℝ) * ((p : ℝ) ^ j / (q : ℝ) ^ j))
          = (P.coeff j : ℝ) * (p : ℝ) ^ j * (q : ℝ) ^ (d - j) *
              ((q : ℝ) ^ j / (q : ℝ) ^ j) := by ring
        _ = (P.coeff j : ℝ) * (p : ℝ) ^ j * (q : ℝ) ^ (d - j) := by
          rw [div_self hqj_ne, mul_one]
    rw [abs_mul, abs_of_pos (pow_pos hqR_pos d)] at h_eq
    rw [div_le_iff₀' (pow_pos hqR_pos d)]
    linarith
  have hpq_le_1 : |α - (p : ℝ) / (q : ℝ)| ≤ 1 := by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by linarith)
    have hdiv_le1 : 1 / (q : ℝ) ^ n ≤ 1 := (div_le_one (by positivity)).mpr hq_ge1
    linarith
  have hpq_abs : |(p : ℝ) / (q : ℝ)| ≤ |α| + 1 := by
    have h1 : |(p : ℝ) / (q : ℝ)| = |(p : ℝ) / (q : ℝ) - α + α| := by ring_nf
    rw [h1]
    have := abs_add_le ((p : ℝ) / (q : ℝ) - α) α
    rw [abs_sub_comm] at this
    linarith
  have h_upper : |Polynomial.aeval ((p : ℝ) / (q : ℝ)) P| ≤ C_P * |α - (p : ℝ) / (q : ℝ)| := by
    have hdiff : Polynomial.aeval ((p : ℝ) / (q : ℝ)) P =
        Polynomial.aeval ((p : ℝ) / (q : ℝ)) P - Polynomial.aeval α P := by
      rw [hP_root, sub_zero]
    rw [hdiff, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d),
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), ← Finset.sum_sub_distrib]
    simp only [zsmul_eq_mul]
    have hfac : (∑ j ∈ Finset.range (d + 1),
        ((P.coeff j : ℝ) * ((p : ℝ) / (q : ℝ)) ^ j - (P.coeff j : ℝ) * α ^ j)) =
        ((p : ℝ) / (q : ℝ) - α) * ∑ j ∈ Finset.range (d + 1),
          (P.coeff j : ℝ) * ∑ t ∈ Finset.range j, ((p : ℝ) / (q : ℝ)) ^ t * α ^ (j - 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← mul_sub, pow_sub_pow_eq_sum α ((p : ℝ) / (q : ℝ)) j]
      ring
    rw [hfac, abs_mul, abs_sub_comm ((p : ℝ) / (q : ℝ)) α, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc
      |∑ j ∈ Finset.range (d + 1),
          (P.coeff j : ℝ) * ∑ t ∈ Finset.range j, ((p : ℝ) / (q : ℝ)) ^ t * α ^ (j - 1 - t)|
          ≤ ∑ j ∈ Finset.range (d + 1), |(P.coeff j : ℝ) *
              ∑ t ∈ Finset.range j, ((p : ℝ) / (q : ℝ)) ^ t * α ^ (j - 1 - t)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (d + 1), |(P.coeff j : ℝ)| * (j : ℝ) * (|α| + 1) ^ (j - 1) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [abs_mul]
            have hsum_t : |∑ t ∈ Finset.range j, ((p : ℝ) / (q : ℝ)) ^ t * α ^ (j - 1 - t)| ≤
                (j : ℝ) * (|α| + 1) ^ (j - 1) := by
              calc
                |∑ t ∈ Finset.range j, ((p : ℝ) / (q : ℝ)) ^ t * α ^ (j - 1 - t)|
                    ≤ ∑ t ∈ Finset.range j, |((p : ℝ) / (q : ℝ)) ^ t * α ^ (j - 1 - t)| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _t ∈ Finset.range j, (|α| + 1) ^ (j - 1) := by
                      refine Finset.sum_le_sum (fun t ht => ?_)
                      have htj : t < j := Finset.mem_range.mp ht
                      rw [abs_mul, abs_pow, abs_pow]
                      calc
                        |(p : ℝ) / (q : ℝ)| ^ t * |α| ^ (j - 1 - t)
                            ≤ (|α| + 1) ^ t * (|α| + 1) ^ (j - 1 - t) :=
                              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hpq_abs t)
                                (pow_le_pow_left₀ (abs_nonneg _) (by linarith) (j - 1 - t))
                                (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by positivity) t)
                        _ = (|α| + 1) ^ (t + (j - 1 - t)) := (pow_add _ _ _).symm
                        _ = (|α| + 1) ^ (j - 1) := by
                              have heq : t + (j - 1 - t) = j - 1 := by omega
                              rw [heq]
                _ = (j : ℝ) * (|α| + 1) ^ (j - 1) := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have := mul_le_mul_of_nonneg_left hsum_t (abs_nonneg (P.coeff j : ℝ))
            linarith
      _ ≤ C_P := by dsimp [C_P]; linarith
  have hlt_contr : 1 / (q : ℝ) ^ d < 1 / (q : ℝ) ^ d := by
    have hn_ge : d + n2 + 1 ≤ n := le_max_left _ _
    have hpow_split : (q : ℝ) ^ n = (q : ℝ) ^ d * (q : ℝ) ^ (n - d) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have h2_le_qnd : C_P < (q : ℝ) ^ (n - d) := by
      have h2_ge : (n - d : ℕ) ≤ 2 ^ (n - d) := by
        clear hLiouville hn2 hn3 happrox
        induction (n - d) with
        | zero => norm_num
        | succ m ihm =>
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ']
          omega
      have hnd_ge : n2 ≤ n - d := by omega
      have h2R : (n2 : ℝ) ≤ (2 : ℝ) ^ (n - d) := by exact_mod_cast le_trans hnd_ge h2_ge
      have hq_ge : (2 : ℝ) ^ (n - d) ≤ (q : ℝ) ^ (n - d) :=
        pow_le_pow_left₀ (by norm_num) h2_le_q (n - d)
      linarith
    have h1 : C_P * (q : ℝ) ^ d < (q : ℝ) ^ n := by
      rw [hpow_split, mul_comm C_P]
      exact mul_lt_mul_of_pos_left h2_le_qnd (pow_pos hqR_pos d)
    have h2 : 1 / ((q : ℝ) ^ n) < 1 / (C_P * (q : ℝ) ^ d) :=
      one_div_lt_one_div_of_lt (mul_pos hC_pos (pow_pos hqR_pos d)) h1
    have h3 : C_P * |α - (p : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) ^ d) := by
      have := mul_lt_mul_of_pos_left happrox hC_pos
      have heq : C_P * (1 / ((q : ℝ) ^ n)) < 1 / ((q : ℝ) ^ d) := by
        rw [mul_one_div, div_lt_div_iff₀ (pow_pos hqR_pos n) (pow_pos hqR_pos d), one_mul]
        exact h1
      linarith
    linarith
  exact lt_irrefl _ hlt_contr


end GridRounding



/-! ## Section 5: Explicit `PermTest → LossTable` Compiler (§3, §6, §7.5) -/

section PermTestCompiler

/-- Signed integer representation `(isNeg, mag)` matching `encodeInt` (`Bool × ℕ` for `Primrec`). -/
abbrev IntRep := Bool × ℕ

/-- Convert `ℤ` to `IntRep`. -/
def intToIntRep : ℤ → IntRep
  | Int.ofNat n => (false, n)
  | Int.negSucc n => (true, n)

/-- Convert `IntRep` to `ℤ`. -/
def intRepToInt (r : IntRep) : ℤ :=
  if r.1 then Int.negSucc r.2 else Int.ofNat r.2

/-- Decode natural code into `IntRep`. -/
def decodeIntRep (n : ℕ) : IntRep :=
  let p := Nat.unpair n
  (decide (p.1 ≠ 0), p.2)

/-- Decode natural code into `ℤ` matching `encodeInt`. -/
def decodeInt (n : ℕ) : ℤ :=
  intRepToInt (decodeIntRep n)

lemma decodeIntRep_encodeInt (z : ℤ) : decodeIntRep (encodeInt z) = intToIntRep z := by
  cases z with
  | ofNat n => simp [encodeInt, decodeIntRep, intToIntRep]
  | negSucc n => simp [encodeInt, decodeIntRep, intToIntRep]

lemma decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z := by
  rw [decodeInt, decodeIntRep_encodeInt]
  cases z with
  | ofNat n => rfl
  | negSucc n => rfl

lemma primrec_decodeIntRep : Primrec decodeIntRep := by
  unfold decodeIntRep
  have h1 : Primrec (fun n : ℕ => (Nat.unpair n).1) := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec (fun n : ℕ => (Nat.unpair n).2) := Primrec.snd.comp Primrec.unpair
  have hb : Primrec (fun n : ℕ => decide ((Nat.unpair n).1 ≠ 0)) :=
    (Primrec.not.comp ((PrimrecRel.decide Primrec.eq).comp h1 (Primrec.const 0))).of_eq
      (fun n => by by_cases h : (Nat.unpair n).1 = 0 <;> simp [h])
  exact (hb.pair h2).of_eq (fun _ => rfl)

/-- Convert `List Bool` into a bitmask integer matching `maskToBoolList`. -/
def boolListToMask : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * boolListToMask bs

lemma boolListToMask_lt (bs : List Bool) : boolListToMask bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [boolListToMask]
  | cons b bs ih =>
    simp only [boolListToMask, List.length_cons, pow_succ]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    · simp only [↓reduceIte]
      omega

lemma boolListToMask_maskToBoolList (n m : ℕ) (hm : m < 2 ^ n) :
    boolListToMask (maskToBoolList n m) = m := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := Nat.lt_one_iff.mp (by simpa using hm)
    simp [hm0, maskToBoolList, boolListToMask]
  | succ n ih =>
    have hm2 : m / 2 < 2 ^ n := by
      rw [pow_succ] at hm
      omega
    have ih' := ih (m / 2) hm2
    simp only [maskToBoolList, boolListToMask, ih']
    by_cases hmod : m % 2 = 1
    · simp [hmod]; omega
    · simp [hmod]; omega

lemma maskToBoolList_boolListToMask (bs : List Bool) :
    maskToBoolList bs.length (boolListToMask bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, maskToBoolList, boolListToMask]
    have hdiv : ((if b then 1 else 0) + 2 * boolListToMask bs) / 2 = boolListToMask bs := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        omega
      · simp only [↓reduceIte]
        omega
    have hmod : decide (((if b then 1 else 0) + 2 * boolListToMask bs) % 2 = 1) = b := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [decide_eq_false_iff_not]
        omega
      · simp only [↓reduceIte]
        rw [decide_eq_true_iff]
        omega
    rw [hdiv, hmod, ih]

lemma primrec_boolListToMask : Primrec boolListToMask := by
  have heq : ∀ bs : List Bool,
      boolListToMask bs = bs.foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0 := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [boolListToMask, ih]
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) =>
      (if p.1 then 1 else 0) + 2 * p.2) := by
    refine Primrec₂.mk ?_
    have hb : Primrec (fun p : List Bool × (Bool × ℕ) => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hacc : Primrec (fun p : List Bool × (Bool × ℕ) => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hbit : Primrec (fun p : List Bool × (Bool × ℕ) => if p.2.1 then 1 else 0) :=
      Primrec.ite (Primrec.eq.comp hb (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
    exact Primrec.nat_add.comp hbit (Primrec.nat_mul.comp (Primrec.const 2) hacc)
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep).of_eq
    (fun bs => (heq bs).symm)

/-- Decode a natural code `x` into a `PermTest` inverse to `encodePermTest`. -/
def decodePermTest (x : ℕ) : PermTest :=
  let p1 := Nat.unpair x
  let p2 := Nat.unpair p1.2
  let words := (decodeNatList p2.1).map (fun wc => (decodeNatList wc).map decodeInt)
  let tt := (decodeNatList p2.2).map (fun b => decide (b = 1))
  { numGens := p1.1
    words := words
    accept := fun bs => tt.getD (boolListToMask bs) false }

lemma decodePermTest_encodePermTest (T : PermTest) :
    (decodePermTest (encodePermTest T)).numGens = T.numGens ∧
    (decodePermTest (encodePermTest T)).words = T.words ∧
    ∀ bs, bs.length = T.words.length →
      (decodePermTest (encodePermTest T)).accept bs = T.accept bs := by
  unfold decodePermTest encodePermTest
  simp only [Nat.unpair_pair, decodeNatList_encodeNatList, List.map_map]
  refine ⟨trivial, ?_, ?_⟩
  · refine list_map_eq_self (fun w _ => ?_)
    simp only [Function.comp_apply, decodeNatList_encodeNatList, List.map_map]
    exact list_map_eq_self (fun z _ => decodeInt_encodeInt z)
  · intro bs hbs
    let m := boolListToMask bs
    have hm_lt : m < 2 ^ T.words.length := by
      rw [← hbs]
      exact boolListToMask_lt bs
    have hmask : maskToBoolList T.words.length m = bs := by
      simpa [hbs, m] using maskToBoolList_boolListToMask bs
    let tt : List Bool := (List.range (2 ^ T.words.length)).map
      ((fun b => decide (b = 1)) ∘
        fun k => if T.accept (maskToBoolList T.words.length k) then 1 else 0)
    have hlen_tt : m < tt.length := by
      simpa [tt] using hm_lt
    have hget : tt.getD m false = decide
        ((if T.accept (maskToBoolList T.words.length m) then (1 : ℕ) else 0) = 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_tt]
      simp [tt, List.getElem_map, List.getElem_range]
    change tt.getD m false = T.accept bs
    rw [hget, hmask]
    cases T.accept bs <;> simp

lemma evalWord_eq_of_gens {s n1 n2 : ℕ} (hn : n1 = n2)
    (g1 : Fin n1 → Equiv.Perm (Fin s)) (g2 : Fin n2 → Equiv.Perm (Fin s))
    (hgens : ∀ i : Fin n1, g1 i = g2 (Fin.cast hn i)) (w : List ℤ) :
    evalWord g1 w = evalWord g2 w := by
  subst hn
  have hfeq : g1 = g2 := funext hgens
  subst hfeq
  rfl

theorem testValue_decodePermTest_encodePermTest (T : PermTest) :
    testValue (decodePermTest (encodePermTest T)) = testValue T := by
  obtain ⟨hnum, hwords, hacc⟩ := decodePermTest_encodePermTest T
  unfold testValue
  congr 1
  ext r
  constructor
  · rintro ⟨M, rfl⟩
    refine ⟨⟨M.size, M.hSize, fun i => M.gens (Fin.cast hnum.symm i)⟩, ?_⟩
    congr 1
    unfold acceptanceFrac
    congr 1
    congr 1
    refine congrArg Finset.card (Finset.filter_congr (fun v _ => ?_))
    unfold vertexPasses
    have hmap : T.words.map (fun w => decide (evalWord (fun i =>
        M.gens (Fin.cast hnum.symm i)) w v = v)) =
        (decodePermTest (encodePermTest T)).words.map
          (fun w => decide (evalWord M.gens w v = v)) := by
      rw [hwords]
      refine List.map_congr_left (fun w _ => ?_)
      have hev := evalWord_eq_of_gens hnum.symm
        (fun i => M.gens (Fin.cast hnum.symm i)) M.gens
        (fun i => by simp) w
      rw [hev]
    rw [← hmap]
    have ha := hacc (T.words.map (fun w =>
        decide (evalWord (fun i => M.gens (Fin.cast hnum.symm i)) w v = v)))
      (List.length_map _)
    rw [ha]
  · rintro ⟨M, rfl⟩
    refine ⟨⟨M.size, M.hSize, fun i => M.gens (Fin.cast hnum i)⟩, ?_⟩
    congr 1
    unfold acceptanceFrac
    congr 1
    congr 1
    refine congrArg Finset.card (Finset.filter_congr (fun v _ => ?_))
    unfold vertexPasses
    have hmap : (decodePermTest (encodePermTest T)).words.map (fun w =>
        decide (evalWord (fun i => M.gens (Fin.cast hnum i)) w v = v)) =
        T.words.map (fun w => decide (evalWord M.gens w v = v)) := by
      rw [hwords]
      refine List.map_congr_left (fun w _ => ?_)
      have hev := evalWord_eq_of_gens hnum
        (fun i => M.gens (Fin.cast hnum i)) M.gens
        (fun i => by simp) w
      rw [hev]
    rw [hmap]
    have ha := hacc (T.words.map (fun w => decide (evalWord M.gens w v = v)))
      (List.length_map _)
    rw [ha]

/-! ### Name System, Suffix Step Relations & Closed-Form §7.5 Parameters -/

/-- Index of a signed generator letter `IntRep` inside `[0, 1 + 2 * g)`. -/
def letterNameIdxRep (g : ℕ) (r : IntRep) : ℕ :=
  if r.1 = false then
    if r.2 = 0 then 0 else if r.2 ≤ g then 1 + (r.2 - 1) else 0
  else
    if r.2 + 1 ≤ g then 1 + g + r.2 else 0

/-- Index of a signed generator letter `z : ℤ` inside `[0, 1 + 2 * g)`. -/
def letterNameIdx (g : ℕ) (z : ℤ) : ℕ :=
  letterNameIdxRep g (intToIntRep z)

lemma letterNameIdxRep_lt (g : ℕ) (r : IntRep) : letterNameIdxRep g r < 1 + 2 * g := by
  unfold letterNameIdxRep
  by_cases hneg : r.1 = false
  · simp only [hneg, ↓reduceIte]
    by_cases h0 : r.2 = 0
    · simp [h0]
    · by_cases hle : r.2 ≤ g
      · simp [h0, hle]; omega
      · simp [h0, hle]
  · simp only [hneg]
    by_cases hle : r.2 + 1 ≤ g
    · simp [hle]; omega
    · simp [hle]

lemma letterNameIdx_lt (g : ℕ) (z : ℤ) : letterNameIdx g z < 1 + 2 * g :=
  letterNameIdxRep_lt g (intToIntRep z)

/-- Total number of formal names (`1`, generators, inverses, and nonempty suffixes). -/
def totalOpsData (g : ℕ) (lens : List ℕ) : ℕ :=
  1 + 2 * g + lens.sum

def totalOps (T : PermTest) : ℕ :=
  totalOpsData T.numGens (T.words.map List.length)

lemma totalOpsData_pos (g : ℕ) (lens : List ℕ) : 0 < totalOpsData g lens := by
  unfold totalOpsData
  omega

lemma totalOps_pos (T : PermTest) : 0 < totalOps T :=
  totalOpsData_pos T.numGens (T.words.map List.length)

/-- Offset of the suffixes of word `r` inside `[1 + 2 * g, totalOps)`. -/
def wordOffsetData (g : ℕ) (lens : List ℕ) (r : ℕ) : ℕ :=
  1 + 2 * g + (lens.take r).sum

def wordOffset (T : PermTest) (r : ℕ) : ℕ :=
  wordOffsetData T.numGens (T.words.map List.length) r

/-- Name index of the suffix of word `r` starting at position `p`. -/
def suffixNameIdxData (g : ℕ) (lens : List ℕ) (r p : ℕ) : ℕ :=
  if p < lens.getD r 0 then wordOffsetData g lens r + p else 0

def suffixNameIdx (T : PermTest) (r p : ℕ) : ℕ :=
  suffixNameIdxData T.numGens (T.words.map List.length) r p

lemma list_sum_take_add_getD_le (lens : List ℕ) (r : ℕ) (hr : r < lens.length) :
    (lens.take r).sum + lens.getD r 0 ≤ lens.sum := by
  induction lens generalizing r with
  | nil => simp at hr
  | cons a xs ih =>
    cases r with
    | zero =>
      simp [List.take, List.sum_cons]
    | succ r =>
      have hr' : r < xs.length := by simpa using hr
      have ih' := ih r hr'
      simp only [List.take_succ_cons, List.sum_cons, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ] at ih' ⊢
      omega

lemma suffixNameIdxData_lt (g : ℕ) (lens : List ℕ) (r p : ℕ) :
    suffixNameIdxData g lens r p < totalOpsData g lens := by
  unfold suffixNameIdxData totalOpsData wordOffsetData
  by_cases hp : p < lens.getD r 0
  · simp only [hp, ↓reduceIte]
    by_cases hr : r < lens.length
    · have hle := list_sum_take_add_getD_le lens r hr
      omega
    · have hget0 : lens.getD r 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hr)]
        rfl
      omega
  · rw [List.getD_eq_getElem?_getD] at hp ⊢
    simp only [hp, ↓reduceIte]
    omega

lemma suffixNameIdx_lt (T : PermTest) (r p : ℕ) : suffixNameIdx T r p < totalOps T :=
  suffixNameIdxData_lt T.numGens (T.words.map List.length) r p

/-- Name index of tested word `r` (empty word maps to `0`). -/
def wordNameIdx (T : PermTest) (r : ℕ) : ℕ :=
  suffixNameIdx T r 0

lemma wordNameIdx_lt (T : PermTest) (r : ℕ) : wordNameIdx T r < totalOps T :=
  suffixNameIdx_lt T r 0

/-- Retained formal relations `(u, v, w)` representing `u = v * w`. -/
def opRelListRep (g : ℕ) (words : List (List IntRep)) : List (ℕ × ℕ × ℕ) :=
  let lens := words.map List.length
  let nOps := totalOpsData g lens
  let idRels := (List.range nOps).map (fun u => (u, u, 0))
  let invRels := (List.range g).flatMap (fun s => [(0, 1 + s, 1 + g + s), (0, 1 + g + s, 1 + s)])
  let stepRels := (List.range words.length).flatMap (fun r =>
    let w := words.getD r []
    (List.range w.length).map (fun p =>
      (suffixNameIdxData g lens r p,
       letterNameIdxRep g (w.getD p (false, 0)),
       suffixNameIdxData g lens r (p + 1))))
  idRels ++ invRels ++ stepRels

def opRelList (T : PermTest) : List (ℕ × ℕ × ℕ) :=
  opRelListRep T.numGens (T.words.map (List.map intToIntRep))

lemma opRelList_lt (T : PermTest) (rel : ℕ × ℕ × ℕ) (hmem : rel ∈ opRelList T) :
    rel.1 < totalOps T ∧ rel.2.1 < totalOps T ∧ rel.2.2 < totalOps T := by
  unfold opRelList opRelListRep at hmem
  unfold totalOps
  have hlen_eq : (T.words.map (List.map intToIntRep)).map List.length =
      T.words.map List.length := by
    rw [List.map_map]
    exact List.map_congr_left (fun w _ => List.length_map _)
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.length_map, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (⟨u, hu, rfl⟩ | ⟨s, hs, hinv⟩) | ⟨r, hr, p, hp, rfl⟩
  · rw [hlen_eq] at hu
    exact ⟨hu, hu, totalOpsData_pos _ _⟩
  · have hlt1 : 1 + s < totalOpsData T.numGens (T.words.map List.length) := by
      unfold totalOpsData; omega
    have hlt2 : 1 + T.numGens + s < totalOpsData T.numGens (T.words.map List.length) := by
      unfold totalOpsData; omega
    rcases hinv with rfl | rfl
    · exact ⟨totalOpsData_pos _ _, hlt1, hlt2⟩
    · exact ⟨totalOpsData_pos _ _, hlt2, hlt1⟩
  · have hlt_l : letterNameIdxRep T.numGens
          (((T.words.map (List.map intToIntRep)).getD r []).getD p (false, 0)) <
        totalOpsData T.numGens (T.words.map List.length) :=
      lt_of_lt_of_le (letterNameIdxRep_lt _ _) (by unfold totalOpsData; omega)
    have hlen_eq : (T.words.map (List.length ∘ List.map intToIntRep)) =
        T.words.map List.length := by
      simp [Function.comp_apply]
    refine ⟨?_, hlt_l, ?_⟩
    · simpa [hlen_eq] using suffixNameIdxData_lt T.numGens (T.words.map List.length) r p
    · simpa [hlen_eq] using suffixNameIdxData_lt T.numGens (T.words.map List.length) r (p + 1)

/-- Helper evaluating a suffix slot indexed monotonically over a word list. -/
def evalSuffixAux {size nGens : ℕ} (gens : Fin nGens → Equiv.Perm (Fin size))
    (idx : ℕ) : List (List ℤ) → Equiv.Perm (Fin size)
  | [] => 1
  | w :: ws =>
    if idx < w.length then evalWord gens (w.drop idx)
    else evalSuffixAux gens (idx - w.length) ws

lemma evalSuffixAux_take {size nGens : ℕ} (gens : Fin nGens → Equiv.Perm (Fin size))
    (ws : List (List ℤ)) (r p : ℕ) (hr : r < ws.length) (hp : p < ws[r].length) :
    evalSuffixAux gens (((ws.map List.length).take r).sum + p) ws =
      evalWord gens (ws[r].drop p) := by
  induction ws generalizing r with
  | nil => simp at hr
  | cons w tl ih =>
    cases r with
    | zero =>
      simp only [List.take, List.sum_nil, zero_add, evalSuffixAux, List.getElem_cons_zero] at hp ⊢
      simp [hp]
    | succ r =>
      have hr' : r < tl.length := by simpa using hr
      have hp' : p < tl[r].length := by simpa using hp
      have ih' := ih r hr' hp'
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
      have hge : ¬ (w.length + (((tl.map List.length).take r).sum + p) < w.length) := by omega
      rw [evalSuffixAux, add_assoc]
      simp only [hge, ↓reduceIte]
      rw [show w.length + (((tl.map List.length).take r).sum + p) - w.length =
          ((tl.map List.length).take r).sum + p from by omega]
      exact ih'

/-- Canonical permutation evaluation of formal name `u` in `M : FinitePermModel T`. -/
def evalOpName (T : PermTest) (M : FinitePermModel T) (u : ℕ) : Equiv.Perm (Fin M.size) :=
  if h0 : u = 0 then 1
  else if h1 : u < 1 + T.numGens then
    M.gens ⟨u - 1, by omega⟩
  else if h2 : u < 1 + 2 * T.numGens then
    (M.gens ⟨u - (1 + T.numGens), by omega⟩).symm
  else
    evalSuffixAux M.gens (u - (1 + 2 * T.numGens)) T.words

lemma evalOpName_zero (T : PermTest) (M : FinitePermModel T) :
    evalOpName T M 0 = 1 := by
  simp [evalOpName]

lemma evalOpName_posGen (T : PermTest) (M : FinitePermModel T) {s : ℕ} (hs : s < T.numGens) :
    evalOpName T M (1 + s) = M.gens ⟨s, hs⟩ := by
  have h1 : 1 + s < 1 + T.numGens := by omega
  simp [evalOpName, h1]

lemma evalOpName_negGen (T : PermTest) (M : FinitePermModel T) {s : ℕ} (hs : s < T.numGens) :
    evalOpName T M (1 + T.numGens + s) = (M.gens ⟨s, hs⟩).symm := by
  have h0 : 1 + T.numGens + s ≠ 0 := by omega
  have h1 : ¬ (1 + T.numGens + s < 1 + T.numGens) := by omega
  have h2 : 1 + T.numGens + s < 1 + 2 * T.numGens := by omega
  simp only [evalOpName, h0, h1, h2, ↓reduceDIte]
  congr 1
  ext
  simp

lemma evalOpName_letterNameIdx (T : PermTest) (M : FinitePermModel T) (z : ℤ) :
    evalOpName T M (letterNameIdx T.numGens z) = evalLetter M.gens z := by
  unfold letterNameIdx letterNameIdxRep evalLetter
  cases z with
  | ofNat n =>
    simp only [intToIntRep, ↓reduceIte]
    by_cases hn0 : n = 0
    · simp [hn0, evalOpName_zero]
    · have hnz : (Int.ofNat n : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hn0
      have hpos : (0 : ℤ) < Int.ofNat n := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have habs : (Int.ofNat n).natAbs = n := rfl
      by_cases hle : n ≤ T.numGens
      · have hs : n - 1 < T.numGens := by omega
        simp only [hn0, hle, ↓reduceIte, hnz, habs, ↓reduceDIte, hpos]
        exact evalOpName_posGen T M hs
      · simp only [hn0, hle, ↓reduceIte, hnz, habs, ↓reduceDIte]
        exact evalOpName_zero T M
  | negSucc n =>
    simp only [intToIntRep, Bool.true_eq_false, ↓reduceIte]
    have hnz : Int.negSucc n ≠ 0 := Int.negSucc_ne_zero n
    have hnotpos : ¬ (0 : ℤ) < Int.negSucc n := not_lt.mpr (Int.negSucc_lt_zero n).le
    have habs : (Int.negSucc n).natAbs = n + 1 := rfl
    by_cases hle : n + 1 ≤ T.numGens
    · simp only [hle, ↓reduceIte, hnz, ↓reduceDIte, habs, hnotpos]
      rw [evalOpName_negGen T M (by omega)]
      congr 1
    · simp [hle, hnz, habs, evalOpName_zero]

lemma evalOpName_suffixNameIdx (T : PermTest) (M : FinitePermModel T) (r p : ℕ) :
    evalOpName T M (suffixNameIdx T r p) =
      evalWord M.gens ((T.words.getD r []).drop p) := by
  unfold suffixNameIdx suffixNameIdxData
  simp only [List.getD_eq_getElem?_getD]
  by_cases hr : r < T.words.length
  · have hlen_get : ((T.words.map List.length)[r]?).getD 0 = T.words[r].length := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hr]
      rfl
    have hw_eq : (T.words[r]?).getD [] = T.words[r] := by
      rw [List.getElem?_eq_getElem hr]
      rfl
    rw [hlen_get, hw_eq]
    by_cases hp : p < T.words[r].length
    · simp only [hp, ↓reduceIte]
      set u := wordOffsetData T.numGens (T.words.map List.length) r + p
      have hu_ge : 1 + 2 * T.numGens ≤ u := by
        dsimp [u]
        unfold wordOffsetData
        omega
      have hu0 : u ≠ 0 := by omega
      have hu1 : ¬ u < 1 + T.numGens := by omega
      have hu2 : ¬ u < 1 + 2 * T.numGens := by omega
      simp only [evalOpName, hu0, hu1, hu2, ↓reduceDIte]
      have hsub : u - (1 + 2 * T.numGens) =
          ((T.words.map List.length).take r).sum + p := by
        unfold u wordOffsetData; omega
      rw [hsub]
      exact evalSuffixAux_take M.gens T.words r p hr hp
    · simp only [hp, ↓reduceIte, evalOpName_zero]
      have hdrop : T.words[r].drop p = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hp)
      simp [hdrop, evalWord]
  · have hnone : (T.words.map List.length)[r]? = none := by
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hr)]
    have hnone_w : T.words[r]? = none :=
      List.getElem?_eq_none (Nat.le_of_not_lt hr)
    rw [hnone, hnone_w]
    simp [evalOpName_zero, evalWord]

lemma evalOpName_wordNameIdx (T : PermTest) (M : FinitePermModel T) (r : ℕ) :
    evalOpName T M (wordNameIdx T r) = evalWord M.gens (T.words.getD r []) := by
  simpa [wordNameIdx] using evalOpName_suffixNameIdx T M r 0

lemma evalOpName_rel_eq (T : PermTest) (M : FinitePermModel T) (rel : ℕ × ℕ × ℕ)
    (hmem : rel ∈ opRelList T) :
    evalOpName T M rel.1 = evalOpName T M rel.2.1 * evalOpName T M rel.2.2 := by
  unfold opRelList opRelListRep at hmem
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.length_map, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (⟨u, hu, rfl⟩ | ⟨s, hs, hinv⟩) | ⟨r, hr, p, hp, rfl⟩
  · simp [evalOpName_zero]
  · rcases hinv with rfl | rfl
    · simp only [evalOpName_zero, evalOpName_posGen T M hs, evalOpName_negGen T M hs]
      ext v; simp
    · simp only [evalOpName_zero, evalOpName_posGen T M hs, evalOpName_negGen T M hs]
      ext v; simp
  · have hw_len : ((T.words.map (List.map intToIntRep)).getD r []).length =
        (T.words.getD r []).length := by
      simp [List.getD_eq_getElem?_getD, hr]
    have hp' : p < (T.words.getD r []).length := hw_len ▸ hp
    have hlen_map : (T.words.map (List.map intToIntRep)).map List.length =
        T.words.map List.length := by
      simp [List.map_map, Function.comp_apply]
    have hlet_eq : ((T.words.map (List.map intToIntRep)).getD r []).getD p (false, 0) =
        intToIntRep ((T.words.getD r []).getD p 0) := by
      have hw : (T.words.map (List.map intToIntRep)).getD r [] =
          (T.words.getD r []).map intToIntRep := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr]
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
        rfl
      rw [hw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp']
      conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp']
      rfl
    change evalOpName T M (suffixNameIdxData T.numGens
        ((T.words.map (List.map intToIntRep)).map List.length) r p) =
      evalOpName T M (letterNameIdxRep T.numGens
        (((T.words.map (List.map intToIntRep)).getD r []).getD p (false, 0))) *
      evalOpName T M (suffixNameIdxData T.numGens
        ((T.words.map (List.map intToIntRep)).map List.length) r (p + 1))
    rw [hlen_map, hlet_eq]
    change evalOpName T M (suffixNameIdx T r p) =
      evalOpName T M (letterNameIdx T.numGens ((T.words.getD r []).getD p 0)) *
      evalOpName T M (suffixNameIdx T r (p + 1))
    rw [evalOpName_suffixNameIdx, evalOpName_letterNameIdx, evalOpName_suffixNameIdx]
    have hdrop : (T.words.getD r []).drop p =
        (T.words.getD r []).getD p 0 :: (T.words.getD r []).drop (p + 1) := by
      rw [List.drop_eq_getElem_cons hp']
      conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp']
      rfl
    rw [hdrop, evalWord, List.foldr_cons]
    rfl

/-! ### Closed-Form §7.5 Parameters (`q, l, B, T_tag, s0, h, H_buf, Z_num, N_buf, N0, P0`) -/

/-- Least exponent `k` with `n ≤ 2 ^ k` (via bounded `foldr` over `0..n`). -/
def minPow2Exp (n : ℕ) : ℕ :=
  (List.range (n + 1)).foldr (fun k acc => if n ≤ 2 ^ k then k else acc) n

lemma le_two_pow_minPow2Exp (n : ℕ) : n ≤ 2 ^ minPow2Exp n := by
  unfold minPow2Exp
  have hgen : ∀ L : List ℕ, n ≤ 2 ^ n → n ≤ 2 ^ (L.foldr (fun k acc =>
      if n ≤ 2 ^ k then k else acc) n) := by
    intro L hbase
    induction L with
    | nil => exact hbase
    | cons k tl ih =>
      dsimp [List.foldr]
      split_ifs with h
      · exact h
      · exact ih
  exact hgen _ (Nat.lt_two_pow_self.le)

lemma five_le_minPow2Exp_of_32_le {n : ℕ} (hn : 32 ≤ n) : 5 ≤ minPow2Exp n := by
  unfold minPow2Exp
  have hgen : ∀ L : List ℕ, (∀ k ∈ L, n ≤ 2 ^ k → 5 ≤ k) → 5 ≤ n →
      5 ≤ L.foldr (fun k acc => if n ≤ 2 ^ k then k else acc) n := by
    intro L hL hbase
    induction L with
    | nil => exact hbase
    | cons k tl ih =>
      dsimp [List.foldr]
      split_ifs with h
      · exact hL k (List.mem_cons_self) h
      · exact ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))
  refine hgen _ (fun k _ hk => ?_) (by omega)
  by_contra hlt
  have hk4 : k ≤ 4 := by omega
  have hpow : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hk4
  omega

lemma primrec_minPow2Exp : Primrec minPow2Exp := by
  unfold minPow2Exp
  have hstep : Primrec₂ (fun (n : ℕ) (p : ℕ × ℕ) => if n ≤ 2 ^ p.1 then p.1 else p.2) := by
    refine Primrec₂.mk ?_
    have hn : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
    have hk : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hacc : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    have hpow : Primrec (fun p : ℕ × ℕ × ℕ => 2 ^ p.2.1) :=
      primrec_nat_pow.comp (Primrec.const 2) hk
    have hcond : PrimrecPred (fun p : ℕ × ℕ × ℕ => p.1 ≤ 2 ^ p.2.1) :=
      Primrec.nat_le.comp hn hpow
    exact Primrec.ite hcond hk hacc
  exact Primrec.list_foldr (Primrec.list_range.comp Primrec.succ) Primrec.id hstep

/-- Effective clamped budget `D ∈ (0, 1)`. -/
def effD (D : ℚ) : ℚ :=
  if 0 < D ∧ D < 1 then D else 1 / 4

/-- Effective clamped upper rate `r0 > 0`. -/
def effR0 (r0 : ℚ) : ℚ :=
  if 0 < r0 then r0 else 1

/-- Effective clamped target rate `rt ∈ [r0' / 2, r0']`. -/
def effRt (r0 rt : ℚ) : ℚ :=
  let r0' := effR0 r0
  if r0' / 2 ≤ rt ∧ rt ≤ r0' then rt else r0'

lemma effD_bounds (D : ℚ) : 0 < effD D ∧ effD D < 1 := by
  unfold effD
  split_ifs with h
  · exact h
  · norm_num

lemma effR0_pos (r0 : ℚ) : 0 < effR0 r0 := by
  unfold effR0
  split_ifs with h
  · exact h
  · norm_num

lemma effRt_bounds (r0 rt : ℚ) : effR0 r0 / 2 ≤ effRt r0 rt ∧ effRt r0 rt ≤ effR0 r0 := by
  unfold effRt
  dsimp only
  split_ifs with h
  · exact h
  · have hr := effR0_pos r0
    exact ⟨by linarith, le_rfl⟩

lemma effRt_pos (r0 rt : ℚ) : 0 < effRt r0 rt := by
  have h1 := (effRt_bounds r0 rt).1
  have h2 := effR0_pos r0
  linarith

/-- Explicit integer & rational parameters for `PermTest → LossTable` (§3, §6, §7.5). -/
structure CompilerParams where
  mWords : ℕ
  nOps : ℕ
  numRels : ℕ
  D : ℚ
  r0 : ℚ
  rt : ℚ
  hnOps : 0 < nOps
  hD : 0 < D ∧ D < 1
  hr0 : 0 < r0
  hrt : r0 / 2 ≤ rt ∧ rt ≤ r0

def compilerParamsOf (T : PermTest) (D r0 rt : ℚ) : CompilerParams where
  mWords := T.words.length
  nOps := totalOps T
  numRels := (opRelList T).length
  D := effD D
  r0 := effR0 r0
  rt := effRt r0 rt
  hnOps := totalOps_pos T
  hD := effD_bounds D
  hr0 := effR0_pos r0
  hrt := effRt_bounds r0 rt

def CompilerParams.lSig (P : CompilerParams) : ℕ := 3 * (P.nOps - 1) + 1
def CompilerParams.kPow (P : CompilerParams) : ℕ := minPow2Exp (max 32 (2 * 9 ^ P.mWords))
def CompilerParams.q (P : CompilerParams) : ℕ := 2 ^ P.kPow
def CompilerParams.wSig (ℓ : ℕ) : ℕ := 2 ^ ℓ
def CompilerParams.aSig (P : CompilerParams) (ℓ : ℕ) : ℕ := 64 * P.q * CompilerParams.wSig ℓ
def CompilerParams.Sa (P : CompilerParams) : ℕ :=
  ∑ ℓ ∈ Finset.range P.lSig, P.aSig ℓ
def CompilerParams.numPsiTerms (P : CompilerParams) : ℕ :=
  P.numRels + P.nOps + 3 * P.mWords
def CompilerParams.K (P : CompilerParams) : ℕ :=
  1 + P.mWords + 2 * ∑ idx ∈ Finset.range P.numPsiTerms, 2 ^ idx
def CompilerParams.Gprod (P : CompilerParams) : ℕ :=
  ∏ ℓ ∈ Finset.range P.lSig, (1 + CompilerParams.wSig ℓ)
def CompilerParams.epsInv (P : CompilerParams) : ℕ :=
  1000 * P.q * P.K * (P.lSig + 1) * P.Gprod
def CompilerParams.eps (P : CompilerParams) : ℚ := 1 / (P.epsInv : ℚ)
def CompilerParams.B (P : CompilerParams) : ℕ := 100 * (P.Sa + P.K + 1)
def CompilerParams.T_tag (P : CompilerParams) : ℕ := 2 ^ (16 * (P.B + 1))
def CompilerParams.kInv (P : CompilerParams) : ℕ := Nat.ceil ((1 - P.D)⁻¹) + 1
def CompilerParams.s0 (P : CompilerParams) : ℕ :=
  2 ^ 14 * P.q * P.B + Nat.ceil (4 * P.r0) +
    P.kInv * (2 * P.q * P.B + Nat.ceil P.r0 + 5) + 4 * P.kInv + 32
def CompilerParams.h (P : CompilerParams) : ℕ :=
  P.kInv * (2 * P.q * P.B + P.s0 + Nat.ceil P.r0 + 5) + P.s0
def CompilerParams.H_buf (P : CompilerParams) : ℕ := P.h + P.s0
def CompilerParams.Z_num (P : CompilerParams) : ℕ :=
  ∏ ℓ ∈ Finset.range P.lSig, (2 ^ P.aSig ℓ + P.q - 1)
def CompilerParams.N_buf (P : CompilerParams) : ℕ :=
  P.Z_num * (2 ^ P.H_buf - 1)
def CompilerParams.N0 (P : CompilerParams) : ℕ :=
  2 ^ (1 + P.Sa + P.s0) - P.Z_num
def CompilerParams.M0 (P : CompilerParams) : ℕ :=
  P.q ^ (4 + P.lSig) * P.T_tag
def CompilerParams.M (P : CompilerParams) : ℕ := P.M0 * P.N_buf
def CompilerParams.P0_nat (P : CompilerParams) : ℕ :=
  P.B + P.lSig * P.kPow + P.h - 1
def CompilerParams.P0 (P : CompilerParams) : ℚ := (P.P0_nat : ℚ)
def CompilerParams.denom (P : CompilerParams) : ℚ := (P.P0 - P.rt) / P.D

lemma CompilerParams.lSig_pos (P : CompilerParams) : 0 < P.lSig := by
  unfold lSig; omega

lemma CompilerParams.five_le_kPow (P : CompilerParams) : 5 ≤ P.kPow :=
  five_le_minPow2Exp_of_32_le (le_max_left 32 _)

lemma CompilerParams.q_ge_32 (P : CompilerParams) : 32 ≤ P.q := by
  unfold q
  exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) P.five_le_kPow)

lemma CompilerParams.q_ge_two_nine (P : CompilerParams) : 2 * 9 ^ P.mWords ≤ P.q :=
  le_trans (le_max_right 32 _) (le_two_pow_minPow2Exp _)

lemma CompilerParams.K_pos (P : CompilerParams) : 0 < P.K := by
  unfold K; omega

lemma CompilerParams.Gprod_pos (P : CompilerParams) : 0 < P.Gprod := by
  unfold Gprod
  exact Finset.prod_pos (fun _ _ => by positivity)

lemma CompilerParams.epsInv_pos (P : CompilerParams) : 0 < P.epsInv := by
  unfold epsInv
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hK := P.K_pos
  have hG := P.Gprod_pos
  positivity

lemma CompilerParams.eps_pos (P : CompilerParams) : 0 < P.eps := by
  unfold eps
  exact one_div_pos.mpr (Nat.cast_pos.mpr P.epsInv_pos)

lemma CompilerParams.eps_mul_K_lt_one (P : CompilerParams) : P.eps * (P.K : ℚ) < 1 := by
  unfold eps epsInv
  have hq : (32 : ℚ) ≤ P.q := by exact_mod_cast P.q_ge_32
  have hK : (0 : ℚ) < P.K := Nat.cast_pos.mpr P.K_pos
  have hG : (1 : ℚ) ≤ P.Gprod := by exact_mod_cast P.Gprod_pos
  have hpos : (0 : ℚ) < (1000 * P.q * P.K * (P.lSig + 1) * P.Gprod : ℕ) := by
    exact_mod_cast P.epsInv_pos
  rw [one_div_mul_eq_div, div_lt_one (by exact_mod_cast P.epsInv_pos)]
  have hl : (1 : ℚ) ≤ (P.lSig : ℚ) + 1 := by
    linarith [show (0 : ℚ) ≤ (P.lSig : ℚ) from Nat.cast_nonneg _]
  have h2 : (1 : ℚ) ≤ ((P.lSig : ℚ) + 1) * (P.Gprod : ℚ) := by nlinarith
  have hq1 : (32 : ℚ) ≤ (P.q : ℚ) * (((P.lSig : ℚ) + 1) * (P.Gprod : ℚ)) := by nlinarith
  push_cast
  nlinarith [hq1]

lemma CompilerParams.B_pos (P : CompilerParams) : 100 ≤ P.B := by
  unfold B; omega

lemma CompilerParams.T_tag_pos (P : CompilerParams) : 0 < P.T_tag := by
  unfold T_tag; positivity

lemma CompilerParams.kInv_spec (P : CompilerParams) :
    0 < P.kInv ∧ (1 : ℚ) / (P.kInv : ℚ) ≤ 1 - P.D := by
  have h1mD : 0 < 1 - P.D := sub_pos.mpr P.hD.2
  have hk_pos : 0 < P.kInv := by unfold kInv; omega
  refine ⟨hk_pos, ?_⟩
  have hceil : (1 - P.D)⁻¹ ≤ (P.kInv : ℚ) := by
    unfold kInv
    push_cast
    linarith [Nat.le_ceil ((1 - P.D)⁻¹)]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hk_pos)]
  have h := mul_le_mul_of_nonneg_left hceil h1mD.le
  rwa [mul_inv_cancel₀ h1mD.ne'] at h

lemma CompilerParams.h_bounds (P : CompilerParams) :
    P.s0 ≤ P.h ∧
    2 * P.q * P.B + P.s0 + P.r0 + 5 ≤ (1 - P.D) * (P.h : ℚ) ∧
    2 * (P.h + P.s0) < 2 ^ P.s0 := by
  have hs0_ge32 : 32 ≤ P.s0 := by unfold s0; omega
  have hge : P.s0 ≤ P.h := by unfold h; omega
  have hkInv := P.kInv_spec
  have hk_posQ : (0 : ℚ) < (P.kInv : ℚ) := Nat.cast_pos.mpr hkInv.1
  have h1mD : (1 : ℚ) ≤ (P.kInv : ℚ) * (1 - P.D) := by
    have hk2 := hkInv.2
    rwa [div_le_iff₀ hk_posQ, mul_comm] at hk2
  have hceil_r0 : P.r0 ≤ (Nat.ceil P.r0 : ℚ) := Nat.le_ceil P.r0
  have hmain : (2 * P.q * P.B + P.s0 + P.r0 + 5 : ℚ) ≤ (1 - P.D) * (P.h : ℚ) := by
    have h1 : (P.h : ℚ) ≥ (P.kInv : ℚ) * ((2 * P.q * P.B + P.s0 + Nat.ceil P.r0 + 5 : ℕ) : ℚ) := by
      unfold h; push_cast; nlinarith
    have h2 : (1 - P.D) * (P.h : ℚ) ≥ ((1 - P.D) * (P.kInv : ℚ)) *
        ((2 * P.q * P.B + P.s0 + Nat.ceil P.r0 + 5 : ℕ) : ℚ) := by
      have := mul_le_mul_of_nonneg_left h1 (sub_pos.mpr P.hD.2).le
      linarith
    have h3 : ((1 - P.D) * (P.kInv : ℚ)) *
        ((2 * P.q * P.B + P.s0 + Nat.ceil P.r0 + 5 : ℕ) : ℚ) ≥
        1 * ((2 * P.q * P.B + P.s0 + Nat.ceil P.r0 + 5 : ℕ) : ℚ) := by
      refine mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    push_cast at h1 h2 h3
    linarith
  have hexp : 2 * (P.h + P.s0) < 2 ^ P.s0 := by
    have hs_dom : 4 * P.kInv ≤ P.s0 ∧ 2 * P.q * P.B + Nat.ceil P.r0 + 5 ≤ P.s0 := by
      have hk1 : 1 ≤ P.kInv := hkInv.1
      have hmul : 2 * P.q * P.B + Nat.ceil P.r0 + 5 ≤
          P.kInv * (2 * P.q * P.B + Nat.ceil P.r0 + 5) := Nat.le_mul_of_pos_left _ hk1
      unfold s0
      constructor <;> omega
    have hh_le : P.h ≤ P.kInv * (2 * P.s0) + P.s0 := by
      unfold h
      have harg : 2 * P.q * P.B + P.s0 + Nat.ceil P.r0 + 5 ≤ 2 * P.s0 := by omega
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ harg) _
    have h2hs_le : 2 * (P.h + P.s0) ≤ P.s0 * P.s0 + 4 * P.s0 := by
      have hk4 : 2 * P.kInv * (2 * P.s0) ≤ P.s0 * P.s0 := by
        calc
          2 * P.kInv * (2 * P.s0) = (4 * P.kInv) * P.s0 := by ring
          _ ≤ P.s0 * P.s0 := Nat.mul_le_mul_right _ hs_dom.1
      calc
        2 * (P.h + P.s0) ≤ 2 * (P.kInv * (2 * P.s0) + P.s0 + P.s0) := by omega
        _ = 2 * P.kInv * (2 * P.s0) + 4 * P.s0 := by ring
        _ ≤ P.s0 * P.s0 + 4 * P.s0 := Nat.add_le_add_right hk4 _
    have hpow_sq : ∀ n : ℕ, 32 ≤ n → n * n + 4 * n < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ]
        nlinarith
    exact lt_of_le_of_lt h2hs_le (hpow_sq P.s0 hs0_ge32)
  exact ⟨hge, hmain, hexp⟩

private lemma prod_one_add_inv_pow_le (L : ℕ) :
    ∏ ℓ ∈ Finset.range L, (1 + ((2 : ℚ) ^ (ℓ + 4))⁻¹) ≤ 2 - ((2 : ℚ) ^ (L + 2))⁻¹ := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [Finset.prod_range_succ]
    set x : ℚ := ((2 : ℚ) ^ (L + 4))⁻¹
    have hx_nn : 0 ≤ x := by positivity
    have h4x : ((2 : ℚ) ^ (L + 2))⁻¹ = 4 * x := by
      dsimp [x]
      rw [show L + 4 = L + 2 + 2 from by omega, pow_add]
      field
    have h2x : ((2 : ℚ) ^ (L + 1 + 2))⁻¹ = 2 * x := by
      dsimp [x]
      rw [show L + 4 = L + 1 + 2 + 1 from by omega, pow_add]
      field
    rw [h4x] at ih
    rw [h2x]
    have hmul : (∏ ℓ ∈ Finset.range L, (1 + ((2 : ℚ) ^ (ℓ + 4))⁻¹)) * (1 + x) ≤
        (2 - 4 * x) * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    nlinarith [sq_nonneg x]

lemma CompilerParams.Z_num_bounds (P : CompilerParams) :
    2 ^ P.Sa < P.Z_num ∧ P.Z_num < 2 ^ (1 + P.Sa) := by
  have hterm_ge : ∀ ℓ ∈ Finset.range P.lSig, 2 ^ P.aSig ℓ < 2 ^ P.aSig ℓ + P.q - 1 := by
    intro ℓ _
    have hq := P.q_ge_32
    omega
  have hgt : 2 ^ P.Sa < P.Z_num := by
    unfold Z_num Sa
    have hpow : 2 ^ (∑ ℓ ∈ Finset.range P.lSig, P.aSig ℓ) =
        ∏ ℓ ∈ Finset.range P.lSig, 2 ^ P.aSig ℓ := by
      induction P.lSig with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, pow_add, ih, Finset.prod_range_succ]
    rw [hpow]
    have hprod_lt : ∀ L : ℕ, 1 ≤ L →
        (∀ ℓ < L, 2 ^ P.aSig ℓ < 2 ^ P.aSig ℓ + P.q - 1) →
        ∏ ℓ ∈ Finset.range L, 2 ^ P.aSig ℓ <
          ∏ ℓ ∈ Finset.range L, (2 ^ P.aSig ℓ + P.q - 1) := by
      intro L hL
      induction L, hL using Nat.le_induction with
      | base =>
        intro hlt
        simpa using hlt 0 zero_lt_one
      | succ k _hk ih =>
        intro hlt
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have ih' := ih (fun ℓ hℓ => hlt ℓ (Nat.lt_succ_of_lt hℓ))
        have hlast := hlt k (Nat.lt_succ_self k)
        have hpos1 : 0 < ∏ ℓ ∈ Finset.range k, 2 ^ P.aSig ℓ :=
          Finset.prod_pos (fun _ _ => pow_pos (by norm_num) _)
        have hpos2 : 0 < 2 ^ P.aSig k := pow_pos (by norm_num) _
        nlinarith
    exact hprod_lt P.lSig P.lSig_pos (fun ℓ hℓ => hterm_ge ℓ (Finset.mem_range.mpr hℓ))
  have hlt : P.Z_num < 2 ^ (1 + P.Sa) := by
    have hnat_lt_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    have hrat_term : ∀ ℓ : ℕ,
        ((2 ^ P.aSig ℓ + P.q - 1 : ℕ) : ℚ) ≤
          ((2 ^ P.aSig ℓ : ℕ) : ℚ) * (1 + ((2 : ℚ) ^ (ℓ + 4))⁻¹) := by
      intro ℓ
      have hq32 := P.q_ge_32
      have hq_lt : P.q < 2 ^ P.q := Nat.lt_two_pow_self
      have ha_ge : P.q + (ℓ + 4) ≤ P.aSig ℓ := by
        unfold aSig wSig
        have h2l := hnat_lt_pow ℓ
        have h1 : 64 * P.q * 2 ^ ℓ ≥ 64 * P.q * (ℓ + 1) :=
          Nat.mul_le_mul_left _ h2l
        nlinarith
      have hnum_le : P.q - 1 ≤ 2 ^ (P.aSig ℓ - (ℓ + 4)) := by
        have h1 : P.q ≤ P.aSig ℓ - (ℓ + 4) := by omega
        exact le_trans (by omega : P.q - 1 ≤ 2 ^ P.q) (Nat.pow_le_pow_right (by norm_num) h1)
      have hnum_pow : (P.q - 1) * 2 ^ (ℓ + 4) ≤ 2 ^ P.aSig ℓ := by
        calc
          (P.q - 1) * 2 ^ (ℓ + 4) ≤ 2 ^ (P.aSig ℓ - (ℓ + 4)) * 2 ^ (ℓ + 4) :=
            Nat.mul_le_mul_right _ hnum_le
          _ = 2 ^ P.aSig ℓ := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hcast_le : ((P.q - 1 : ℕ) : ℚ) ≤
          ((2 ^ P.aSig ℓ : ℕ) : ℚ) * ((2 : ℚ) ^ (ℓ + 4))⁻¹ := by
        rw [le_mul_inv_iff₀ (by positivity)]
        exact_mod_cast hnum_pow
      have h2le : 1 ≤ 2 ^ P.aSig ℓ := Nat.one_le_two_pow
      have hcast_sum : ((2 ^ P.aSig ℓ + P.q - 1 : ℕ) : ℚ) =
          ((2 ^ P.aSig ℓ : ℕ) : ℚ) + ((P.q - 1 : ℕ) : ℚ) := by
        have hq1 : 1 ≤ P.q := by omega
        rw [show 2 ^ P.aSig ℓ + P.q - 1 = 2 ^ P.aSig ℓ + (P.q - 1) from by omega]
        push_cast; rfl
      rw [hcast_sum, mul_add, mul_one]
      linarith
    have hprod_le : (P.Z_num : ℚ) ≤
        ((2 ^ P.Sa : ℕ) : ℚ) * ∏ ℓ ∈ Finset.range P.lSig, (1 + ((2 : ℚ) ^ (ℓ + 4))⁻¹) := by
      unfold Z_num Sa
      rw [Nat.cast_prod]
      have hpow : ((2 ^ (∑ ℓ ∈ Finset.range P.lSig, P.aSig ℓ) : ℕ) : ℚ) =
          ∏ ℓ ∈ Finset.range P.lSig, ((2 ^ P.aSig ℓ : ℕ) : ℚ) := by
        induction P.lSig with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, pow_add, Nat.cast_mul, ih, Finset.prod_range_succ]
      rw [hpow, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun ℓ _ => hrat_term ℓ)
    have hprod_lt2 : ∏ ℓ ∈ Finset.range P.lSig, (1 + ((2 : ℚ) ^ (ℓ + 4))⁻¹) < 2 := by
      have h1 := prod_one_add_inv_pow_le P.lSig
      have hinv_pos : (0 : ℚ) < ((2 : ℚ) ^ (P.lSig + 2))⁻¹ := by positivity
      linarith
    have hZ_lt : (P.Z_num : ℚ) < ((2 ^ (1 + P.Sa) : ℕ) : ℚ) := by
      calc
        (P.Z_num : ℚ) ≤ ((2 ^ P.Sa : ℕ) : ℚ) *
            ∏ ℓ ∈ Finset.range P.lSig, (1 + ((2 : ℚ) ^ (ℓ + 4))⁻¹) := hprod_le
        _ < ((2 ^ P.Sa : ℕ) : ℚ) * 2 :=
            mul_lt_mul_of_pos_left hprod_lt2 (by positivity)
        _ = ((2 ^ (1 + P.Sa) : ℕ) : ℚ) := by
            rw [add_comm 1 P.Sa, pow_succ]
            push_cast; ring
    exact_mod_cast hZ_lt
  exact ⟨hgt, hlt⟩

lemma CompilerParams.N_buf_bounds (P : CompilerParams) :
    0 < P.N_buf ∧ P.N0 < P.N_buf ∧ P.Z_num < 2 ^ (1 + P.Sa + P.s0) := by
  have hZ := P.Z_num_bounds
  have hs0_ge : 32 ≤ P.s0 := by unfold s0; omega
  have hH_ge : P.s0 ≤ P.h := P.h_bounds.1
  have hH_buf : P.s0 + 2 ≤ P.H_buf := by unfold H_buf; omega
  have hZ_lt_big : P.Z_num < 2 ^ (1 + P.Sa + P.s0) := by
    refine lt_of_lt_of_le hZ.2 ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN_pos : 0 < P.N_buf := by
    unfold N_buf
    have hpow : 1 < 2 ^ P.H_buf := by
      exact lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact Nat.mul_pos (lt_trans (by positivity) hZ.1) (by omega)
  have hN0_lt : P.N0 < P.N_buf := by
    unfold N0 N_buf
    have hpow1 : 2 ^ (P.s0 + 1) ≤ 2 ^ P.H_buf - 1 := by
      have h1 : 2 ^ (P.s0 + 2) ≤ 2 ^ P.H_buf := Nat.pow_le_pow_right (by norm_num) hH_buf
      rw [pow_succ] at h1
      have h2 : 1 ≤ 2 ^ (P.s0 + 1) := Nat.one_le_two_pow
      omega
    have hpow2 : 2 ^ (1 + P.Sa + P.s0) ≤ 2 ^ P.Sa * (2 ^ P.H_buf - 1) := by
      calc
        2 ^ (1 + P.Sa + P.s0) = 2 ^ P.Sa * 2 ^ (P.s0 + 1) := by
          rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ P.Sa * (2 ^ P.H_buf - 1) := Nat.mul_le_mul_left _ hpow1
    have hmul : 2 ^ P.Sa * (2 ^ P.H_buf - 1) < P.Z_num * (2 ^ P.H_buf - 1) :=
      Nat.mul_lt_mul_of_pos_right hZ.1 (by
        have h1 : 4 ≤ 2 ^ P.H_buf :=
          le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega)
    omega
  exact ⟨hN_pos, hN0_lt, hZ_lt_big⟩

lemma CompilerParams.denom_bounds (P : CompilerParams) :
    0 < P.denom ∧
    (2 * (P.q : ℚ) * (P.B : ℚ) + (P.H_buf : ℚ)) ≤ P.denom ∧
    P.P0 ≤ P.denom := by
  have hb := P.h_bounds
  have h1mD_pos : 0 < 1 - P.D := sub_pos.mpr P.hD.2
  have hD_pos : 0 < P.D := P.hD.1
  have hBlk : 1 ≤ P.B + P.lSig * P.kPow := by
    have := P.B_pos
    omega
  have hP0_eq : P.P0 = (P.B : ℚ) + (P.lSig : ℚ) * (P.kPow : ℚ) + (P.h : ℚ) - 1 := by
    unfold P0 P0_nat
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hgap1 : P.D * (2 * (P.q : ℚ) * (P.B : ℚ) + (P.H_buf : ℚ)) ≤ P.P0 - P.rt := by
    have hD_lt1 : P.D < 1 := P.hD.2
    have h1 : 2 * (P.q : ℚ) * (P.B : ℚ) + (P.s0 : ℚ) + P.r0 + 5 ≤ (1 - P.D) * (P.h : ℚ) := by
      exact_mod_cast hb.2.1
    have h2 : P.D * (2 * (P.q : ℚ) * (P.B : ℚ) + (P.s0 : ℚ)) ≤
        1 * (2 * (P.q : ℚ) * (P.B : ℚ) + (P.s0 : ℚ)) := by
      refine mul_le_mul_of_nonneg_right hD_lt1.le (by positivity)
    have hH_eq : (P.H_buf : ℚ) = (P.h : ℚ) + (P.s0 : ℚ) := by unfold H_buf; push_cast; rfl
    have hrt_le : P.rt ≤ P.r0 := P.hrt.2
    have hBl_nn : (0 : ℚ) ≤ (P.B : ℚ) + (P.lSig : ℚ) * (P.kPow : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (P.B : ℚ) + (P.lSig : ℚ) * (P.kPow : ℚ) := by exact_mod_cast hBlk
      linarith
    rw [hP0_eq, hH_eq]
    linarith [h1, h2, hBl_nn, hrt_le]
  have hgap2 : P.D * P.P0 ≤ P.P0 - P.rt := by
    have h1 : 2 * (P.q : ℚ) * (P.B : ℚ) + (P.s0 : ℚ) + P.r0 + 5 ≤ (1 - P.D) * (P.h : ℚ) := by
      exact_mod_cast hb.2.1
    have hBl_nn : (0 : ℚ) ≤ (P.B : ℚ) + (P.lSig : ℚ) * (P.kPow : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (P.B : ℚ) + (P.lSig : ℚ) * (P.kPow : ℚ) := by exact_mod_cast hBlk
      linarith
    have hrt_le : P.rt ≤ P.r0 := P.hrt.2
    have hD_Bl := mul_le_mul_of_nonneg_right P.hD.2.le hBl_nn
    have hD_expand : P.D * ((P.B : ℚ) + (P.lSig : ℚ) * (P.kPow : ℚ) + (P.h : ℚ) - 1) =
        P.D * ((P.B : ℚ) + (P.lSig : ℚ) * (P.kPow : ℚ) - 1) + P.D * (P.h : ℚ) := by ring
    have hsum_nn : (0 : ℚ) ≤ 2 * (P.q : ℚ) * (P.B : ℚ) + (P.s0 : ℚ) := by positivity
    rw [hP0_eq]
    linarith [h1, hD_Bl, hrt_le, hD_expand, hsum_nn]
  have h2qB_pos : 0 < 2 * (P.q : ℚ) * (P.B : ℚ) + (P.H_buf : ℚ) := by
    have := P.q_ge_32
    have := P.B_pos
    positivity
  have hP0_pos : 0 < P.P0 := by
    have : 1 ≤ P.P0_nat := by unfold P0_nat; have := P.B_pos; have := hb.1; unfold s0 at this; omega
    unfold P0; exact_mod_cast this
  have hdenom_pos : 0 < P.denom := by
    unfold denom
    exact div_pos (lt_of_lt_of_le (mul_pos hD_pos hP0_pos) hgap2) hD_pos
  refine ⟨hdenom_pos, ?_, ?_⟩
  · unfold denom
    rwa [le_div_iff₀ hD_pos, mul_comm]
  · unfold denom
    rwa [le_div_iff₀ hD_pos, mul_comm]

/-! ### Affine Color Encoding, Posterior Functions (`dU, V, F`), & `permTestToLossTable` -/

/-- Extract `(c_r, b_r) ∈ Fin 3 × Fin 3` for word `r` from color index `j`. -/
def colorPairAt (j r : ℕ) : Fin 3 × Fin 3 :=
  let d := (j / 9 ^ r) % 9
  (⟨d / 3, by omega⟩, ⟨d % 3, by omega⟩)

/-- Fixed-point match indicator `I_r = [c_r = b_r]` for color index `j`. -/
def colorMatchBit (j r : ℕ) : Bool :=
  let p := colorPairAt j r
  decide (p.1 = p.2)

/-- Full boolean match vector `(I_0, ..., I_{m-1})` for color index `j`. -/
def colorMatchVec (m j : ℕ) : List Bool :=
  (List.range m).map (colorMatchBit j)

/-- Affine permutation `t ↦ ((2 * j + 1) * t + γ) % q` modulo `q`. -/
def affineMarker (q j γ t : ℕ) : ℕ :=
  ((2 * j + 1) * t + γ) % q

lemma two_mul_sub_eq_mod_count_le (q j1 j2 γ1 γ2 : ℕ) (hq : 0 < q) (heven : 2 ∣ q)
    (hdiff : j1 ≠ j2) (hj1 : j1 < q / 2) (hj2 : j2 < q / 2) :
    (Finset.univ.filter (fun t : Fin q =>
      affineMarker q j1 γ1 t.1 = affineMarker q j2 γ2 t.1)).card ≤ q / 2 := by
  let S := Finset.univ.filter (fun t : Fin q =>
    affineMarker q j1 γ1 t.1 = affineMarker q j2 γ2 t.1)
  change S.card ≤ q / 2
  by_cases hne : S = ∅
  · simp [hne]
  · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hswap : ∀ t ∈ S,
        ((2 * j1 + 1 : ℤ) - (2 * j2 + 1 : ℤ)) * ((t.1 : ℤ) - (t0.1 : ℤ)) ≡ 0 [ZMOD (q : ℤ)] := by
      intro t ht
      have ht_eq := (Finset.mem_filter.mp ht).2
      have ht0_eq := (Finset.mem_filter.mp ht0).2
      unfold affineMarker at ht_eq ht0_eq
      have hm1 : ((2 * j1 + 1 : ℤ) * (t.1 : ℤ) + γ1) ≡
          ((2 * j2 + 1 : ℤ) * (t.1 : ℤ) + γ2) [ZMOD (q : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast ht_eq
      have hm2 : ((2 * j1 + 1 : ℤ) * (t0.1 : ℤ) + γ1) ≡
          ((2 * j2 + 1 : ℤ) * (t0.1 : ℤ) + γ2) [ZMOD (q : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast ht0_eq
      have hsub := hm1.sub hm2
      have hsimp1 : ((2 * j1 + 1 : ℤ) * (t.1 : ℤ) + γ1) -
          ((2 * j1 + 1 : ℤ) * (t0.1 : ℤ) + γ1) =
          (2 * j1 + 1 : ℤ) * ((t.1 : ℤ) - (t0.1 : ℤ)) := by ring
      have hsimp2 : ((2 * j2 + 1 : ℤ) * (t.1 : ℤ) + γ2) -
          ((2 * j2 + 1 : ℤ) * (t0.1 : ℤ) + γ2) =
          (2 * j2 + 1 : ℤ) * ((t.1 : ℤ) - (t0.1 : ℤ)) := by ring
      rw [hsimp1, hsimp2] at hsub
      have hsub2 := hsub.sub_right ((2 * j2 + 1 : ℤ) * ((t.1 : ℤ) - (t0.1 : ℤ)))
      have hl : ((2 * j1 + 1 : ℤ) - (2 * j2 + 1 : ℤ)) * ((t.1 : ℤ) - (t0.1 : ℤ)) =
          (2 * j1 + 1 : ℤ) * ((t.1 : ℤ) - (t0.1 : ℤ)) -
          (2 * j2 + 1 : ℤ) * ((t.1 : ℤ) - (t0.1 : ℤ)) := by ring
      have hr : (0 : ℤ) =
          (2 * j2 + 1 : ℤ) * ((t.1 : ℤ) - (t0.1 : ℤ)) -
          (2 * j2 + 1 : ℤ) * ((t.1 : ℤ) - (t0.1 : ℤ)) := by ring
      rw [hl, hr]
      exact hsub2
    let d : ℕ := if j1 < j2 then j2 - j1 else j1 - j2
    have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> omega
    have h2d_lt : 2 * d < q := by
      dsimp [d]
      obtain ⟨k, hk⟩ := heven
      rw [hk] at hj1 hj2 ⊢
      have hdiv2 : 2 * k / 2 = k := Nat.mul_div_right k (by norm_num)
      rw [hdiv2] at hj1 hj2
      split_ifs <;> omega
    let g := Nat.gcd (2 * d) q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q (by omega)
    have hg_dvd_a : g ∣ 2 * d := Nat.gcd_dvd_left _ _
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right _ _
    have hg_lt_q : g < q := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hg_dvd_a) h2d_lt
    have hg_le_half : g ≤ q / 2 := by
      obtain ⟨m, hm⟩ := hg_dvd_q
      have hm_ge2 : 2 ≤ m := by
        by_contra hm1
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl
        · simp at hm; omega
        · simp at hm; omega
      calc
        g = g * 1 := (mul_one g).symm
        _ ≤ g * (m / 2) := Nat.mul_le_mul_left g (by omega)
        _ ≤ (g * m) / 2 := by
            have : g * (m / 2) * 2 ≤ g * m := by
              calc
                g * (m / 2) * 2 = g * ((m / 2) * 2) := by ring
                _ ≤ g * m := Nat.mul_le_mul_left g (Nat.div_mul_le_self m 2)
            omega
        _ = q / 2 := by rw [← hm]
    let step := q / g
    have hstep_pos : 0 < step := Nat.div_pos (Nat.le_of_dvd hq hg_dvd_q) hg_pos
    have hstep_mul : step * g = q := Nat.div_mul_cancel hg_dvd_q
    have hdvd_step : ∀ t ∈ S, (step : ℤ) ∣ (t.1 : ℤ) - (t0.1 : ℤ) := by
      intro t ht
      have hm := hswap t ht
      have hqdvd : (q : ℤ) ∣ ((2 * j1 + 1 : ℤ) - (2 * j2 + 1 : ℤ)) * ((t.1 : ℤ) - (t0.1 : ℤ)) :=
        Int.dvd_of_emod_eq_zero (by simpa [Int.ModEq, Int.zero_emod] using hm)
      have habs_eq : Int.natAbs ((2 * j1 + 1 : ℤ) - (2 * j2 + 1 : ℤ)) = 2 * d := by
        dsimp [d]
        split_ifs <;> omega
      have hq_nat : q ∣ (2 * d) * Int.natAbs ((t.1 : ℤ) - (t0.1 : ℤ)) := by
        rw [← habs_eq, ← Int.natAbs_mul]
        exact Int.ofNat_dvd_left.mp hqdvd
      have hstep_dvd : step ∣ (2 * d / g) * Int.natAbs ((t.1 : ℤ) - (t0.1 : ℤ)) := by
        have hmul_dvd : g * step ∣ g * ((2 * d / g) * Int.natAbs ((t.1 : ℤ) - (t0.1 : ℤ))) := by
          rw [mul_comm g step, hstep_mul, ← mul_assoc, Nat.mul_div_cancel' hg_dvd_a]
          exact hq_nat
        exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul_dvd
      have hcop : Nat.Coprime step (2 * d / g) := by
        have hcop_rev : Nat.Coprime (2 * d / g) step :=
          Nat.coprime_div_gcd_div_gcd (by omega : 0 < g)
        exact hcop_rev.symm
      have hdvd_nat : step ∣ Int.natAbs ((t.1 : ℤ) - (t0.1 : ℤ)) :=
        hcop.dvd_of_dvd_mul_left hstep_dvd
      rw [← Int.dvd_natAbs]
      exact Int.natCast_dvd_natCast.mpr hdvd_nat
    have hinj : Set.InjOn (fun t : Fin q => (⟨t.1 / step, by
        have ht : t.1 < step * g := lt_of_lt_of_eq t.2 hstep_mul.symm
        exact Nat.div_lt_of_lt_mul ht⟩ : Fin g)) (S : Set (Fin q)) := by
      intro t1 ht1 t2 ht2 heq
      have hdiv_eq : t1.1 / step = t2.1 / step := congrArg Fin.val heq
      have hd1 := hdvd_step t1 ht1
      have hd2 := hdvd_step t2 ht2
      have hdiff_dvd : (step : ℤ) ∣ (t2.1 : ℤ) - (t1.1 : ℤ) := by
        have heq_sub : (t2.1 : ℤ) - (t1.1 : ℤ) =
            ((t2.1 : ℤ) - (t0.1 : ℤ)) - ((t1.1 : ℤ) - (t0.1 : ℤ)) := by ring
        rw [heq_sub]
        exact dvd_sub hd2 hd1
      have hmod_eq : t1.1 % step = t2.1 % step := by
        have hmeq : (t1.1 : ℤ) ≡ (t2.1 : ℤ) [ZMOD (step : ℤ)] :=
          Int.modEq_iff_dvd.mpr hdiff_dvd
        rw [Int.ModEq] at hmeq
        exact_mod_cast hmeq
      ext
      rw [← Nat.div_add_mod t1.1 step, ← Nat.div_add_mod t2.1 step, hdiv_eq, hmod_eq]
    have hcard_le := Finset.card_le_card_of_injOn (fun t : Fin q => (⟨t.1 / step, by
        have ht : t.1 < step * g := lt_of_lt_of_eq t.2 hstep_mul.symm
        exact Nat.div_lt_of_lt_mul ht⟩ : Fin g))
      (fun _ _ => Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_fin] at hcard_le
    exact le_trans hcard_le hg_le_half

/-- Find a matching affine datum `j < 9^m` agreeing with `obs` on `≥ q - 1` roles. -/
def findAffineDatum (q mWords : ℕ) (obs : ℕ → ℕ) : Option ℕ :=
  (List.range (9 ^ mWords)).find? (fun j =>
    (List.range q).any (fun γ =>
      decide (q - 1 ≤ ((List.range q).filter (fun t =>
        affineMarker q j γ t = obs t)).length)))

/-- Rational TV distance `d_U(p)` of empirical `q`-tuple distribution from uniform on `Fin q`. -/
def empiricalCounts (q : ℕ) (vals : Fin q → Fin q) (x : Fin q) : ℕ :=
  (Finset.univ.filter (fun t : Fin q => vals t = x)).card

def dU_empQ (q : ℕ) (vals : Fin q → Fin q) : ℚ :=
  let sumAbs : ℕ := ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals x : ℤ) - 1)
  (sumAbs : ℚ) / (2 * (q : ℚ))

def V_empQ (q : ℕ) (vals : Fin q → Fin q) : ℚ :=
  let maxC : ℕ := Finset.univ.sup (empiricalCounts q vals)
  min (1 - (maxC : ℚ) / (q : ℚ)) (dU_empQ q vals - 1 / (q : ℚ))

def F_empQ (q : ℕ) (vals : Fin q → Fin q) : ℚ :=
  min 1 (max 0 (2 - 4 * dU_empQ q vals))

def isNearPrototypeQ (q : ℕ) (vals : Fin q → Fin q) : Bool :=
  let maxC : ℕ := Finset.univ.sup (empiricalCounts q vals)
  decide (q - 1 ≤ maxC) || decide (dU_empQ q vals ≤ 1 / (q : ℚ))

/-- Real-valued posterior metrics on arbitrary distributions `p : Fin q → ℝ`. -/
noncomputable def dU_R {q : ℕ} (p : Fin q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Fin q, |p x - 1 / (q : ℝ)|

noncomputable def V_R {q : ℕ} (hq : 0 < q) (p : Fin q → ℝ) : ℝ :=
  let maxP : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) p
  min (1 - maxP) (dU_R p - 1 / (q : ℝ))

noncomputable def F_R {q : ℕ} (p : Fin q → ℝ) : ℝ :=
  min 1 (max 0 (2 - 4 * dU_R p))

lemma empiricalCounts_sum (q : ℕ) (vals : Fin q → Fin q) :
    ∑ x : Fin q, empiricalCounts q vals x = q := by
  unfold empiricalCounts
  have hpart :
      ∑ x : Fin q, (Finset.univ.filter (fun t : Fin q => vals t = x)).card =
        (Finset.univ : Finset (Fin q)).card := by
    rw [← Finset.card_biUnion (fun x _ y _ hxy => by
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      exact hxy (ht1.symm.trans ht2))]
    congr 1
    ext t
    simp
  simpa using hpart

lemma dU_empQ_cast {q : ℕ} (hq : 0 < q) (vals : Fin q → Fin q) :
    (dU_empQ q vals : ℝ) = dU_R (fun x => (empiricalCounts q vals x : ℝ) / (q : ℝ)) := by
  unfold dU_empQ dU_R
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  push_cast
  have hsum : (∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℝ)) /
      (2 * (q : ℝ)) =
      (1 / 2 : ℝ) * ∑ x : Fin q, |(empiricalCounts q vals x : ℝ) / (q : ℝ) - 1 / (q : ℝ)| := by
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have habs : (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℝ) =
        |(empiricalCounts q vals x : ℝ) - 1| := by
      rw [← Int.cast_natCast (n := ((empiricalCounts q vals x : ℤ) - 1).natAbs),
        Int.natCast_natAbs, Int.cast_abs]
      push_cast
      rfl
    rw [habs, show (empiricalCounts q vals x : ℝ) / (q : ℝ) - 1 / (q : ℝ) =
        ((empiricalCounts q vals x : ℝ) - 1) / (q : ℝ) from by ring, abs_div,
      abs_of_pos hqR]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  exact hsum

lemma V_empQ_cast {q : ℕ} (hq : 0 < q) (vals : Fin q → Fin q) :
    (V_empQ q vals : ℝ) = V_R hq (fun x => (empiricalCounts q vals x : ℝ) / (q : ℝ)) := by
  unfold V_empQ V_R
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [← dU_empQ_cast hq vals]
  have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩
  have hsup : ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℝ) / (q : ℝ) =
      Finset.univ.sup' hne (fun x => (empiricalCounts q vals x : ℝ) / (q : ℝ)) := by
    apply le_antisymm
    · rw [div_le_iff₀ hqR]
      have h1 : Finset.univ.sup (empiricalCounts q vals) ≤
          Finset.univ.sup' hne (empiricalCounts q vals) := by
        refine Finset.sup_le (fun x hx => Finset.le_sup' (empiricalCounts q vals) hx)
      obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup' hne (empiricalCounts q vals)
      have hle' : ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℝ) ≤
          (empiricalCounts q vals x0 : ℝ) := by
        exact_mod_cast le_trans h1 hx0.le
      have hx0_le : (empiricalCounts q vals x0 : ℝ) / (q : ℝ) ≤
          Finset.univ.sup' hne (fun x => (empiricalCounts q vals x : ℝ) / (q : ℝ)) :=
        Finset.le_sup' (fun x => (empiricalCounts q vals x : ℝ) / (q : ℝ)) (Finset.mem_univ x0)
      calc
        ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℝ)
            ≤ (empiricalCounts q vals x0 : ℝ) := hle'
        _ = ((empiricalCounts q vals x0 : ℝ) / (q : ℝ)) * (q : ℝ) :=
          (div_mul_cancel₀ _ hqR.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hx0_le hqR.le
    · refine Finset.sup'_le hne _ (fun x hx => ?_)
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast Finset.le_sup (f := empiricalCounts q vals) hx) hqR.le
  push_cast
  rw [hsup]

lemma F_empQ_cast {q : ℕ} (hq : 0 < q) (vals : Fin q → Fin q) :
    (F_empQ q vals : ℝ) = F_R (fun x => (empiricalCounts q vals x : ℝ) / (q : ℝ)) := by
  unfold F_empQ F_R
  rw [← dU_empQ_cast hq vals]
  push_cast; rfl

lemma dU_R_nonneg_and_le_one {q : ℕ} (hq : 0 < q) {p : Fin q → ℝ} (hp : IsProbDist p) :
    0 ≤ dU_R p ∧ dU_R p ≤ 1 := by
  unfold dU_R
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)), ?_⟩
  have htri : ∑ x : Fin q, |p x - 1 / (q : ℝ)| ≤ ∑ x : Fin q, (p x + 1 / (q : ℝ)) := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    calc
      |p x - 1 / (q : ℝ)| ≤ |p x| + |1 / (q : ℝ)| := abs_sub _ _
      _ = p x + 1 / (q : ℝ) := by rw [abs_of_nonneg (hp.1 x), abs_of_pos (one_div_pos.mpr hqR)]
  have hsum : ∑ x : Fin q, (p x + 1 / (q : ℝ)) = 2 := by
    rw [Finset.sum_add_distrib, hp.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one_div, div_self hqR.ne']
    norm_num
  linarith

lemma V_R_bounds {q : ℕ} (hq : 0 < q) {p : Fin q → ℝ} (hp : IsProbDist p) :
    -(1 / (q : ℝ)) ≤ V_R hq p ∧ V_R hq p ≤ 1 := by
  have hd := dU_R_nonneg_and_le_one hq hp
  have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩
  have hmax_le1 : Finset.univ.sup' hne p ≤ 1 :=
    Finset.sup'_le hne _ (fun x _ => isProbDist_le_one hp x)
  have hmax_nn : 0 ≤ Finset.univ.sup' hne p := by
    obtain ⟨x0, hx0⟩ := hne
    exact le_trans (hp.1 x0) (Finset.le_sup' p hx0)
  unfold V_R
  refine ⟨le_min (by linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity]) (by linarith), ?_⟩
  exact le_trans (min_le_left _ _) (by linarith)

lemma V_empQ_bounds {q : ℕ} (hq : 0 < q) (vals : Fin q → Fin q) :
    -(1 / (q : ℚ)) ≤ V_empQ q vals ∧ V_empQ q vals ≤ 1 := by
  have hp : IsProbDist (fun x : Fin q => (empiricalCounts q vals x : ℝ) / (q : ℝ)) := by
    refine ⟨fun _ => by positivity, ?_⟩
    rw [← finset_sum_div, ← Nat.cast_sum, empiricalCounts_sum,
      div_self (Nat.cast_ne_zero.mpr hq.ne')]
  have hR := V_R_bounds hq hp
  rw [← V_empQ_cast hq vals] at hR
  have h1 : ((-(1 / (q : ℚ)) : ℚ) : ℝ) ≤ (V_empQ q vals : ℝ) := by
    push_cast
    exact hR.1
  have h2 : (V_empQ q vals : ℝ) ≤ ((1 : ℚ) : ℝ) := by
    push_cast
    exact hR.2
  exact ⟨Rat.cast_le.mp h1, Rat.cast_le.mp h2⟩

lemma F_empQ_bounds (q : ℕ) (vals : Fin q → Fin q) :
    0 ≤ F_empQ q vals ∧ F_empQ q vals ≤ 1 := by
  unfold F_empQ
  exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

/-! ### Polynomial `Ψ_j` and Exact Compiler `permTestToLossTable` -/

/-- Read signal/raw flag `z_{u, i}` (`i : Fin 3`): raw `zRaw i` for `u = 0`, signal for `u > 0`. -/
def readOpFlagQ {P : CompilerParams} (zRaw : Fin 3 → ℚ) (zSig : Fin P.lSig → ℚ)
    (u : ℕ) (i : Fin 3) : ℚ :=
  if u = 0 then zRaw i
  else if h : 3 * (u - 1) + i.1 < P.lSig then zSig ⟨3 * (u - 1) + i.1, h⟩
  else 0

lemma readOpFlagQ_bounds {P : CompilerParams} {zRaw : Fin 3 → ℚ} {zSig : Fin P.lSig → ℚ}
    (hzR : ∀ i, 0 ≤ zRaw i ∧ zRaw i ≤ 1) (hzS : ∀ ℓ, 0 ≤ zSig ℓ ∧ zSig ℓ ≤ 1)
    (u : ℕ) (i : Fin 3) :
    0 ≤ readOpFlagQ zRaw zSig u i ∧ readOpFlagQ zRaw zSig u i ≤ 1 := by
  unfold readOpFlagQ
  split_ifs with h1 h2
  · exact hzR i
  · exact hzS _
  · exact ⟨le_rfl, zero_le_one⟩

/-- Evaluate the color polynomial `Ψ_j` over `ℚ` given flag values `(zRaw, zSig)`. -/
def psiPolyQ (mWords nOps : ℕ) (rels : List (ℕ × ℕ × ℕ)) (wordIdx : ℕ → ℕ)
    (accept : List Bool → Bool) (j : ℕ) (zRaw : Fin 3 → ℚ) (zSig : Fin (3 * (nOps - 1) + 1) → ℚ) :
    ℚ :=
  let readF : ℕ → Fin 3 → ℚ := fun u i =>
    if u = 0 then zRaw i
    else if h : 3 * (u - 1) + i.1 < 3 * (nOps - 1) + 1 then
      zSig ⟨3 * (u - 1) + i.1, h⟩
    else 0
  let accVal : ℚ := if accept (colorMatchVec mWords j) then 1 else 0
  let wordSq : ℚ := ∑ r : Fin mWords,
    if colorMatchBit j r.1 then (readF (wordIdx r.1) 0 - zRaw 0) ^ 2 else 0
  let relSum : ℚ := ∑ idx : Fin rels.length,
    let rel := rels[idx]
    ((2 ^ idx.1 : ℕ) : ℚ) *
      (readF rel.1 0 * readF rel.2.1 1 - readF rel.2.2 0 * readF 0 1)
  let diagSum : ℚ := ∑ u : Fin nOps,
    ((2 ^ (rels.length + u.1) : ℕ) : ℚ) *
      (readF u.1 0 * readF u.1 2 - readF 0 0 * readF 0 2)
  let colSum : ℚ := ∑ rd : Fin mWords × Fin 3,
    let r := rd.1.1
    let d := rd.2
    let p := colorPairAt j r
    let bEq : ℚ := if p.2 = d then 1 else 0
    let cEq : ℚ := if p.1 = d then 1 else 0
    let idx := rels.length + nOps + 3 * r + d.1
    ((2 ^ idx : ℕ) : ℚ) *
      (bEq * readF (wordIdx r) 0 * (readF (wordIdx r) 1 - readF (wordIdx r) 2) -
        cEq * readF 0 0 * (readF 0 1 - readF 0 2))
  (1 - accVal) + wordSq + relSum + diagSum + colSum

lemma abs_psiPolyQ_le_K (T : PermTest) (P : CompilerParams)
    (_hm : P.mWords = T.words.length) (_hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (j : ℕ)
    {zRaw : Fin 3 → ℚ} {zSig : Fin (3 * (P.nOps - 1) + 1) → ℚ}
    (hzR : ∀ i, 0 ≤ zRaw i ∧ zRaw i ≤ 1)
    (hzS : ∀ ℓ, 0 ≤ zSig ℓ ∧ zSig ℓ ≤ 1) :
    |psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j zRaw zSig| ≤ (P.K : ℚ) := by
  unfold psiPolyQ
  set readF : ℕ → Fin 3 → ℚ := fun u i =>
    if u = 0 then zRaw i
    else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then
      zSig ⟨3 * (u - 1) + i.1, h⟩
    else 0
  have hrf : ∀ u i, 0 ≤ readF u i ∧ readF u i ≤ 1 := by
    intro u i
    dsimp [readF]
    split_ifs with h1 h2
    · exact hzR i
    · exact hzS _
    · exact ⟨le_rfl, zero_le_one⟩
  have h1 : |1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℚ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have h2 : |∑ r : Fin P.mWords,
      if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0| ≤
      (P.mWords : ℚ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ r : Fin P.mWords,
          |(if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0)|
          ≤ ∑ _r : Fin P.mWords, (1 : ℚ) := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            split_ifs
            · have ha := hrf (wordNameIdx T r.1) 0
              have hb := hzR 0
              rw [abs_of_nonneg (sq_nonneg _)]
              nlinarith
            · norm_num
      _ = (P.mWords : ℚ) := by simp
  have hprod_diff : ∀ a b c d : ℚ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      0 ≤ c → c ≤ 1 → 0 ≤ d → d ≤ 1 → |a * b - c * d| ≤ 1 := by
    intro a b c d ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1
    rw [abs_le]
    constructor <;> nlinarith
  have hcol_diff : ∀ e1 e2 a b c d f g : ℚ,
      (e1 = 0 ∨ e1 = 1) → (e2 = 0 ∨ e2 = 1) →
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      0 ≤ d → d ≤ 1 → 0 ≤ f → f ≤ 1 → 0 ≤ g → g ≤ 1 →
      |e1 * a * (b - c) - e2 * d * (f - g)| ≤ 2 := by
    intro e1 e2 a b c d f g he1 he2 ha0 ha1 hb0 hb1 hc0 hc1 hd0 hd1 hf0 hf1 hg0 hg1
    have h1x : |e1 * a * (b - c)| ≤ 1 := by
      rcases he1 with rfl | rfl
      · simp
      · rw [one_mul, abs_mul, abs_of_nonneg ha0]
        have hbc : |b - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
    have h2x : |e2 * d * (f - g)| ≤ 1 := by
      rcases he2 with rfl | rfl
      · simp
      · rw [one_mul, abs_mul, abs_of_nonneg hd0]
        have hfg : |f - g| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
    exact le_trans (abs_sub _ _) (by linarith)
  have hrel : |∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℚ) *
      (readF (opRelList T)[idx].1 0 * readF (opRelList T)[idx].2.1 1 -
        readF (opRelList T)[idx].2.2 0 * readF 0 1)| ≤
      2 * ∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℚ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ idx : Fin (opRelList T).length, _
          ≤ ∑ idx : Fin (opRelList T).length, (2 : ℚ) * ((2 ^ idx.1 : ℕ) : ℚ) := by
            refine Finset.sum_le_sum (fun idx _ => ?_)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hd := hprod_diff _ _ _ _
              (hrf (opRelList T)[idx].1 0).1 (hrf (opRelList T)[idx].1 0).2
              (hrf (opRelList T)[idx].2.1 1).1 (hrf (opRelList T)[idx].2.1 1).2
              (hrf (opRelList T)[idx].2.2 0).1 (hrf (opRelList T)[idx].2.2 0).2
              (hrf 0 1).1 (hrf 0 1).2
            linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (2 ^ idx.1) : (0 : ℚ) ≤ _)]
      _ = 2 * ∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℚ) := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
              (fun idx => ((2 ^ idx : ℕ) : ℚ)) (opRelList T).length]
  have hdiag : |∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℚ) *
      (readF u.1 0 * readF u.1 2 - readF 0 0 * readF 0 2)| ≤
      2 * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℚ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ u : Fin P.nOps, _
          ≤ ∑ u : Fin P.nOps, (2 : ℚ) * ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℚ) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hd := hprod_diff _ _ _ _
              (hrf u.1 0).1 (hrf u.1 0).2 (hrf u.1 2).1 (hrf u.1 2).2
              (hrf 0 0).1 (hrf 0 0).2 (hrf 0 2).1 (hrf 0 2).2
            linarith [mul_le_mul_of_nonneg_left hd
              (Nat.cast_nonneg (2 ^ ((opRelList T).length + u.1)) : (0 : ℚ) ≤ _)]
      _ = 2 * ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℚ) := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
              (fun u => ((2 ^ ((opRelList T).length + u) : ℕ) : ℚ)) P.nOps]
  have hcol : |∑ rd : Fin P.mWords × Fin 3,
      let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
      let bEq : ℚ := if p.2 = d then 1 else 0
      let cEq : ℚ := if p.1 = d then 1 else 0
      let idx := (opRelList T).length + P.nOps + 3 * r + d.1
      ((2 ^ idx : ℕ) : ℚ) *
        (bEq * readF (wordNameIdx T r) 0 * (readF (wordNameIdx T r) 1 - readF (wordNameIdx T r) 2) -
          cEq * readF 0 0 * (readF 0 1 - readF 0 2))| ≤
      2 * ∑ t ∈ Finset.range (3 * P.mWords),
        ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℚ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hbij : (∑ rd : Fin P.mWords × Fin 3,
        ((2 ^ ((opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1)) : ℕ) : ℚ)) =
        ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℚ) := by
      have hind : ∀ (m : ℕ) (f : ℕ → ℚ),
          (∑ rd : Fin m × Fin 3, f (3 * rd.1.1 + rd.2.1)) =
            ∑ t ∈ Finset.range (3 * m), f t := by
        intro m f
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
          have hhead :
              (∑ x : Fin k, ∑ y : Fin 3, f (3 * (x.castSucc : Fin (k + 1)).1 + y.1)) =
                ∑ t ∈ Finset.range (3 * k), f t := by
            simpa [Fintype.sum_prod_type] using ih
          have htail : (∑ y : Fin 3, f (3 * (Fin.last k : Fin (k + 1)).1 + y.1)) =
              f (3 * k) + f (3 * k + 1) + f (3 * k + 2) := by
            simp [Fin.sum_univ_three, add_assoc]
          have hrng : ∑ t ∈ Finset.range (3 * (k + 1)), f t =
              (∑ t ∈ Finset.range (3 * k), f t) +
                (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) := by
            rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 from by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
            ring
          rw [hhead, htail, hrng]
      exact hind P.mWords (fun t => ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℚ))
    refine le_trans (Finset.sum_le_sum (g := fun rd : Fin P.mWords × Fin 3 =>
        ((2 ^ ((opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1)) : ℕ) : ℚ) * 2)
        (fun rd _ => ?_)) ?_
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hc := hcol_diff (if (colorPairAt j rd.1.1).2 = rd.2 then 1 else 0)
        (if (colorPairAt j rd.1.1).1 = rd.2 then 1 else 0)
        (readF (wordNameIdx T rd.1.1) 0) (readF (wordNameIdx T rd.1.1) 1)
        (readF (wordNameIdx T rd.1.1) 2) (readF 0 0) (readF 0 1) (readF 0 2)
        (by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
        (by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])
        (hrf (wordNameIdx T rd.1.1) 0).1 (hrf (wordNameIdx T rd.1.1) 0).2
        (hrf (wordNameIdx T rd.1.1) 1).1 (hrf (wordNameIdx T rd.1.1) 1).2
        (hrf (wordNameIdx T rd.1.1) 2).1 (hrf (wordNameIdx T rd.1.1) 2).2
        (hrf 0 0).1 (hrf 0 0).2 (hrf 0 1).1 (hrf 0 1).2 (hrf 0 2).1 (hrf 0 2).2
      rw [show (opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1 =
          (opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1) from by omega]
      exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
    · rw [← Finset.sum_mul, hbij, mul_comm]
  have hK_split :
      ((∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℚ)) +
        ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℚ)) +
        ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℚ) =
      ∑ idx ∈ Finset.range P.numPsiTerms, ((2 ^ idx : ℕ) : ℚ) := by
    have h1 : (∑ idx ∈ Finset.range (opRelList T).length, ((2 ^ idx : ℕ) : ℚ)) +
        ∑ u ∈ Finset.range P.nOps, ((2 ^ ((opRelList T).length + u) : ℕ) : ℚ) =
        ∑ idx ∈ Finset.range ((opRelList T).length + P.nOps), ((2 ^ idx : ℕ) : ℚ) :=
      (Finset.sum_range_add (fun idx => ((2 ^ idx : ℕ) : ℚ)) _ _).symm
    have h2 : ∑ idx ∈ Finset.range ((opRelList T).length + P.nOps), ((2 ^ idx : ℕ) : ℚ) +
        ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℚ) =
        ∑ idx ∈ Finset.range ((opRelList T).length + P.nOps + 3 * P.mWords),
          ((2 ^ idx : ℕ) : ℚ) :=
      (Finset.sum_range_add (fun idx => ((2 ^ idx : ℕ) : ℚ)) _ _).symm
    rw [h1, h2]
    congr 2
    unfold CompilerParams.numPsiTerms
    omega
  have hK_eq : (P.K : ℚ) = 1 + (P.mWords : ℚ) +
      2 * ∑ idx ∈ Finset.range P.numPsiTerms, ((2 ^ idx : ℕ) : ℚ) := by
    unfold CompilerParams.K
    push_cast
    rfl
  have htri : |1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℚ) else 0) +
      (∑ r : Fin P.mWords,
        if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0) +
      (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℚ) *
        (readF (opRelList T)[idx].1 0 * readF (opRelList T)[idx].2.1 1 -
          readF (opRelList T)[idx].2.2 0 * readF 0 1)) +
      (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℚ) *
        (readF u.1 0 * readF u.1 2 - readF 0 0 * readF 0 2)) +
      (∑ rd : Fin P.mWords × Fin 3,
        let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
        let bEq : ℚ := if p.2 = d then 1 else 0
        let cEq : ℚ := if p.1 = d then 1 else 0
        let idx := (opRelList T).length + P.nOps + 3 * r + d.1
        ((2 ^ idx : ℕ) : ℚ) *
          (bEq * readF (wordNameIdx T r) 0 * (readF (wordNameIdx T r) 1 -
              readF (wordNameIdx T r) 2) -
            cEq * readF 0 0 * (readF 0 1 - readF 0 2)))| ≤ (P.K : ℚ) := by
    have hA := abs_add_le
      (1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℚ) else 0) +
        (∑ r : Fin P.mWords,
          if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0) +
        (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℚ) *
          (readF (opRelList T)[idx].1 0 * readF (opRelList T)[idx].2.1 1 -
            readF (opRelList T)[idx].2.2 0 * readF 0 1)) +
        (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℚ) *
          (readF u.1 0 * readF u.1 2 - readF 0 0 * readF 0 2)))
      (∑ rd : Fin P.mWords × Fin 3,
        let r := rd.1.1; let d := rd.2; let p := colorPairAt j r
        let bEq : ℚ := if p.2 = d then 1 else 0
        let cEq : ℚ := if p.1 = d then 1 else 0
        let idx := (opRelList T).length + P.nOps + 3 * r + d.1
        ((2 ^ idx : ℕ) : ℚ) *
          (bEq * readF (wordNameIdx T r) 0 *
            (readF (wordNameIdx T r) 1 - readF (wordNameIdx T r) 2) -
            cEq * readF 0 0 * (readF 0 1 - readF 0 2)))
    have hB := abs_add_le
      (1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℚ) else 0) +
        (∑ r : Fin P.mWords,
          if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0) +
        (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℚ) *
          (readF (opRelList T)[idx].1 0 * readF (opRelList T)[idx].2.1 1 -
            readF (opRelList T)[idx].2.2 0 * readF 0 1)))
      (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℚ) *
        (readF u.1 0 * readF u.1 2 - readF 0 0 * readF 0 2))
    have hC := abs_add_le
      (1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℚ) else 0) +
        (∑ r : Fin P.mWords,
          if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0))
      (∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℚ) *
        (readF (opRelList T)[idx].1 0 * readF (opRelList T)[idx].2.1 1 -
          readF (opRelList T)[idx].2.2 0 * readF 0 1))
    have hD := abs_add_le
      (1 - (if T.accept (colorMatchVec P.mWords j) then (1 : ℚ) else 0))
      (∑ r : Fin P.mWords,
        if colorMatchBit j r.1 then (readF (wordNameIdx T r.1) 0 - zRaw 0) ^ 2 else 0)
    linarith
  exact htri

/-- Real-valued counterpart of `psiPolyQ` on `[0, 1]` flag vectors. -/
noncomputable def psiPolyR (mWords nOps : ℕ) (rels : List (ℕ × ℕ × ℕ)) (wordIdx : ℕ → ℕ)
    (accept : List Bool → Bool) (j : ℕ) (zRaw : Fin 3 → ℝ) (zSig : Fin (3 * (nOps - 1) + 1) → ℝ) :
    ℝ :=
  let readF : ℕ → Fin 3 → ℝ := fun u i =>
    if u = 0 then zRaw i
    else if h : 3 * (u - 1) + i.1 < 3 * (nOps - 1) + 1 then
      zSig ⟨3 * (u - 1) + i.1, h⟩
    else 0
  let accVal : ℝ := if accept (colorMatchVec mWords j) then 1 else 0
  let wordSq : ℝ := ∑ r : Fin mWords,
    if colorMatchBit j r.1 then (readF (wordIdx r.1) 0 - zRaw 0) ^ 2 else 0
  let relSum : ℝ := ∑ idx : Fin rels.length,
    let rel := rels[idx]
    ((2 ^ idx.1 : ℕ) : ℝ) *
      (readF rel.1 0 * readF rel.2.1 1 - readF rel.2.2 0 * readF 0 1)
  let diagSum : ℝ := ∑ u : Fin nOps,
    ((2 ^ (rels.length + u.1) : ℕ) : ℝ) *
      (readF u.1 0 * readF u.1 2 - readF 0 0 * readF 0 2)
  let colSum : ℝ := ∑ rd : Fin mWords × Fin 3,
    let r := rd.1.1
    let d := rd.2
    let p := colorPairAt j r
    let bEq : ℝ := if p.2 = d then 1 else 0
    let cEq : ℝ := if p.1 = d then 1 else 0
    let idx := rels.length + nOps + 3 * r + d.1
    ((2 ^ idx : ℕ) : ℝ) *
      (bEq * readF (wordIdx r) 0 * (readF (wordIdx r) 1 - readF (wordIdx r) 2) -
        cEq * readF 0 0 * (readF 0 1 - readF 0 2))
  (1 - accVal) + wordSq + relSum + diagSum + colSum

lemma psiPolyQ_cast (mWords nOps : ℕ) (rels : List (ℕ × ℕ × ℕ)) (wordIdx : ℕ → ℕ)
    (accept : List Bool → Bool) (j : ℕ) (zRaw : Fin 3 → ℚ)
    (zSig : Fin (3 * (nOps - 1) + 1) → ℚ) :
    (psiPolyQ mWords nOps rels wordIdx accept j zRaw zSig : ℝ) =
      psiPolyR mWords nOps rels wordIdx accept j (fun i => (zRaw i : ℝ))
        (fun ℓ => (zSig ℓ : ℝ)) := by
  unfold psiPolyQ psiPolyR
  have h1 : ∀ u (i : Fin 3), ((if u = 0 then zRaw i
      else if h : 3 * (u - 1) + i.1 < 3 * (nOps - 1) + 1 then zSig ⟨3 * (u - 1) + i.1, h⟩
      else 0 : ℚ) : ℝ) =
      if u = 0 then (zRaw i : ℝ)
      else if h : 3 * (u - 1) + i.1 < 3 * (nOps - 1) + 1 then (zSig ⟨3 * (u - 1) + i.1, h⟩ : ℝ)
      else 0 := fun u i => by split_ifs <;> simp
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_one,
    Rat.cast_natCast, ↓reduceIte, h1]
  refine congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    by_cases hcb : colorMatchBit j r.1 = true
    · simp only [hcb, ↓reduceIte, Rat.cast_pow, Rat.cast_sub, h1]
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero]
  · exact Finset.sum_congr rfl (fun _ _ => rfl)
  · exact Finset.sum_congr rfl (fun _ _ => rfl)
  · refine Finset.sum_congr rfl (fun rd _ => ?_)
    by_cases hb : (colorPairAt j rd.1.1).2 = rd.2 <;>
      by_cases hc : (colorPairAt j rd.1.1).1 = rd.2 <;>
      simp [hb, hc]

/-- Decode raw slot `r : Fin 4` of main index `mIdx`. -/
def mainRaw (P : CompilerParams) (mIdx : ℕ) (r : Fin 4) : Fin P.q :=
  let hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  natToTuple hq (4 + P.lSig) (mIdx % P.q ^ (4 + P.lSig)) ⟨r.1, by omega⟩

/-- Decode signal slot `ℓ : Fin P.lSig` of main index `mIdx`. -/
def mainSig (P : CompilerParams) (mIdx : ℕ) (ℓ : Fin P.lSig) : Fin P.q :=
  let hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  natToTuple hq (4 + P.lSig) (mIdx % P.q ^ (4 + P.lSig)) ⟨4 + ℓ.1, by omega⟩

/-- Decode free tag of main index `mIdx`. -/
def mainTag (P : CompilerParams) (mIdx : ℕ) : Fin P.T_tag :=
  ⟨(mIdx / P.q ^ (4 + P.lSig)) % P.T_tag, Nat.mod_lt _ P.T_tag_pos⟩

/-- Encode `(raw, sig, tag)` into a main index `< P.M0`. -/
def mainIdxEncode (P : CompilerParams) (raw : Fin 4 → Fin P.q)
    (sig : Fin P.lSig → Fin P.q) (tag : Fin P.T_tag) : Fin P.M0 :=
  let u : Fin (4 + P.lSig) → Fin P.q := fun i =>
    if h : i.1 < 4 then raw ⟨i.1, h⟩ else sig ⟨i.1 - 4, by omega⟩
  let tup := tupleToNat P.q (4 + P.lSig) u
  have htup : tup < P.q ^ (4 + P.lSig) :=
    tupleToNat_lt (lt_of_lt_of_le (by norm_num) P.q_ge_32) (4 + P.lSig) u
  ⟨tag.1 * P.q ^ (4 + P.lSig) + tup, by
    unfold CompilerParams.M0
    calc
      tag.1 * P.q ^ (4 + P.lSig) + tup
          < tag.1 * P.q ^ (4 + P.lSig) + P.q ^ (4 + P.lSig) := Nat.add_lt_add_left htup _
      _ = (tag.1 + 1) * P.q ^ (4 + P.lSig) := by ring
      _ ≤ P.T_tag * P.q ^ (4 + P.lSig) := Nat.mul_le_mul_right _ tag.2
      _ = P.q ^ (4 + P.lSig) * P.T_tag := Nat.mul_comm _ _⟩

lemma mainRaw_mainIdxEncode (P : CompilerParams) (raw : Fin 4 → Fin P.q)
    (sig : Fin P.lSig → Fin P.q) (tag : Fin P.T_tag) (r : Fin 4) :
    mainRaw P (mainIdxEncode P raw sig tag).1 r = raw r := by
  unfold mainRaw mainIdxEncode
  set hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  set u : Fin (4 + P.lSig) → Fin P.q := fun i =>
    if h : i.1 < 4 then raw ⟨i.1, h⟩ else sig ⟨i.1 - 4, by omega⟩
  have htup : tupleToNat P.q (4 + P.lSig) u < P.q ^ (4 + P.lSig) :=
    tupleToNat_lt hq (4 + P.lSig) u
  have hmod : (tag.1 * P.q ^ (4 + P.lSig) + tupleToNat P.q (4 + P.lSig) u) %
      P.q ^ (4 + P.lSig) = tupleToNat P.q (4 + P.lSig) u := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htup]
  rw [hmod]
  dsimp only
  rw [natToTuple_tupleToNat (lt_of_lt_of_le (by norm_num) P.q_ge_32) (4 + P.lSig) u]
  simp [u, r.2]

lemma mainSig_mainIdxEncode (P : CompilerParams) (raw : Fin 4 → Fin P.q)
    (sig : Fin P.lSig → Fin P.q) (tag : Fin P.T_tag) (ℓ : Fin P.lSig) :
    mainSig P (mainIdxEncode P raw sig tag).1 ℓ = sig ℓ := by
  unfold mainSig mainIdxEncode
  set hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  set u : Fin (4 + P.lSig) → Fin P.q := fun i =>
    if h : i.1 < 4 then raw ⟨i.1, h⟩ else sig ⟨i.1 - 4, by omega⟩
  have htup : tupleToNat P.q (4 + P.lSig) u < P.q ^ (4 + P.lSig) :=
    tupleToNat_lt hq (4 + P.lSig) u
  have hmod : (tag.1 * P.q ^ (4 + P.lSig) + tupleToNat P.q (4 + P.lSig) u) %
      P.q ^ (4 + P.lSig) = tupleToNat P.q (4 + P.lSig) u := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htup]
  rw [hmod]
  dsimp only
  rw [natToTuple_tupleToNat (lt_of_lt_of_le (by norm_num) P.q_ge_32) (4 + P.lSig) u]
  have hnot : ¬ 4 + ℓ.1 < 4 := by omega
  simp [u, hnot]

lemma mainTag_mainIdxEncode (P : CompilerParams) (raw : Fin 4 → Fin P.q)
    (sig : Fin P.lSig → Fin P.q) (tag : Fin P.T_tag) :
    mainTag P (mainIdxEncode P raw sig tag).1 = tag := by
  unfold mainTag mainIdxEncode
  set hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  set u : Fin (4 + P.lSig) → Fin P.q := fun i =>
    if h : i.1 < 4 then raw ⟨i.1, h⟩ else sig ⟨i.1 - 4, by omega⟩
  have htup : tupleToNat P.q (4 + P.lSig) u < P.q ^ (4 + P.lSig) :=
    tupleToNat_lt hq (4 + P.lSig) u
  have hdiv : (tag.1 * P.q ^ (4 + P.lSig) + tupleToNat P.q (4 + P.lSig) u) /
      P.q ^ (4 + P.lSig) = tag.1 := by
    rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (pow_pos hq _),
      Nat.div_eq_of_lt htup, zero_add]
  ext
  dsimp only
  rw [hdiv, Nat.mod_eq_of_lt tag.2]

/-- Designated raw field `r(ℓ) ∈ Fin 4` for signal `ℓ < lSig`: `ℓ % 3` or marker `3`. -/
def sigRawSlot (P : CompilerParams) (ℓ : Fin P.lSig) : Fin 4 :=
  if h : ℓ.1 < P.lSig - 1 then ⟨ℓ.1 % 3, by omega⟩ else 3

/-- Cyclic buffer loss `b(y - g)` in `{0, P.H_buf}`. -/
def bufCostQ (P : CompilerParams) (y g : Fin P.N_buf) : ℚ :=
  if (y.1 + P.N_buf - g.1) % P.N_buf < P.N0 then 0 else (P.H_buf : ℚ)

lemma bufCostQ_self (P : CompilerParams) (y : Fin P.N_buf) : bufCostQ P y y = 0 := by
  unfold bufCostQ
  have hN := P.N_buf_bounds
  have hN0_pos : 0 < P.N0 := by
    have hZ := hN.2.2
    unfold CompilerParams.N0
    omega
  have hmod : (y.1 + P.N_buf - y.1) % P.N_buf = 0 := by
    rw [show y.1 + P.N_buf - y.1 = P.N_buf from by omega, Nat.mod_self]
  simp [hN0_pos]

lemma bufCostQ_bounds (P : CompilerParams) (y g : Fin P.N_buf) :
    0 ≤ bufCostQ P y g ∧ bufCostQ P y g ≤ (P.H_buf : ℚ) := by
  unfold bufCostQ
  split_ifs <;> simp

/-- Check if `vals : Fin q → Fin q` is pure (constant). -/
def isPureTuple (q : ℕ) (hq : 0 < q) (vals : Fin q → Fin q) : Bool :=
  decide (∀ r : Fin q, vals r = vals ⟨0, hq⟩)

/-- Check if `vals : Fin q → Fin q` is Latin (surjective permutation of `Fin q`). -/
def isLatinTuple (q : ℕ) (vals : Fin q → Fin q) : Bool :=
  decide (∀ x : Fin q, ∃ r : Fin q, vals r = x)

/-- Validity predicate for a `q`-role Probe tuple `xs : Fin q → Fin M0`. -/
def isValidProbe (P : CompilerParams) (xs : Fin P.q → Fin P.M0) : Bool :=
  let hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  decide (∀ r1 r2 : Fin P.q, mainTag P (xs r1).1 = mainTag P (xs r2).1 → r1 = r2) &&
  decide (∀ s : Fin 4,
    isPureTuple P.q hq (fun r => mainRaw P (xs r).1 s) = true ∨
    isLatinTuple P.q (fun r => mainRaw P (xs r).1 s) = true)

/-- Observed marker value at `tVal : ℕ` across roles `xs` in a Latin-`t` Probe. -/
def probeObservedMarker (P : CompilerParams) (xs : Fin P.q → Fin P.M0) (tVal : ℕ) : ℕ :=
  match (List.finRange P.q).find? (fun r => decide ((mainRaw P (xs r).1 3).1 = tVal)) with
  | some r => (mainSig P (xs r).1 ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩).1
  | none => 0

/-- Probe flag score `ψ ∈ [-K, K]` over `ℚ`. -/
def probePsiQ (T : PermTest) (P : CompilerParams) (xs : Fin P.q → Fin P.M0) : ℚ :=
  let sigVals : Fin P.lSig → Fin P.q → Fin P.q := fun ℓ r => mainSig P (xs r).1 ℓ
  let rawVals : Fin 4 → Fin P.q → Fin P.q := fun s r => mainRaw P (xs r).1 s
  let hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  let nearAll : Bool := (List.finRange P.lSig).all (fun ℓ => isNearPrototypeQ P.q (sigVals ℓ))
  if !nearAll then -(P.K : ℚ)
  else
    let zRaw : Fin 3 → ℚ := fun i => F_empQ P.q (rawVals ⟨i.1, by omega⟩)
    let zSig : Fin (3 * (P.nOps - 1) + 1) → ℚ := fun ℓ =>
      F_empQ P.q (sigVals ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)
    if isPureTuple P.q hq (rawVals 3) then
      let mIdx : Fin P.lSig := ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩
      if F_empQ P.q (sigVals mIdx) = 1 then (P.K : ℚ)
      else
        (Finset.univ : Finset (Fin (9 ^ P.mWords))).inf'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos (by norm_num) _⟩⟩)
          (fun j => psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j.1 zRaw zSig)
    else
      match findAffineDatum P.q P.mWords (probeObservedMarker P xs) with
      | some j => psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j zRaw zSig
      | none => (P.K : ℚ)

lemma abs_probePsiQ_le_K (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (xs : Fin P.q → Fin P.M0) :
    |probePsiQ T P xs| ≤ (P.K : ℚ) := by
  unfold probePsiQ
  dsimp only
  set sigVals : Fin P.lSig → Fin P.q → Fin P.q := fun ℓ r => mainSig P (xs r).1 ℓ
  set rawVals : Fin 4 → Fin P.q → Fin P.q := fun s r => mainRaw P (xs r).1 s
  have hzR : ∀ i : Fin 3, 0 ≤ F_empQ P.q (rawVals ⟨i.1, by omega⟩) ∧
      F_empQ P.q (rawVals ⟨i.1, by omega⟩) ≤ 1 :=
    fun i => F_empQ_bounds P.q _
  have hzS : ∀ ℓ : Fin (3 * (P.nOps - 1) + 1),
      0 ≤ F_empQ P.q (sigVals ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩) ∧
      F_empQ P.q (sigVals ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩) ≤ 1 :=
    fun ℓ => F_empQ_bounds P.q _
  split_ifs with hnear hpure hmark
  · simp [abs_neg]
  · simp
  · set f : Fin (9 ^ P.mWords) → ℚ := fun j =>
      psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j.1
        (fun i => F_empQ P.q (rawVals ⟨i.1, by omega⟩))
        (fun ℓ => F_empQ P.q (sigVals ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩))
    have hne : (Finset.univ : Finset (Fin (9 ^ P.mWords))).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, pow_pos (by norm_num) _⟩⟩
    obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' hne f
    rw [hj0]
    exact abs_psiPolyQ_le_K T P hm hn hr j0.1 hzR hzS
  · cases hfind : findAffineDatum P.q P.mWords (probeObservedMarker P xs) with
    | none => simp
    | some j => exact abs_psiPolyQ_le_K T P hm hn hr j hzR hzS

/-- Unscaled Pair question height `H_pair ∈ [B, 2 * B)`. -/
def pairHeightQ (P : CompilerParams) (m1 m2 : ℕ) : ℚ :=
  (P.B : ℚ) + (1 / 2 : ℚ) * ∑ ℓ : Fin P.lSig,
    if mainSig P m1 ℓ = mainSig P m2 ℓ then 0 else (P.aSig ℓ : ℚ)

lemma pairHeightQ_bounds (P : CompilerParams) (m1 m2 : ℕ) :
    0 ≤ pairHeightQ P m1 m2 ∧ pairHeightQ P m1 m2 < 2 * (P.B : ℚ) := by
  unfold pairHeightQ
  have hsum_nn : 0 ≤ ∑ ℓ : Fin P.lSig,
      if mainSig P m1 ℓ = mainSig P m2 ℓ then (0 : ℚ) else (P.aSig ℓ : ℚ) :=
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  have hsum_le : ∑ ℓ : Fin P.lSig,
      (if mainSig P m1 ℓ = mainSig P m2 ℓ then (0 : ℚ) else (P.aSig ℓ : ℚ)) ≤ (P.Sa : ℚ) := by
    calc
      ∑ ℓ : Fin P.lSig, _ ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ : ℚ) := by
        refine Finset.sum_le_sum (fun ℓ _ => ?_)
        split_ifs
        · positivity
        · exact le_rfl
      _ = (P.Sa : ℚ) := by
          unfold CompilerParams.Sa
          rw [Fin.sum_univ_eq_sum_range (fun ℓ => (P.aSig ℓ : ℚ)) P.lSig]
          push_cast; rfl
  have hSa_lt : (P.Sa : ℚ) < (P.B : ℚ) := by
    unfold CompilerParams.B
    push_cast; linarith
  exact ⟨by positivity, by linarith⟩

/-- Unscaled Probe question height `H_probe ∈ (0, 2 * B)`. -/
def probeHeightQ (T : PermTest) (P : CompilerParams) (xs : Fin P.q → Fin P.M0) : ℚ :=
  (P.B : ℚ) + (∑ ℓ : Fin P.lSig, (P.aSig ℓ : ℚ) *
    (V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) -
      V_empQ P.q (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ)))) +
    P.eps * probePsiQ T P xs

lemma probeHeightQ_bounds (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (xs : Fin P.q → Fin P.M0) :
    0 < probeHeightQ T P xs ∧ probeHeightQ T P xs < 2 * (P.B : ℚ) := by
  unfold probeHeightQ
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hqR : (1 : ℚ) ≤ P.q := by exact_mod_cast le_trans (by norm_num) P.q_ge_32
  have hosc : ∀ ℓ : Fin P.lSig,
      |V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) -
        V_empQ P.q (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ))| ≤ 2 := by
    intro ℓ
    have hb1 := V_empQ_bounds hq (fun r => mainSig P (xs r).1 ℓ)
    have hb2 := V_empQ_bounds hq (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ))
    have hqinv : 1 / (P.q : ℚ) ≤ 1 := div_le_one_of_le₀ hqR (by positivity)
    rw [abs_le]
    constructor <;> linarith
  have hsum_abs : |∑ ℓ : Fin P.lSig, (P.aSig ℓ : ℚ) *
      (V_empQ P.q (fun r => mainSig P (xs r).1 ℓ) -
        V_empQ P.q (fun r => mainRaw P (xs r).1 (sigRawSlot P ℓ)))| ≤ 2 * (P.Sa : ℚ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      ∑ ℓ : Fin P.lSig, _ ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ : ℚ) * 2 := by
          refine Finset.sum_le_sum (fun ℓ _ => ?_)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hosc ℓ) (Nat.cast_nonneg _)
      _ = 2 * (P.Sa : ℚ) := by
          rw [← Finset.sum_mul, mul_comm]
          unfold CompilerParams.Sa
          rw [Fin.sum_univ_eq_sum_range (fun ℓ => (P.aSig ℓ : ℚ)) P.lSig]
          push_cast; rfl
  have hpsi : |P.eps * probePsiQ T P xs| < 1 := by
    rw [abs_mul, abs_of_pos P.eps_pos]
    have h1 := mul_le_mul_of_nonneg_left (abs_probePsiQ_le_K T P hm hn hr xs) P.eps_pos.le
    exact lt_of_le_of_lt h1 P.eps_mul_K_lt_one
  have hB_eq : (P.B : ℚ) = 100 * ((P.Sa : ℚ) + (P.K : ℚ) + 1) := by
    unfold CompilerParams.B; push_cast; rfl
  have hSa_nn : (0 : ℚ) ≤ P.Sa := Nat.cast_nonneg _
  have hK_nn : (0 : ℚ) ≤ P.K := Nat.cast_nonneg _
  rw [abs_le] at hsum_abs
  rw [abs_lt] at hpsi
  exact ⟨by linarith, by linarith⟩

/-- Main-alphabet unscaled price for `(mainIdx, qIdx, actMain)`. -/
def mainQuestionCostQ (T : PermTest) (P : CompilerParams)
    (mainIdx qIdx actMain : ℕ) : ℚ :=
  if qIdx < P.M0 * P.M0 then
    let m1 := qIdx / P.M0
    let m2 := qIdx % P.M0
    if m1 ≠ m2 ∧ (∀ r : Fin 4, mainRaw P m1 r = mainRaw P m2 r) then
      let H := pairHeightQ P m1 m2
      if (actMain = 0 ∧ mainIdx = m1) ∨ (0 < actMain ∧ mainIdx = m2) then 2 * H else 0
    else 0
  else
    let hM0 : 0 < P.M0 := by
      unfold CompilerParams.M0
      have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
      exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
    let pIdx := qIdx - P.M0 * P.M0
    let xs : Fin P.q → Fin P.M0 := natToTuple hM0 P.q pIdx
    if isValidProbe P xs then
      if hact : actMain < P.q then
        if (xs ⟨actMain, hact⟩).1 = mainIdx then (P.q : ℚ) * probeHeightQ T P xs else 0
      else 0
    else 0

lemma mainQuestionCostQ_bounds_and_zero (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (mainIdx qIdx : ℕ) :
    (∀ aMain : Fin P.q,
      0 ≤ mainQuestionCostQ T P mainIdx qIdx aMain.1 ∧
      mainQuestionCostQ T P mainIdx qIdx aMain.1 ≤ 2 * (P.q : ℚ) * (P.B : ℚ)) ∧
    (∃ aMain : Fin P.q, mainQuestionCostQ T P mainIdx qIdx aMain.1 = 0) := by
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hq32 : (32 : ℚ) ≤ P.q := by exact_mod_cast P.q_ge_32
  have hB_nn : (0 : ℚ) ≤ P.B := Nat.cast_nonneg _
  constructor
  · intro aMain
    unfold mainQuestionCostQ
    by_cases hpair : qIdx < P.M0 * P.M0
    · simp only [hpair, ↓reduceIte]
      split_ifs with _hcond _hact
      · have hp := pairHeightQ_bounds P (qIdx / P.M0) (qIdx % P.M0)
        refine ⟨by linarith only [hp.1], ?_⟩
        calc
          2 * pairHeightQ P (qIdx / P.M0) (qIdx % P.M0) ≤ 4 * (P.B : ℚ) := by
            linarith only [hp.2]
          _ ≤ 2 * (P.q : ℚ) * (P.B : ℚ) := by nlinarith only [hB_nn, hq32]
      · exact ⟨le_rfl, by positivity⟩
      · exact ⟨le_rfl, by positivity⟩
    · simp only [hpair, ↓reduceIte]
      have hM0 : 0 < P.M0 := by
        unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
      by_cases hval : isValidProbe P (natToTuple hM0 P.q (qIdx - P.M0 * P.M0)) = true
      · simp only [hval, ↓reduceIte]
        have hlt_q : aMain.1 < P.q := aMain.2
        simp only [hlt_q, ↓reduceDIte]
        by_cases heq : (natToTuple hM0 P.q (qIdx - P.M0 * P.M0) ⟨aMain.1, hlt_q⟩).1 = mainIdx
        · simp only [heq, ↓reduceIte]
          have hprobe := probeHeightQ_bounds T P hm hn hr
            (natToTuple hM0 P.q (qIdx - P.M0 * P.M0))
          refine ⟨mul_nonneg (Nat.cast_nonneg _) hprobe.1.le, ?_⟩
          exact (mul_le_mul_of_nonneg_left hprobe.2.le
            (Nat.cast_nonneg P.q)).trans_eq (by ring)
        · simp only [heq, ↓reduceIte]
          exact ⟨le_rfl, by positivity⟩
      · simp only [hval, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_rfl, by positivity⟩
  · unfold mainQuestionCostQ
    by_cases hpair : qIdx < P.M0 * P.M0
    · simp only [hpair, ↓reduceIte]
      by_cases hcond : qIdx / P.M0 ≠ qIdx % P.M0 ∧
          (∀ r : Fin 4, mainRaw P (qIdx / P.M0) r = mainRaw P (qIdx % P.M0) r)
      · have hcond_t : (qIdx / P.M0 ≠ qIdx % P.M0 ∧
            (∀ r : Fin 4, mainRaw P (qIdx / P.M0) r = mainRaw P (qIdx % P.M0) r)) ↔ True :=
          iff_true_intro hcond
        by_cases hm1 : mainIdx = qIdx / P.M0
        · refine ⟨⟨1, lt_of_lt_of_le (by norm_num) P.q_ge_32⟩, ?_⟩
          have hne : mainIdx ≠ qIdx % P.M0 := by rw [hm1]; exact hcond.1
          simp only [hcond_t, ↓reduceIte, one_ne_zero, false_and, zero_lt_one,
            true_and, hne, or_self]
        · refine ⟨⟨0, hq⟩, ?_⟩
          simp only [hcond_t, ↓reduceIte, true_and, hm1, lt_irrefl, false_and, or_self]
      · have hcond_f : (qIdx / P.M0 ≠ qIdx % P.M0 ∧
            (∀ r : Fin 4, mainRaw P (qIdx / P.M0) r = mainRaw P (qIdx % P.M0) r)) ↔ False :=
          iff_false_intro hcond
        exact ⟨⟨0, hq⟩, by simp only [hcond_f, ↓reduceIte]⟩
    · simp only [hpair, ↓reduceIte]
      set hM0 : 0 < P.M0 := by
        unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
      set xs := natToTuple hM0 P.q (qIdx - P.M0 * P.M0)
      by_cases hval : isValidProbe P xs = true
      · simp only [hval, ↓reduceIte]
        have hinj : Function.Injective (fun r : Fin P.q => (xs r).1) := by
          unfold isValidProbe at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
          intro r1 r2 heq
          apply hval.1 r1 r2
          have heq' : (xs r1).1 = (xs r2).1 := heq
          rw [heq']
        by_cases hex : ∃ j : Fin P.q, (xs j).1 = mainIdx
        · obtain ⟨j, hj⟩ := hex
          let a1 : Fin P.q := ⟨(j.1 + 1) % P.q, Nat.mod_lt _ hq⟩
          have ha1_ne : a1 ≠ j := by
            intro h
            have hval_eq : (j.1 + 1) % P.q = j.1 := congrArg Fin.val h
            have hj_lt : j.1 < P.q := j.2
            have hq32N : 32 ≤ P.q := P.q_ge_32
            have hmod : (j.1 + 1) % P.q = if j.1 + 1 < P.q then j.1 + 1 else 0 := by
              by_cases hlt : j.1 + 1 < P.q
              · simp [hlt, Nat.mod_eq_of_lt hlt]
              · have : j.1 + 1 = P.q := by omega
                simp [this]
            rw [hmod] at hval_eq
            split_ifs at hval_eq <;> omega
          refine ⟨a1, ?_⟩
          have hne : (xs a1).1 ≠ mainIdx := by
            intro h
            exact ha1_ne (hinj (h.trans hj.symm))
          simp [a1.2, hne]
        · refine ⟨⟨0, hq⟩, ?_⟩
          have hne : (xs ⟨0, hq⟩).1 ≠ mainIdx := fun h => hex ⟨⟨0, hq⟩, h⟩
          simp [hq, hne]
      · exact ⟨⟨0, hq⟩, by simp [hval]⟩

lemma permTestToLossTable_h_bounds (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hN_pos : 0 < P.N_buf)
    (x : Fin P.M) (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (a : Fin (2 * (P.q * P.N_buf))) :
    let v := if a.1 < P.q * P.N_buf then
        (mainQuestionCostQ T P (x.1 / P.N_buf) q.1 (a.1 / P.N_buf) +
          bufCostQ P ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
            ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩) / P.denom
      else P.P0 / P.denom
    0 ≤ v ∧ v ≤ 1 := by
  have hden := P.denom_bounds
  dsimp only
  by_cases hact : a.1 < P.q * P.N_buf
  · simp only [hact, ↓reduceIte]
    have hact' : a.1 < P.N_buf * P.q := lt_of_lt_of_eq hact (Nat.mul_comm P.q P.N_buf)
    have hdiv_lt : a.1 / P.N_buf < P.q := Nat.div_lt_of_lt_mul hact'
    have hmain_q := (mainQuestionCostQ_bounds_and_zero T P hm hn hr
        (x.1 / P.N_buf) q.1).1 ⟨a.1 / P.N_buf, hdiv_lt⟩
    have hbuf_q := bufCostQ_bounds P ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
        ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
    constructor
    · exact div_nonneg (add_nonneg hmain_q.1 hbuf_q.1) hden.1.le
    · rw [div_le_one hden.1]
      exact le_trans (add_le_add hmain_q.2 hbuf_q.2) hden.2.1
  · simp only [hact, ↓reduceIte]
    constructor
    · have hP0_nn : 0 ≤ P.P0 := by unfold CompilerParams.P0; exact Nat.cast_nonneg _
      exact div_nonneg hP0_nn hden.1.le
    · rw [div_le_one hden.1]
      exact hden.2.2

lemma permTestToLossTable_h_row_min (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hN_pos : 0 < P.N_buf)
    (x : Fin P.M) (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) :
    ∃ a : Fin (2 * (P.q * P.N_buf)),
      (if a.1 < P.q * P.N_buf then
        (mainQuestionCostQ T P (x.1 / P.N_buf) q.1 (a.1 / P.N_buf) +
          bufCostQ P ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
            ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩) / P.denom
      else P.P0 / P.denom) = 0 := by
  obtain ⟨aMain, haMain⟩ :=
    (mainQuestionCostQ_bounds_and_zero T P hm hn hr (x.1 / P.N_buf) q.1).2
  let bufIdx : Fin P.N_buf := ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
  have ha_lt : aMain.1 * P.N_buf + bufIdx.1 < P.q * P.N_buf := by
    calc
      aMain.1 * P.N_buf + bufIdx.1
          < aMain.1 * P.N_buf + P.N_buf := Nat.add_lt_add_left bufIdx.2 _
      _ = (aMain.1 + 1) * P.N_buf := by ring
      _ ≤ P.q * P.N_buf := Nat.mul_le_mul_right _ aMain.2
  refine ⟨⟨aMain.1 * P.N_buf + bufIdx.1, by omega⟩, ?_⟩
  simp only [ha_lt, ↓reduceIte]
  have hdiv : (aMain.1 * P.N_buf + bufIdx.1) / P.N_buf = aMain.1 := by
    rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hN_pos,
      Nat.div_eq_of_lt bufIdx.2, zero_add]
  have hmod : (aMain.1 * P.N_buf + bufIdx.1) % P.N_buf = bufIdx.1 := by
    rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bufIdx.2]
  have hbuf_eq : (⟨(aMain.1 * P.N_buf + bufIdx.1) % P.N_buf,
      Nat.mod_lt _ hN_pos⟩ : Fin P.N_buf) = bufIdx := by ext; exact hmod
  rw [hdiv, hbuf_eq, haMain, bufCostQ_self, add_zero, zero_div]

def permTestToLossTable_c (T : PermTest) (P : CompilerParams)
    (x : Fin P.M) (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q))
    (a : Fin (2 * (P.q * P.N_buf))) : ℚ :=
  let hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  let mainIdx := x.1 / P.N_buf
  let bufIdx : Fin P.N_buf := ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
  if a.1 < P.q * P.N_buf then
    let aMain := a.1 / P.N_buf
    let aBuf : Fin P.N_buf := ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
    (mainQuestionCostQ T P mainIdx q.1 aMain + bufCostQ P bufIdx aBuf) / P.denom
  else
    P.P0 / P.denom

/-- Explicit §3 + §6 + §7.5 `LossTable` compiled from `T : PermTest` at `(D, r0, rt)`. -/
def permTestToLossTable (T : PermTest) (D r0 rt : ℚ) : LossTable :=
  let P := compilerParamsOf T D r0 rt
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hX_pos : 0 < P.M := by unfold CompilerParams.M; exact Nat.mul_pos hM0_pos hN_pos
  have hQ_pos : 0 < P.M0 * P.M0 + P.M0 ^ P.q := by positivity
  have hA_pos : 0 < 2 * (P.q * P.N_buf) := by positivity
  { X := P.M
    Q := P.M0 * P.M0 + P.M0 ^ P.q
    A := 2 * (P.q * P.N_buf)
    hX := hX_pos
    hQ := hQ_pos
    hA := hA_pos
    c := permTestToLossTable_c T P
    h_bounds := permTestToLossTable_h_bounds T P rfl rfl rfl hN_pos
    h_row_min := permTestToLossTable_h_row_min T P rfl rfl rfl hN_pos }

lemma permTestToLossTable_X (T : PermTest) (D r0 rt : ℚ) :
    (permTestToLossTable T D r0 rt).X = (compilerParamsOf T D r0 rt).M := rfl

lemma permTestToLossTable_Q (T : PermTest) (D r0 rt : ℚ) :
    (permTestToLossTable T D r0 rt).Q =
      (compilerParamsOf T D r0 rt).M0 * (compilerParamsOf T D r0 rt).M0 +
        (compilerParamsOf T D r0 rt).M0 ^ (compilerParamsOf T D r0 rt).q := rfl

lemma permTestToLossTable_A (T : PermTest) (D r0 rt : ℚ) :
    (permTestToLossTable T D r0 rt).A =
      2 * ((compilerParamsOf T D r0 rt).q * (compilerParamsOf T D r0 rt).N_buf) := rfl

private lemma fin_val_cast {n m : ℕ} (h : n = m) (i : Fin n) : (Fin.cast h i).1 = i.1 := by
  subst h; rfl

private lemma lossTable_c_cast {X₀ Q₀ A₀ : ℕ} (hX₀ : 0 < X₀) (hQ₀ : 0 < Q₀) (hA₀ : 0 < A₀)
    (c₀ : Fin X₀ → Fin Q₀ → Fin A₀ → ℚ)
    (hb : ∀ x q a, 0 ≤ c₀ x q a ∧ c₀ x q a ≤ 1)
    (hr : ∀ x q, ∃ a, c₀ x q a = 0)
    (L : LossTable)
    (hL : L = ⟨X₀, Q₀, A₀, hX₀, hQ₀, hA₀, c₀, hb, hr⟩)
    (hX : L.X = X₀) (hQ : L.Q = Q₀) (hA : L.A = A₀)
    (x : Fin L.X) (q : Fin L.Q) (a : Fin L.A) :
    L.c x q a = c₀ (Fin.cast hX x) (Fin.cast hQ q) (Fin.cast hA a) := by
  subst hL
  have hx : Fin.cast hX x = x := Fin.ext rfl
  have hq : Fin.cast hQ q = q := Fin.ext rfl
  have ha : Fin.cast hA a = a := Fin.ext rfl
  rw [hx, hq, ha]

private lemma permTestToLossTable_c_raw (T : PermTest) (D r0 rt : ℚ)
    {P : CompilerParams} (hP : compilerParamsOf T D r0 rt = P) :
    ∃ (hX₀ : 0 < P.M) (hQ₀ : 0 < P.M0 * P.M0 + P.M0 ^ P.q) (hA₀ : 0 < 2 * (P.q * P.N_buf))
      (hb : ∀ x q a, 0 ≤ permTestToLossTable_c T P x q a ∧
        permTestToLossTable_c T P x q a ≤ 1)
      (hr : ∀ x q, ∃ a, permTestToLossTable_c T P x q a = 0),
      permTestToLossTable T D r0 rt =
        ⟨P.M, P.M0 * P.M0 + P.M0 ^ P.q, 2 * (P.q * P.N_buf), hX₀, hQ₀, hA₀,
          permTestToLossTable_c T P, hb, hr⟩ := by
  subst hP
  have hq_pos : 0 < (compilerParamsOf T D r0 rt).q :=
    lt_of_lt_of_le (by norm_num) (compilerParamsOf T D r0 rt).q_ge_32
  have hM0_pos : 0 < (compilerParamsOf T D r0 rt).M0 := by
    unfold CompilerParams.M0
    exact Nat.mul_pos (pow_pos hq_pos _) (compilerParamsOf T D r0 rt).T_tag_pos
  have hN_pos : 0 < (compilerParamsOf T D r0 rt).N_buf :=
    (compilerParamsOf T D r0 rt).N_buf_bounds.1
  have hX_pos : 0 < (compilerParamsOf T D r0 rt).M := by
    unfold CompilerParams.M; exact Nat.mul_pos hM0_pos hN_pos
  have hQ_pos : 0 < (compilerParamsOf T D r0 rt).M0 * (compilerParamsOf T D r0 rt).M0 +
      (compilerParamsOf T D r0 rt).M0 ^ (compilerParamsOf T D r0 rt).q := by positivity
  have hA_pos : 0 < 2 * ((compilerParamsOf T D r0 rt).q *
      (compilerParamsOf T D r0 rt).N_buf) := by positivity
  refine ⟨hX_pos, hQ_pos, hA_pos,
    permTestToLossTable_h_bounds T (compilerParamsOf T D r0 rt) rfl rfl rfl hN_pos,
    permTestToLossTable_h_row_min T (compilerParamsOf T D r0 rt) rfl rfl rfl hN_pos, ?_⟩
  unfold permTestToLossTable
  rfl

lemma permTestToLossTable_c_eq (T : PermTest) (D r0 rt : ℚ)
    {P : CompilerParams} (hP : compilerParamsOf T D r0 rt = P)
    (hX : (permTestToLossTable T D r0 rt).X = P.M)
    (hQ : (permTestToLossTable T D r0 rt).Q = P.M0 * P.M0 + P.M0 ^ P.q)
    (hA : (permTestToLossTable T D r0 rt).A = 2 * (P.q * P.N_buf))
    (x : Fin (permTestToLossTable T D r0 rt).X)
    (q : Fin (permTestToLossTable T D r0 rt).Q)
    (a : Fin (permTestToLossTable T D r0 rt).A) :
    (permTestToLossTable T D r0 rt).c x q a =
      if (Fin.cast hA a).1 < P.q * P.N_buf then
        (mainQuestionCostQ T P ((Fin.cast hX x).1 / P.N_buf) (Fin.cast hQ q).1
            ((Fin.cast hA a).1 / P.N_buf) +
          bufCostQ P ⟨(Fin.cast hX x).1 % P.N_buf, Nat.mod_lt _ P.N_buf_bounds.1⟩
            ⟨(Fin.cast hA a).1 % P.N_buf, Nat.mod_lt _ P.N_buf_bounds.1⟩) / P.denom
      else P.P0 / P.denom := by
  obtain ⟨hX₀, hQ₀, hA₀, hb, hr, hL⟩ := permTestToLossTable_c_raw T D r0 rt hP
  rw [lossTable_c_cast hX₀ hQ₀ hA₀ (permTestToLossTable_c T P) hb hr
    (permTestToLossTable T D r0 rt) hL hX hQ hA x q a]
  rfl

/-- Explicit computable §5.5 + §6.5 gap coefficient `L_F(T, D, r0) ≥ 1`, independent of `rt`. -/
def permTestLF (T : PermTest) (D r0 : ℚ) : ℚ :=
  let P := compilerParamsOf T D r0 (effR0 r0)
  let D1 : ℕ := (4 + P.lSig) * P.kPow + 16 * (P.B + 1) + P.Sa + P.H_buf + 2
  let E0 : ℕ := 1 + P.Sa * (P.lSig + 5) + 4 * (2 * P.B + P.s0 / 8) +
    2 * P.B * P.q * (P.lSig + 9)
  let E2 : ℕ := E0 * (1 + 8 * P.B + 4 * P.B * P.q)
  let wordSum : ℕ := ∑ r : Fin T.words.length, (14 + 16 * (T.words[r]).length)
  let Cd : ℕ := 100000 * P.q ^ 2
  let mCoeff : ℕ := 1 + P.Sa * (P.lSig + 3) + 2 * P.B * P.q * (P.lSig + 7)
  let m1 : ℕ := mCoeff + 2 * P.B * P.q * Cd * 4 * P.q * mCoeff
  let m2 : ℕ := m1 + 2 * P.B * P.q * P.lSig * P.Gprod * 8 * P.q * m1
  let m3 : ℕ := m2 + 2 * P.B * P.q * 2 * m2 * P.epsInv
  let m4 : ℕ := m3 + 2 * P.B * P.q * 2 * m3 * P.epsInv
  let Lstar : ℚ := max 1 ((2 + (wordSum : ℚ)) * ((m4 : ℚ) * (P.epsInv : ℚ)))
  let u0Inv : ℚ := max 1 (max (4 * (5 + 4 * (D1 : ℚ)) / P.r0) (16 * (D1 : ℚ) * (E0 : ℚ) / P.r0))
  let cInv : ℚ := 8 * (D1 : ℚ) / P.r0
  max 1 (max u0Inv (Lstar * (E2 : ℚ) * cInv))

lemma permTestLF_ge_one (T : PermTest) (D r0 : ℚ) : 1 ≤ permTestLF T D r0 := by
  unfold permTestLF
  exact le_max_left 1 _

lemma permTestLF_pos (T : PermTest) (D r0 : ℚ) : 0 < permTestLF T D r0 :=
  lt_of_lt_of_le zero_lt_one (permTestLF_ge_one T D r0)

lemma compilerParamsOf_exact {T : PermTest} {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0) :
    (compilerParamsOf T D r0 rt).D = D ∧
    (compilerParamsOf T D r0 rt).r0 = r0 ∧
    (compilerParamsOf T D r0 rt).rt = rt := by
  unfold compilerParamsOf
  refine ⟨?_, ?_, ?_⟩
  · unfold effD; simp [hD0, hD1]
  · unfold effR0; simp [hr0]
  · unfold effRt effR0; simp [hr0, hrt1, hrt2]

/-! ### Computability (`Primrec` / `Computable`) of `permTestToLossTable` and `permTestLF` -/

lemma primrec_prodRange {α : Type*} [Primcodable α] {fn : α → ℕ} {f : α → ℕ → ℕ}
    (hfn : Primrec fn) (hf : Primrec₂ f) :
    Primrec (fun a => ∏ i ∈ Finset.range (fn a), f a i) := by
  have heq : ∀ a, ∏ i ∈ Finset.range (fn a), f a i =
      (List.range (fn a)).foldr (fun i acc => f a i * acc) 1 := by
    intro a
    induction (fn a) with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_comm, ih]
      clear ih
      have hfold : ∀ L : List ℕ, L.foldr (fun i acc => f a i * acc) 1 =
          (L.map (fun i => f a i)).prod := by
        intro L
        induction L with
        | nil => simp
        | cons x xs ihx => simp [List.foldr_cons, ihx]
      rw [hfold, hfold]
      simp [List.range_succ, List.prod_append, mul_comm]
  have hstep : Primrec₂ (fun (a : α) (p : ℕ × ℕ) => f a p.1 * p.2) :=
    Primrec₂.mk (Primrec.nat_mul.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldr (Primrec.list_range.comp hfn) (Primrec.const 1) hstep).of_eq
    (fun a => (heq a).symm)

/-- Primitive recursive ceiling of a `RatRep` (exact `Nat.ceil` for positive rationals). -/
def ratRepCeil (r : RatRep) : ℕ :=
  if r.1 || decide (r.2.2 = 0) then 0 else (r.2.1 + r.2.2 - 1) / r.2.2

lemma ratRepCeil_eq_natCeil {q : ℚ} (hq : 0 < q) :
    ratRepCeil (ratToRatRep q) = Nat.ceil q := by
  unfold ratRepCeil ratToRatRep
  have hnot : decide (q.num < 0) = false := decide_eq_false (not_lt.mpr (Rat.num_nonneg.mpr hq.le))
  have hden0 : decide (q.den = 0) = false := decide_eq_false q.den_nz
  have hnum_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq.ne')
  simp only [hnot, hden0, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  symm
  have hk_pos : 0 < (q.num.natAbs + q.den - 1) / q.den := by
    rw [Nat.div_pos_iff]
    exact ⟨q.den_pos, by omega⟩
  have hq_eq : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    have hnum_eq : q.num = (q.num.natAbs : ℤ) := by
      have : 0 ≤ q.num := Rat.num_nonneg.mpr hq.le
      omega
    conv_lhs => rw [← Rat.num_div_den q, hnum_eq, Int.cast_natCast]
  have hdenR : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hceil_lt : ((((q.num.natAbs + q.den - 1) / q.den - 1 : ℕ) : ℚ)) <
      (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    rw [lt_div_iff₀ hdenR]
    have hsub_lt : ((q.num.natAbs + q.den - 1) / q.den - 1) * q.den < q.num.natAbs := by
      have hmul_le : ((q.num.natAbs + q.den - 1) / q.den) * q.den ≤ q.num.natAbs + q.den - 1 :=
        Nat.div_mul_le_self _ _
      have : ((q.num.natAbs + q.den - 1) / q.den - 1) * q.den + q.den =
          ((q.num.natAbs + q.den - 1) / q.den) * q.den := by
        calc
          _ = (((q.num.natAbs + q.den - 1) / q.den - 1) + 1) * q.den := by ring
          _ = ((q.num.natAbs + q.den - 1) / q.den) * q.den := by
              rw [Nat.sub_add_cancel hk_pos]
      omega
    exact_mod_cast hsub_lt
  have hceil_le : (q.num.natAbs : ℚ) / (q.den : ℚ) ≤
      (((q.num.natAbs + q.den - 1) / q.den : ℕ) : ℚ) := by
    rw [div_le_iff₀ hdenR]
    have hlt : q.num.natAbs + q.den - 1 <
        q.den * ((q.num.natAbs + q.den - 1) / q.den + 1) :=
      Nat.lt_mul_div_succ _ q.den_pos
    have hle : q.num.natAbs ≤ ((q.num.natAbs + q.den - 1) / q.den) * q.den := by
      rw [mul_add, mul_one, mul_comm q.den _] at hlt
      omega
    exact_mod_cast hle
  rw [← hq_eq] at hceil_lt hceil_le
  rw [Nat.ceil_eq_iff hk_pos.ne']
  exact ⟨hceil_lt, hceil_le⟩

lemma primrec_ratRepCeil : Primrec ratRepCeil := by
  unfold ratRepCeil
  have hb : Primrec (fun r : RatRep => r.1 || decide (r.2.2 = 0)) :=
    Primrec.or.comp Primrec.fst
      ((PrimrecRel.decide Primrec.eq).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
  have hdiv : Primrec (fun r : RatRep => (r.2.1 + r.2.2 - 1) / r.2.2) :=
    Primrec.nat_div.comp
      (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp hb (Primrec.const true)) (Primrec.const 0) hdiv

/-- `RatRep` absolute value, min, max. -/
def ratRepAbs (a : RatRep) : RatRep :=
  normRatRep false a.2.1 a.2.2

def ratRepMin (a b : RatRep) : RatRep :=
  if ratRepLe a b then normRatRep a.1 a.2.1 a.2.2 else normRatRep b.1 b.2.1 b.2.2

def ratRepMax (a b : RatRep) : RatRep :=
  if ratRepLe a b then normRatRep b.1 b.2.1 b.2.2 else normRatRep a.1 a.2.1 a.2.2

lemma ratRepToRat_abs (a : RatRep) : ratRepToRat (ratRepAbs a) = |ratRepToRat a| := by
  unfold ratRepAbs
  rw [ratRepToRat_normRatRep]
  by_cases ha0 : a.2.2 = 0
  · simp [ratRepToRat, ha0]
  · cases h1 : a.1 <;>
      simp [ratRepToRat, ha0, h1,
        abs_of_nonneg (by positivity : (0 : ℚ) ≤ (a.2.1 : ℚ) / (a.2.2 : ℚ))]

lemma ratRepToRat_min (a b : RatRep) :
    ratRepToRat (ratRepMin a b) = min (ratRepToRat a) (ratRepToRat b) := by
  unfold ratRepMin
  simp only [ratRepLe_iff]
  split_ifs with h
  · rw [ratRepToRat_normRatRep]; exact (min_eq_left h).symm
  · rw [ratRepToRat_normRatRep]; exact (min_eq_right (le_of_not_ge h)).symm

lemma ratRepToRat_max (a b : RatRep) :
    ratRepToRat (ratRepMax a b) = max (ratRepToRat a) (ratRepToRat b) := by
  unfold ratRepMax
  simp only [ratRepLe_iff]
  split_ifs with h
  · rw [ratRepToRat_normRatRep]; exact (max_eq_right h).symm
  · rw [ratRepToRat_normRatRep]; exact (max_eq_left (le_of_not_ge h)).symm

lemma primrec_ratRepAbs : Primrec ratRepAbs :=
  primrec_normRatRep.comp ((Primrec.const false).pair
    ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)))

lemma primrec_ratRepMin : Primrec₂ ratRepMin := by
  refine Primrec₂.mk ?_
  have p1 : Primrec (fun p : RatRep × RatRep => p.1) := Primrec.fst
  have p2 : Primrec (fun p : RatRep × RatRep => p.2) := Primrec.snd
  have h1 := primrec_normRatRep.comp ((Primrec.fst.comp p1).pair
    ((Primrec.fst.comp (Primrec.snd.comp p1)).pair (Primrec.snd.comp (Primrec.snd.comp p1))))
  have h2 := primrec_normRatRep.comp ((Primrec.fst.comp p2).pair
    ((Primrec.fst.comp (Primrec.snd.comp p2)).pair (Primrec.snd.comp (Primrec.snd.comp p2))))
  exact Primrec.ite
    (Primrec.eq.comp (primrec_ratRepLe.comp p1 p2) (Primrec.const true)) h1 h2

lemma primrec_ratRepMax : Primrec₂ ratRepMax := by
  refine Primrec₂.mk ?_
  have p1 : Primrec (fun p : RatRep × RatRep => p.1) := Primrec.fst
  have p2 : Primrec (fun p : RatRep × RatRep => p.2) := Primrec.snd
  have h1 := primrec_normRatRep.comp ((Primrec.fst.comp p2).pair
    ((Primrec.fst.comp (Primrec.snd.comp p2)).pair (Primrec.snd.comp (Primrec.snd.comp p2))))
  have h2 := primrec_normRatRep.comp ((Primrec.fst.comp p1).pair
    ((Primrec.fst.comp (Primrec.snd.comp p1)).pair (Primrec.snd.comp (Primrec.snd.comp p1))))
  exact Primrec.ite
    (Primrec.eq.comp (primrec_ratRepLe.comp p1 p2) (Primrec.const true)) h1 h2

lemma decodeRatRep_encodeRatRep_of_canonical {r : RatRep} (hcan : ratRepCanonical r = true) :
    decodeRatRep (encodeRatRep r) = some r := by
  rcases r with ⟨r1, r21, r22⟩
  unfold decodeRatRep encodeRatRep
  simp only [Nat.unpair_pair]
  cases r1
  · simp [hcan]
  · have hr21 : r21 ≠ 0 := by
      intro h0
      subst h0
      simp [ratRepCanonical] at hcan
    simp [hr21, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr21), hcan]

lemma encodeRat_ratRepToRat_of_canonical {r : RatRep} (hcan : ratRepCanonical r = true) :
    encodeRat (ratRepToRat r) = encodeRatRep r := by
  have hdec : decodeRatRep (encodeRatRep r) = some r :=
    decodeRatRep_encodeRatRep_of_canonical hcan
  have hinv := congrArg decodeRatRep (encodeRat_eq_encodeRatRep (ratRepToRat r))
  -- Directly compare canonical fields to `ratToRatRep`:
  unfold ratRepCanonical at hcan
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
  rcases hcan with ⟨⟨hden, hgcd⟩, hzero⟩
  have hden0 : r.2.2 ≠ 0 := hden.ne'
  have hr_eq : ratToRatRep (ratRepToRat r) = r := by
    have hq_eq : (ratRepToRat r) = if r.1 then -((r.2.1 : ℚ) / (r.2.2 : ℚ))
        else (r.2.1 : ℚ) / (r.2.2 : ℚ) := by
      unfold ratRepToRat; simp [hden0]
    by_cases hn0 : r.2.1 = 0
    · simp only [hn0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hzero
      have hfalse : r.1 = false := hzero.1
      have hden1 : r.2.2 = 1 := hzero.2
      have hq0 : ratRepToRat r = 0 := by rw [hq_eq, hfalse, hn0]; simp
      rw [hq0]
      rcases r with ⟨r1, r21, r22⟩
      dsimp at hfalse hn0 hden1
      subst hfalse; subst hn0; subst hden1
      simp [ratToRatRep]
    · have hq_rat : ratRepToRat r =
          (if r.1 then -((r.2.1 : ℤ) : ℚ) else ((r.2.1 : ℤ) : ℚ)) / (r.2.2 : ℚ) := by
        rw [hq_eq]
        cases r.1 <;> simp [neg_div]
      have hcop_int : Nat.Coprime (if r.1 then -(r.2.1 : ℤ) else (r.2.1 : ℤ)).natAbs r.2.2 := by
        cases r.1 <;> simpa using hgcd
      have hden_posZ : (0 : ℤ) < (r.2.2 : ℤ) := by exact_mod_cast hden
      have hq_rat' : ratRepToRat r =
          ((if r.1 then -(r.2.1 : ℤ) else (r.2.1 : ℤ) : ℤ) : ℚ) / (r.2.2 : ℚ) := by
        rw [hq_rat]; push_cast; rfl
      have hcop_Z : Nat.Coprime (if r.1 then -(r.2.1 : ℤ) else (r.2.1 : ℤ)).natAbs
          (r.2.2 : ℤ).natAbs := by
        simpa using hcop_int
      have hnum_v : (ratRepToRat r).num = if r.1 then -(r.2.1 : ℤ) else (r.2.1 : ℤ) := by
        rw [hq_rat']
        exact Rat.num_div_eq_of_coprime hden_posZ hcop_Z
      have hden_v : (ratRepToRat r).den = r.2.2 := by
        rw [hq_rat']
        have hdz := Rat.den_div_eq_of_coprime hden_posZ hcop_Z
        exact_mod_cast hdz
      unfold ratToRatRep
      rw [hnum_v, hden_v]
      rcases r with ⟨r1, r21, r22⟩
      dsimp at hn0 ⊢
      cases r1
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast]
        rw [decide_eq_false (by omega)]
      · simp only [↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
        rw [decide_eq_true (by omega)]
  rw [encodeRat_eq_encodeRatRep, hr_eq]

/-- Effective `RatRep` clamps matching `effD`, `effR0`, `effRt`. -/
def effDRep (d : RatRep) : RatRep :=
  if ratRepLt (false, 0, 1) d && ratRepLt d (false, 1, 1) then
    normRatRep d.1 d.2.1 d.2.2
  else (false, 1, 4)

def effR0Rep (r0 : RatRep) : RatRep :=
  if ratRepLt (false, 0, 1) r0 then normRatRep r0.1 r0.2.1 r0.2.2 else (false, 1, 1)

def effRtRep (r0 rt : RatRep) : RatRep :=
  let r0' := effR0Rep r0
  let half := ratRepDiv r0' (false, 2, 1)
  if ratRepLe half rt && ratRepLe rt r0' then normRatRep rt.1 rt.2.1 rt.2.2 else r0'

lemma ratRepToRat_effDRep (d : RatRep) :
    ratRepToRat (effDRep d) = effD (ratRepToRat d) := by
  unfold effDRep effD
  simp only [Bool.and_eq_true, ratRepLt_iff]
  have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
  have h1 : ratRepToRat (false, 1, 1) = 1 := by simp [ratRepToRat]
  have h14 : ratRepToRat (false, 1, 4) = 1 / 4 := by norm_num [ratRepToRat]
  rw [h0, h1]
  split_ifs with h
  · rw [ratRepToRat_normRatRep]
  · exact h14

lemma ratRepToRat_effR0Rep (r0 : RatRep) :
    ratRepToRat (effR0Rep r0) = effR0 (ratRepToRat r0) := by
  unfold effR0Rep effR0
  simp only [ratRepLt_iff]
  have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
  have h1 : ratRepToRat (false, 1, 1) = 1 := by simp [ratRepToRat]
  rw [h0]
  split_ifs with h
  · rw [ratRepToRat_normRatRep]
  · exact h1

lemma ratRepToRat_effRtRep (r0 rt : RatRep) :
    ratRepToRat (effRtRep r0 rt) = effRt (ratRepToRat r0) (ratRepToRat rt) := by
  unfold effRtRep effRt
  simp only [Bool.and_eq_true, ratRepLe_iff, ratRepToRat_div, ratRepToRat_effR0Rep]
  have h2 : ratRepToRat (false, 2, 1) = 2 := by norm_num [ratRepToRat]
  rw [h2]
  split_ifs with h
  · rw [ratRepToRat_normRatRep]
  · exact ratRepToRat_effR0Rep r0

lemma primrec_effDRep : Primrec effDRep := by
  unfold effDRep
  have h1 := primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) Primrec.id
  have h2 := primrec_ratRepLt.comp Primrec.id (Primrec.const (false, 1, 1))
  have hn := primrec_normRatRep.comp
    (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)))
  exact Primrec.ite (Primrec.eq.comp (Primrec.and.comp h1 h2) (Primrec.const true))
    hn (Primrec.const (false, 1, 4))

lemma primrec_effR0Rep : Primrec effR0Rep := by
  unfold effR0Rep
  have h1 := primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) Primrec.id
  have hn := primrec_normRatRep.comp
    (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)))
  exact Primrec.ite (Primrec.eq.comp h1 (Primrec.const true)) hn (Primrec.const (false, 1, 1))

lemma primrec_effRtRep : Primrec₂ effRtRep := by
  refine Primrec₂.mk ?_
  unfold effRtRep
  have p2 : Primrec (fun p : RatRep × RatRep => p.2) := Primrec.snd
  have hr0' : Primrec (fun p : RatRep × RatRep => effR0Rep p.1) :=
    primrec_effR0Rep.comp Primrec.fst
  have hhalf : Primrec (fun p : RatRep × RatRep => ratRepDiv (effR0Rep p.1) (false, 2, 1)) :=
    primrec_ratRepDiv.comp hr0' (Primrec.const (false, 2, 1))
  have hc1 := primrec_ratRepLe.comp hhalf p2
  have hc2 := primrec_ratRepLe.comp p2 hr0'
  have hn := primrec_normRatRep.comp ((Primrec.fst.comp p2).pair
    ((Primrec.fst.comp (Primrec.snd.comp p2)).pair (Primrec.snd.comp (Primrec.snd.comp p2))))
  exact Primrec.ite (Primrec.eq.comp (Primrec.and.comp hc1 hc2) (Primrec.const true)) hn hr0'

def decodeWordsRep (encW : ℕ) : List (List IntRep) :=
  (decodeNatList encW).map (fun wc => (decodeNatList wc).map decodeIntRep)

def decodeTTRep (encTT : ℕ) : List Bool :=
  (decodeNatList encTT).map (fun b => decide (b = 1))

lemma primrec_decodeWordsRep : Primrec decodeWordsRep := by
  unfold decodeWordsRep
  refine Primrec.list_map primrec_decodeNatList (Primrec₂.mk ?_)
  exact Primrec.list_map (primrec_decodeNatList.comp Primrec.snd)
    (Primrec.to₂ (primrec_decodeIntRep.comp Primrec.snd))

lemma primrec_decodeTTRep : Primrec decodeTTRep := by
  unfold decodeTTRep
  refine Primrec.list_map primrec_decodeNatList (Primrec₂.mk ?_)
  exact ((PrimrecRel.decide Primrec.eq).comp Primrec.snd (Primrec.const 1)).of_eq (fun p => by
    by_cases h : p.2 = 1 <;> simp [h])

lemma decodePermTest_fields_of_encode (T : PermTest) :
    let p1 := Nat.unpair (encodePermTest T)
    let p2 := Nat.unpair p1.2
    p1.1 = T.numGens ∧
    decodeWordsRep p2.1 = T.words.map (List.map intToIntRep) ∧
    decodeTTRep p2.2 = ((List.range (2 ^ T.words.length)).map
      (fun m => T.accept (maskToBoolList T.words.length m))) := by
  unfold encodePermTest decodeWordsRep decodeTTRep
  simp only [Nat.unpair_pair, decodeNatList_encodeNatList, List.map_map]
  refine ⟨trivial, ?_, ?_⟩
  · refine List.map_congr_left (fun w _ => ?_)
    simp only [Function.comp_apply, decodeNatList_encodeNatList, List.map_map]
    refine List.map_congr_left (fun z _ => ?_)
    exact decodeIntRep_encodeInt z
  · refine List.map_congr_left (fun m _ => ?_)
    simp only [Function.comp_apply]
    cases T.accept (maskToBoolList T.words.length m) <;> simp

lemma primrec_letterNameIdxRep : Primrec₂ letterNameIdxRep := by
  refine Primrec₂.mk ?_
  unfold letterNameIdxRep
  have hg : Primrec (fun p : ℕ × IntRep => p.1) := Primrec.fst
  have hr1 : Primrec (fun p : ℕ × IntRep => p.2.1) := Primrec.fst.comp Primrec.snd
  have hr2 : Primrec (fun p : ℕ × IntRep => p.2.2) := Primrec.snd.comp Primrec.snd
  have hfalse : PrimrecPred (fun p : ℕ × IntRep => p.2.1 = false) :=
    Primrec.eq.comp hr1 (Primrec.const false)
  have h0 : PrimrecPred (fun p : ℕ × IntRep => p.2.2 = 0) :=
    Primrec.eq.comp hr2 (Primrec.const 0)
  have hle1 : PrimrecPred (fun p : ℕ × IntRep => p.2.2 ≤ p.1) :=
    Primrec.nat_le.comp hr2 hg
  have hle2 : PrimrecPred (fun p : ℕ × IntRep => p.2.2 + 1 ≤ p.1) :=
    Primrec.nat_le.comp (Primrec.nat_add.comp hr2 (Primrec.const 1)) hg
  have hb1 : Primrec (fun p : ℕ × IntRep => 1 + (p.2.2 - 1)) :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_sub.comp hr2 (Primrec.const 1))
  have hb2 : Primrec (fun p : ℕ × IntRep => 1 + p.1 + p.2.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) hg) hr2
  exact Primrec.ite hfalse
    (Primrec.ite h0 (Primrec.const 0) (Primrec.ite hle1 hb1 (Primrec.const 0)))
    (Primrec.ite hle2 hb2 (Primrec.const 0))

lemma primrec_totalOpsData : Primrec₂ totalOpsData := by
  refine Primrec₂.mk ?_
  unfold totalOpsData
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
    (Primrec.list_sum Primrec.snd)

lemma primrec_wordOffsetData :
    Primrec (fun p : ℕ × List ℕ × ℕ => wordOffsetData p.1 p.2.1 p.2.2) := by
  unfold wordOffsetData
  have htake : Primrec (fun p : ℕ × List ℕ × ℕ => p.2.1.take p.2.2) :=
    Primrec.list_take.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst))
    (Primrec.list_sum htake)

lemma primrec_wordOffsetData_of {α : Type*} [Primcodable α]
    {fg : α → ℕ} {flens : α → List ℕ} {fr : α → ℕ}
    (hfg : Primrec fg) (hflens : Primrec flens) (hfr : Primrec fr) :
    Primrec (fun a => wordOffsetData (fg a) (flens a) (fr a)) := by
  unfold wordOffsetData
  have htake : Primrec (fun a => (flens a).take (fr a)) := Primrec.list_take.comp hfr hflens
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 1 : Primrec (fun _ : α => 1))
      (Primrec.nat_mul.comp (Primrec.const 2 : Primrec (fun _ : α => 2)) hfg))
    (Primrec.list_sum htake)

lemma primrec_suffixNameIdxData_of {α : Type*} [Primcodable α]
    {fg : α → ℕ} {flens : α → List ℕ} {fr fp : α → ℕ}
    (hfg : Primrec fg) (hflens : Primrec flens) (hfr : Primrec fr) (hfp : Primrec fp) :
    Primrec (fun a => suffixNameIdxData (fg a) (flens a) (fr a) (fp a)) := by
  unfold suffixNameIdxData
  have hget : Primrec (fun a => (flens a).getD (fr a) 0) :=
    (Primrec.list_getD 0).comp hflens hfr
  have hwo := primrec_wordOffsetData_of hfg hflens hfr
  exact Primrec.ite (Primrec.nat_lt.comp hfp hget) (Primrec.nat_add.comp hwo hfp)
    (Primrec.const 0 : Primrec (fun _ : α => 0))

lemma primrec_suffixNameIdxData :
    Primrec (fun p : (ℕ × List ℕ) × (ℕ × ℕ) => suffixNameIdxData p.1.1 p.1.2 p.2.1 p.2.2) :=
  primrec_suffixNameIdxData_of (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

lemma primrec_opRelListRep : Primrec₂ opRelListRep := by
  refine Primrec₂.mk ?_
  unfold opRelListRep
  have hg : Primrec (fun p : ℕ × List (List IntRep) => p.1) := Primrec.fst
  have hw : Primrec (fun p : ℕ × List (List IntRep) => p.2) := Primrec.snd
  have hlens : Primrec (fun p : ℕ × List (List IntRep) => p.2.map List.length) :=
    Primrec.list_map hw (Primrec.to₂ (Primrec.list_length.comp Primrec.snd))
  have hnOps : Primrec (fun p : ℕ × List (List IntRep) =>
      totalOpsData p.1 (p.2.map List.length)) :=
    primrec_totalOpsData.comp hg hlens
  have hid : Primrec (fun p : ℕ × List (List IntRep) =>
      (List.range (totalOpsData p.1 (p.2.map List.length))).map (fun u => (u, u, 0))) :=
    Primrec.list_map (Primrec.list_range.comp hnOps) (Primrec.to₂
      (Primrec.snd.pair (Primrec.snd.pair (Primrec.const 0))))
  have hinv : Primrec (fun p : ℕ × List (List IntRep) =>
      (List.range p.1).flatMap (fun s =>
        [(0, 1 + s, 1 + p.1 + s), (0, 1 + p.1 + s, 1 + s)])) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp hg) (Primrec₂.mk ?_)
    have hg' : Primrec (fun q : (ℕ × List (List IntRep)) × ℕ => q.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hs : Primrec (fun q : (ℕ × List (List IntRep)) × ℕ => q.2) := Primrec.snd
    have h1s := Primrec.nat_add.comp (Primrec.const 1) hs
    have h1gs := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) hg') hs
    have ht1 := (Primrec.const 0).pair (h1s.pair h1gs)
    have ht2 := (Primrec.const 0).pair (h1gs.pair h1s)
    exact Primrec.list_cons.comp ht1 (Primrec.list_cons.comp ht2 (Primrec.const []))
  have hstep : Primrec (fun p : ℕ × List (List IntRep) =>
      (List.range p.2.length).flatMap (fun r =>
        let w := p.2.getD r []
        let lens := p.2.map List.length
        (List.range w.length).map (fun k =>
          (suffixNameIdxData p.1 lens r k,
           letterNameIdxRep p.1 (w.getD k (false, 0)),
           suffixNameIdxData p.1 lens r (k + 1))))) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hw))
      (Primrec₂.mk ?_)
    have hw_r : Primrec (fun q : (ℕ × List (List IntRep)) × ℕ => q.1.2.getD q.2 []) :=
      (Primrec.list_getD ([] : List IntRep)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hw_r))
      (Primrec₂.mk ?_)
    have qg : Primrec (fun z : ((ℕ × List (List IntRep)) × ℕ) × ℕ => z.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have qws : Primrec (fun z : ((ℕ × List (List IntRep)) × ℕ) × ℕ => z.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have qlens : Primrec (fun z : ((ℕ × List (List IntRep)) × ℕ) × ℕ =>
        z.1.1.2.map List.length) :=
      Primrec.list_map qws (Primrec.to₂ (Primrec.list_length.comp Primrec.snd))
    have qr : Primrec (fun z : ((ℕ × List (List IntRep)) × ℕ) × ℕ => z.1.2) :=
      Primrec.snd.comp Primrec.fst
    have qk : Primrec (fun z : ((ℕ × List (List IntRep)) × ℕ) × ℕ => z.2) := Primrec.snd
    have qw : Primrec (fun z : ((ℕ × List (List IntRep)) × ℕ) × ℕ => z.1.1.2.getD z.1.2 []) :=
      (Primrec.list_getD ([] : List IntRep)).comp qws qr
    have qlet : Primrec (fun z : ((ℕ × List (List IntRep)) × ℕ) × ℕ =>
        (z.1.1.2.getD z.1.2 []).getD z.2 (false, 0)) :=
      (Primrec.list_getD (false, 0)).comp qw qk
    have hs1 := primrec_suffixNameIdxData.comp ((qg.pair qlens).pair (qr.pair qk))
    have hs2 := primrec_letterNameIdxRep.comp qg qlet
    have hs3 := primrec_suffixNameIdxData.comp
      ((qg.pair qlens).pair (qr.pair (Primrec.nat_add.comp qk (Primrec.const 1))))
    exact hs1.pair (hs2.pair hs3)
  exact Primrec.list_append.comp (Primrec.list_append.comp hid hinv) hstep

/-- Closed-form integer/rational parameters computed on `ℕ × RatRep` for `Primrec` compilation. -/
abbrev CompiledNums :=
  (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)

def cnSa (q lSig : ℕ) : ℕ :=
  sumRange lSig (fun ℓ => 64 * q * 2 ^ ℓ)

def cnK (mWords numPsiTerms : ℕ) : ℕ :=
  1 + mWords + 2 * sumRange numPsiTerms (fun idx => 2 ^ idx)

def cnGprod (lSig : ℕ) : ℕ :=
  ∏ ℓ ∈ Finset.range lSig, (1 + 2 ^ ℓ)

def cnZnum (q lSig : ℕ) : ℕ :=
  ∏ ℓ ∈ Finset.range lSig, (2 ^ (64 * q * 2 ^ ℓ) + q - 1)

def cnS0 (p : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ 14 * p.1 * p.2.1 + p.2.2.1 + p.2.2.2.1 * (2 * p.1 * p.2.1 + p.2.2.2.2 + 5) +
    4 * p.2.2.2.1 + 32

def cnH (p : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  p.1 * (2 * p.2.1 * p.2.2.1 + p.2.2.2.1 + p.2.2.2.2 + 5) + p.2.2.2.1

private lemma primrec_cnSa : Primrec₂ cnSa := by
  refine Primrec₂.mk ?_
  unfold cnSa
  have hfn : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hq : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun z : (ℕ × ℕ) × ℕ => z.2) := Primrec.snd
  exact primrec_sumRange hfn (Primrec.to₂ (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 64) hq) (primrec_nat_pow.comp (Primrec.const 2) hi)))

private lemma primrec_cnK : Primrec₂ cnK := by
  refine Primrec₂.mk ?_
  unfold cnK
  have hm : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hn : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hi : Primrec (fun z : (ℕ × ℕ) × ℕ => z.2) := Primrec.snd
  have hsum := primrec_sumRange hn (Primrec.to₂ (primrec_nat_pow.comp (Primrec.const 2) hi))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) hsum)

private lemma primrec_cnGprod : Primrec cnGprod := by
  unfold cnGprod
  have hi : Primrec (fun z : ℕ × ℕ => z.2) := Primrec.snd
  exact primrec_prodRange Primrec.id (Primrec.to₂ (Primrec.nat_add.comp (Primrec.const 1)
    (primrec_nat_pow.comp (Primrec.const 2) hi)))

private lemma primrec_cnZnum : Primrec₂ cnZnum := by
  refine Primrec₂.mk ?_
  unfold cnZnum
  have hl : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hq : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun z : (ℕ × ℕ) × ℕ => z.2) := Primrec.snd
  exact primrec_prodRange hl (Primrec.to₂ (Primrec.nat_sub.comp
    (Primrec.nat_add.comp (primrec_nat_pow.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 64) hq)
        (primrec_nat_pow.comp (Primrec.const 2) hi))) hq)
    (Primrec.const 1)))

private lemma primrec_cnS0 : Primrec cnS0 := by
  unfold cnS0
  have hq : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hB : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hc4 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hc0 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hp1 := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const (2 ^ 14)) hq) hB) hc4
  have hp2 := Primrec.nat_mul.comp hk (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hq) hB) hc0)
    (Primrec.const 5))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hp1 hp2)
    (Primrec.nat_mul.comp (Primrec.const 4) hk)) (Primrec.const 32)

private lemma primrec_cnH : Primrec cnH := by
  unfold cnH
  have hk : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hq : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hB : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs0 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hc0 : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have harg := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hq) hB) hs0) hc0)
    (Primrec.const 5)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp hk harg) hs0

def buildCompiledNums (dRep r0Rep : RatRep) (g : ℕ) (words : List (List IntRep))
    (rels : List (ℕ × ℕ × ℕ)) (_rtRep : RatRep) : CompiledNums :=
  let d' := effDRep dRep
  let r0' := effR0Rep r0Rep
  let mWords := words.length
  let lens := words.map List.length
  let nOps := totalOpsData g lens
  let numRels := rels.length
  let lSig := 3 * (nOps - 1) + 1
  let kPow := minPow2Exp (max 32 (2 * 9 ^ mWords))
  let q := 2 ^ kPow
  let Sa := cnSa q lSig
  let numPsiTerms := numRels + nOps + 3 * mWords
  let K := cnK mWords numPsiTerms
  let Gprod := cnGprod lSig
  let epsInv := 1000 * q * K * (lSig + 1) * Gprod
  let B := 100 * (Sa + K + 1)
  let T_tag := 2 ^ (16 * (B + 1))
  let oneMinusD := ratRepSub (false, 1, 1) d'
  let inv1mD := ratRepDiv (false, 1, 1) oneMinusD
  let kInv := ratRepCeil inv1mD + 1
  let ceil4r0 := ratRepCeil (ratRepMul (false, 4, 1) r0')
  let ceilR0 := ratRepCeil r0'
  let s0 := cnS0 (q, B, ceil4r0, kInv, ceilR0)
  let h := cnH (kInv, q, B, s0, ceilR0)
  let H_buf := h + s0
  let Z_num := cnZnum q lSig
  let N_buf := Z_num * (2 ^ H_buf - 1)
  let N0 := 2 ^ (1 + Sa + s0) - Z_num
  let M0 := q ^ (4 + lSig) * T_tag
  let M := M0 * N_buf
  let P0_nat := B + lSig * kPow + h - 1
  ((g, mWords, nOps, lSig),
   (kPow, q, Sa, K),
   (epsInv, B, T_tag, s0),
   (h, H_buf, N_buf, N0),
   (M0, M, P0_nat, numRels))

lemma primrec_buildCompiledNums (dRep r0Rep : RatRep) :
    Primrec (fun t : (ℕ × List (List IntRep) × List (ℕ × ℕ × ℕ)) × RatRep =>
      buildCompiledNums dRep r0Rep t.1.1 t.1.2.1 t.1.2.2 t.2) := by
  have hg : Primrec (fun t : (ℕ × List (List IntRep) × List (ℕ × ℕ × ℕ)) × RatRep => t.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hw : Primrec (fun t : (ℕ × List (List IntRep) × List (ℕ × ℕ × ℕ)) × RatRep => t.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hrels : Primrec (fun t : (ℕ × List (List IntRep) × List (ℕ × ℕ × ℕ)) × RatRep =>
      t.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hm := Primrec.list_length.comp hw
  have hlens := Primrec.list_map hw (Primrec.to₂ (Primrec.list_length.comp Primrec.snd))
  have hnOps := primrec_totalOpsData.comp hg hlens
  have hnumRels := Primrec.list_length.comp hrels
  have hlSig := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3)
    (Primrec.nat_sub.comp hnOps (Primrec.const 1))) (Primrec.const 1)
  have h9m := Primrec.nat_mul.comp (Primrec.const 2) (primrec_nat_pow.comp (Primrec.const 9) hm)
  have hmax32 := Primrec.ite (Primrec.nat_le.comp (Primrec.const 32) h9m)
    h9m (Primrec.const 32)
  have hkPow := primrec_minPow2Exp.comp hmax32
  have hq := primrec_nat_pow.comp (Primrec.const 2) hkPow
  have hSa := primrec_cnSa.comp hq hlSig
  have hnumPsi := Primrec.nat_add.comp (Primrec.nat_add.comp hnumRels hnOps)
    (Primrec.nat_mul.comp (Primrec.const 3) hm)
  have hK := primrec_cnK.comp hm hnumPsi
  have hGprod := primrec_cnGprod.comp hlSig
  have hepsInv := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 1000) hq) hK)
    (Primrec.nat_add.comp hlSig (Primrec.const 1))) hGprod
  have hB := Primrec.nat_mul.comp (Primrec.const 100)
    (Primrec.nat_add.comp (Primrec.nat_add.comp hSa hK) (Primrec.const 1))
  have hT_tag := primrec_nat_pow.comp (Primrec.const 2)
    (Primrec.nat_mul.comp (Primrec.const 16) (Primrec.nat_add.comp hB (Primrec.const 1)))
  let c1mD := ratRepSub (false, 1, 1) (effDRep dRep)
  let kInvC := ratRepCeil (ratRepDiv (false, 1, 1) c1mD) + 1
  let c4r0 := ratRepCeil (ratRepMul (false, 4, 1) (effR0Rep r0Rep))
  let cR0 := ratRepCeil (effR0Rep r0Rep)
  have hs0 := primrec_cnS0.comp (hq.pair (hB.pair ((Primrec.const c4r0).pair
    ((Primrec.const kInvC).pair (Primrec.const cR0)))))
  have hh := primrec_cnH.comp ((Primrec.const kInvC).pair (hq.pair (hB.pair
    (hs0.pair (Primrec.const cR0)))))
  have hH_buf := Primrec.nat_add.comp hh hs0
  have hZ_num := primrec_cnZnum.comp hq hlSig
  have hN_buf := Primrec.nat_mul.comp hZ_num
    (Primrec.nat_sub.comp (primrec_nat_pow.comp (Primrec.const 2) hH_buf) (Primrec.const 1))
  have hN0 := Primrec.nat_sub.comp
    (primrec_nat_pow.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1) hSa) hs0))
    hZ_num
  have hM0 := Primrec.nat_mul.comp
    (primrec_nat_pow.comp hq (Primrec.nat_add.comp (Primrec.const 4) hlSig)) hT_tag
  have hM := Primrec.nat_mul.comp hM0 hN_buf
  have hP0_nat := Primrec.nat_sub.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hB (Primrec.nat_mul.comp hlSig hkPow)) hh)
    (Primrec.const 1)
  exact (Primrec.pair (hg.pair (hm.pair (hnOps.pair hlSig)))
    (Primrec.pair (hkPow.pair (hq.pair (hSa.pair hK)))
      (Primrec.pair (hepsInv.pair (hB.pair (hT_tag.pair hs0)))
        (Primrec.pair (hh.pair (hH_buf.pair (hN_buf.pair hN0)))
          (hM0.pair (hM.pair (hP0_nat.pair hnumRels))))))).of_eq (fun t => by
    dsimp [buildCompiledNums, c1mD, kInvC, c4r0, cR0]
    rfl)


def cn_g (c : CompiledNums) : ℕ := c.1.1
def cn_mWords (c : CompiledNums) : ℕ := c.1.2.1
def cn_nOps (c : CompiledNums) : ℕ := c.1.2.2.1
def cn_lSig (c : CompiledNums) : ℕ := c.1.2.2.2
def cn_kPow (c : CompiledNums) : ℕ := c.2.1.1
def cn_q (c : CompiledNums) : ℕ := c.2.1.2.1
def cn_Sa (c : CompiledNums) : ℕ := c.2.1.2.2.1
def cn_K (c : CompiledNums) : ℕ := c.2.1.2.2.2
def cn_epsInv (c : CompiledNums) : ℕ := c.2.2.1.1
def cn_B (c : CompiledNums) : ℕ := c.2.2.1.2.1
def cn_T_tag (c : CompiledNums) : ℕ := c.2.2.1.2.2.1
def cn_s0 (c : CompiledNums) : ℕ := c.2.2.1.2.2.2
def cn_h (c : CompiledNums) : ℕ := c.2.2.2.1.1
def cn_H_buf (c : CompiledNums) : ℕ := c.2.2.2.1.2.1
def cn_N_buf (c : CompiledNums) : ℕ := c.2.2.2.1.2.2.1
def cn_N0 (c : CompiledNums) : ℕ := c.2.2.2.1.2.2.2
def cn_M0 (c : CompiledNums) : ℕ := c.2.2.2.2.1
def cn_M (c : CompiledNums) : ℕ := c.2.2.2.2.2.1
def cn_P0_nat (c : CompiledNums) : ℕ := c.2.2.2.2.2.2.1
def cn_numRels (c : CompiledNums) : ℕ := c.2.2.2.2.2.2.2

lemma buildCompiledNums_eq_params (T : PermTest) (D r0 rt : ℚ) :
    let P := compilerParamsOf T D r0 rt
    let c := buildCompiledNums (ratToRatRep D) (ratToRatRep r0) T.numGens
      (T.words.map (List.map intToIntRep)) (opRelList T) (ratToRatRep rt)
    cn_mWords c = P.mWords ∧ cn_nOps c = P.nOps ∧ cn_lSig c = P.lSig ∧
    cn_kPow c = P.kPow ∧ cn_q c = P.q ∧ cn_Sa c = P.Sa ∧ cn_K c = P.K ∧
    cn_epsInv c = P.epsInv ∧ cn_B c = P.B ∧ cn_T_tag c = P.T_tag ∧
    cn_s0 c = P.s0 ∧ cn_h c = P.h ∧ cn_H_buf c = P.H_buf ∧
    cn_N_buf c = P.N_buf ∧ cn_N0 c = P.N0 ∧ cn_M0 c = P.M0 ∧
    cn_M c = P.M ∧ cn_P0_nat c = P.P0_nat := by
  intro P c
  have hd_eq : ratRepToRat (effDRep (ratToRatRep D)) = P.D := by
    rw [ratRepToRat_effDRep, ratRepToRat_ratToRatRep]; rfl
  have hr0_eq : ratRepToRat (effR0Rep (ratToRatRep r0)) = P.r0 := by
    rw [ratRepToRat_effR0Rep, ratRepToRat_ratToRatRep]; rfl
  have hkInv_eq : ratRepCeil (ratRepDiv (false, 1, 1) (ratRepSub (false, 1, 1)
      (effDRep (ratToRatRep D)))) + 1 = P.kInv := by
    have h1mD_pos : 0 < 1 - P.D := sub_pos.mpr P.hD.2
    have hinv_pos : 0 < (1 - P.D)⁻¹ := inv_pos.mpr h1mD_pos
    have hval : ratRepToRat (ratRepDiv (false, 1, 1) (ratRepSub (false, 1, 1)
        (effDRep (ratToRatRep D)))) = (1 - P.D)⁻¹ := by
      rw [ratRepToRat_div, ratRepToRat_sub, hd_eq]
      simp [ratRepToRat, one_div]
    have hcan : ratRepCanonical (ratRepDiv (false, 1, 1) (ratRepSub (false, 1, 1)
        (effDRep (ratToRatRep D)))) = true := by
      unfold ratRepDiv
      split_ifs
      · rfl
      · exact ratRepCanonical_normRatRep _ _ _
    have hrep : ratRepDiv (false, 1, 1) (ratRepSub (false, 1, 1) (effDRep (ratToRatRep D))) =
        ratToRatRep (1 - P.D)⁻¹ := by
      have he1 := encodeRat_ratRepToRat_of_canonical hcan
      rw [hval, encodeRat_eq_encodeRatRep] at he1
      have hdec := congrArg decodeRatRep he1
      have hdc := decodeRatRep_encodeRatRep_of_canonical hcan
      have hdc2 : decodeRatRep (encodeRatRep (ratToRatRep (1 - P.D)⁻¹)) =
          some (ratToRatRep (1 - P.D)⁻¹) := by
        simpa [encodeRat_eq_encodeRatRep] using decodeRatRep_encodeRat (1 - P.D)⁻¹
      rw [hdc, hdc2] at hdec
      exact Option.some.inj hdec.symm
    rw [hrep, ratRepCeil_eq_natCeil hinv_pos]
    rfl
  have hc4_eq : ratRepCeil (ratRepMul (false, 4, 1) (effR0Rep (ratToRatRep r0))) =
      Nat.ceil (4 * P.r0) := by
    have hval : ratRepToRat (ratRepMul (false, 4, 1) (effR0Rep (ratToRatRep r0))) = 4 * P.r0 := by
      rw [ratRepToRat_mul, hr0_eq]
      simp [ratRepToRat]
    have hcan : ratRepCanonical (ratRepMul (false, 4, 1) (effR0Rep (ratToRatRep r0))) = true := by
      unfold ratRepMul
      exact ratRepCanonical_normRatRep _ _ _
    have hrep : ratRepMul (false, 4, 1) (effR0Rep (ratToRatRep r0)) = ratToRatRep (4 * P.r0) := by
      have he1 := encodeRat_ratRepToRat_of_canonical hcan
      rw [hval, encodeRat_eq_encodeRatRep] at he1
      have hdec := congrArg decodeRatRep he1
      have hdc := decodeRatRep_encodeRatRep_of_canonical hcan
      have hdc2 : decodeRatRep (encodeRatRep (ratToRatRep (4 * P.r0))) =
          some (ratToRatRep (4 * P.r0)) := by
        simpa [encodeRat_eq_encodeRatRep] using decodeRatRep_encodeRat (4 * P.r0)
      rw [hdc, hdc2] at hdec
      exact Option.some.inj hdec.symm
    rw [hrep, ratRepCeil_eq_natCeil (by linarith [P.hr0])]
  have hc0_eq : ratRepCeil (effR0Rep (ratToRatRep r0)) = Nat.ceil P.r0 := by
    have hcan : ratRepCanonical (effR0Rep (ratToRatRep r0)) = true := by
      unfold effR0Rep
      split_ifs
      · exact ratRepCanonical_normRatRep _ _ _
      · rfl
    have hrep : effR0Rep (ratToRatRep r0) = ratToRatRep P.r0 := by
      have he1 := encodeRat_ratRepToRat_of_canonical hcan
      rw [hr0_eq, encodeRat_eq_encodeRatRep] at he1
      have hdec := congrArg decodeRatRep he1
      have hdc := decodeRatRep_encodeRatRep_of_canonical hcan
      have hdc2 : decodeRatRep (encodeRatRep (ratToRatRep P.r0)) = some (ratToRatRep P.r0) := by
        simpa [encodeRat_eq_encodeRatRep] using decodeRatRep_encodeRat P.r0
      rw [hdc, hdc2] at hdec
      exact Option.some.inj hdec.symm
    rw [hrep, ratRepCeil_eq_natCeil P.hr0]
  have hm_eq : (T.words.map (List.map intToIntRep)).length = T.words.length := by simp
  have hlen_eq : (T.words.map (List.map intToIntRep)).map List.length =
      T.words.map List.length := by
    simp [List.map_map, Function.comp_apply]
  have hnOps_eq : totalOpsData T.numGens
      ((T.words.map (List.map intToIntRep)).map List.length) = P.nOps := by
    change totalOpsData T.numGens _ = totalOps T
    unfold totalOps
    rw [hlen_eq]
  have hSa_eq : ∀ q0 l0, sumRange l0 (fun ℓ => 64 * q0 * 2 ^ ℓ) =
      ∑ ℓ ∈ Finset.range l0, 64 * q0 * 2 ^ ℓ := by
    intro q0 l0
    unfold sumRange
    induction l0 with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
      simp
  have hsum2_eq : ∀ n0, sumRange n0 (fun idx => 2 ^ idx) = ∑ idx ∈ Finset.range n0, 2 ^ idx := by
    intro n0
    unfold sumRange
    induction n0 with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
      simp
  have hmW : cn_mWords c = P.mWords := hm_eq
  have hnO : cn_nOps c = P.nOps := hnOps_eq
  have hlS : cn_lSig c = P.lSig := by
    change 3 * (cn_nOps c - 1) + 1 = P.lSig
    rw [hnO]; rfl
  have hkP : cn_kPow c = P.kPow := by
    change minPow2Exp (max 32 (2 * 9 ^ cn_mWords c)) = P.kPow
    rw [hmW]; rfl
  have hq_e : cn_q c = P.q := by
    change 2 ^ cn_kPow c = P.q
    rw [hkP]; rfl
  have hSa_e : cn_Sa c = P.Sa := by
    change sumRange (cn_lSig c) (fun ℓ => 64 * cn_q c * 2 ^ ℓ) = P.Sa
    rw [hq_e, hlS, hSa_eq]; rfl
  have hK_e : cn_K c = P.K := by
    change 1 + cn_mWords c +
        2 * sumRange ((opRelList T).length + cn_nOps c + 3 * cn_mWords c) (fun idx => 2 ^ idx) =
      P.K
    rw [hmW, hnO, hsum2_eq]; rfl
  have heps_e : cn_epsInv c = P.epsInv := by
    change 1000 * cn_q c * cn_K c * (cn_lSig c + 1) * cnGprod (cn_lSig c) = P.epsInv
    rw [hq_e, hK_e, hlS]; rfl
  have hB_e : cn_B c = P.B := by
    change 100 * (cn_Sa c + cn_K c + 1) = P.B
    rw [hSa_e, hK_e]; rfl
  have hT_e : cn_T_tag c = P.T_tag := by
    change 2 ^ (16 * (cn_B c + 1)) = P.T_tag
    rw [hB_e]; rfl
  have hs0_e : cn_s0 c = P.s0 := by
    change cnS0 (cn_q c, cn_B c, ratRepCeil (ratRepMul (false, 4, 1) (effR0Rep (ratToRatRep r0))),
      ratRepCeil (ratRepDiv (false, 1, 1) (ratRepSub (false, 1, 1) (effDRep (ratToRatRep D)))) + 1,
      ratRepCeil (effR0Rep (ratToRatRep r0))) = P.s0
    rw [hq_e, hB_e, hc4_eq, hkInv_eq, hc0_eq]; rfl
  have hh_e : cn_h c = P.h := by
    change cnH (ratRepCeil (ratRepDiv (false, 1, 1)
        (ratRepSub (false, 1, 1) (effDRep (ratToRatRep D)))) + 1,
      cn_q c, cn_B c, cn_s0 c, ratRepCeil (effR0Rep (ratToRatRep r0))) = P.h
    rw [hkInv_eq, hq_e, hB_e, hs0_e, hc0_eq]; rfl
  have hH_e : cn_H_buf c = P.H_buf := by
    change cn_h c + cn_s0 c = P.H_buf
    rw [hh_e, hs0_e]; rfl
  have hZ_e : cnZnum (cn_q c) (cn_lSig c) = P.Z_num := by
    rw [hq_e, hlS]; rfl
  have hN_e : cn_N_buf c = P.N_buf := by
    change cnZnum (cn_q c) (cn_lSig c) * (2 ^ cn_H_buf c - 1) = P.N_buf
    rw [hZ_e, hH_e]; rfl
  have hN0_e : cn_N0 c = P.N0 := by
    change 2 ^ (1 + cn_Sa c + cn_s0 c) - cnZnum (cn_q c) (cn_lSig c) = P.N0
    rw [hSa_e, hs0_e, hZ_e]; rfl
  have hM0_e : cn_M0 c = P.M0 := by
    change cn_q c ^ (4 + cn_lSig c) * cn_T_tag c = P.M0
    rw [hq_e, hlS, hT_e]; rfl
  have hM_e : cn_M c = P.M := by
    change cn_M0 c * cn_N_buf c = P.M
    rw [hM0_e, hN_e]; rfl
  have hP0_e : cn_P0_nat c = P.P0_nat := by
    change cn_B c + cn_lSig c * cn_kPow c + cn_h c - 1 = P.P0_nat
    rw [hB_e, hlS, hkP, hh_e]; rfl
  exact ⟨hmW, hnO, hlS, hkP, hq_e, hSa_e, hK_e, heps_e, hB_e,
    hT_e, hs0_e, hh_e, hH_e, hN_e, hN0_e, hM0_e, hM_e, hP0_e⟩

abbrev CtxData :=
  (CompiledNums × List (List IntRep) × List Bool × List (ℕ × ℕ × ℕ)) ×
    (RatRep × RatRep × RatRep)

def makeCtx (dRep r0Rep : RatRep) (xCode : ℕ) (rtRep : RatRep) : CtxData :=
  let p1 := Nat.unpair xCode
  let p2 := Nat.unpair p1.2
  let words := decodeWordsRep p2.1
  let tt := decodeTTRep p2.2
  let rels := opRelListRep p1.1 words
  let cn := buildCompiledNums dRep r0Rep p1.1 words rels rtRep
  let epsRep : RatRep := (false, 1, cn_epsInv cn)
  let P0Rep : RatRep := (false, cn_P0_nat cn, 1)
  let denomRep := ratRepDiv (ratRepSub P0Rep (effRtRep r0Rep rtRep)) (effDRep dRep)
  ((cn, words, tt, rels), (epsRep, denomRep, P0Rep))

lemma primrec_cn_g : Primrec cn_g := Primrec.fst.comp Primrec.fst
lemma primrec_cn_mWords : Primrec cn_mWords := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
lemma primrec_cn_nOps : Primrec cn_nOps :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
lemma primrec_cn_lSig : Primrec cn_lSig :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
lemma primrec_cn_kPow : Primrec cn_kPow := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
lemma primrec_cn_q : Primrec cn_q :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
lemma primrec_cn_Sa : Primrec cn_Sa :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
lemma primrec_cn_K : Primrec cn_K :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
lemma primrec_cn_epsInv : Primrec cn_epsInv :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
lemma primrec_cn_B : Primrec cn_B :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
lemma primrec_cn_T_tag : Primrec cn_T_tag :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
lemma primrec_cn_s0 : Primrec cn_s0 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
lemma primrec_cn_h : Primrec cn_h :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
lemma primrec_cn_H_buf : Primrec cn_H_buf :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
lemma primrec_cn_N_buf : Primrec cn_N_buf :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
lemma primrec_cn_N0 : Primrec cn_N0 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
lemma primrec_cn_M0 : Primrec cn_M0 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
lemma primrec_cn_M : Primrec cn_M :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
lemma primrec_cn_P0_nat : Primrec cn_P0_nat :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
lemma primrec_cn_numRels : Primrec cn_numRels :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

lemma primrec_makeCtx (dRep r0Rep : RatRep) :
    Primrec (fun p : ℕ × RatRep => makeCtx dRep r0Rep p.1 p.2) := by
  unfold makeCtx
  have px : Primrec (fun p : ℕ × RatRep => p.1) := Primrec.fst
  have prt : Primrec (fun p : ℕ × RatRep => p.2) := Primrec.snd
  have hp1 := Primrec.fst.comp (Primrec.unpair.comp px)
  have hp2 := Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp px))
  have hwords := primrec_decodeWordsRep.comp (Primrec.fst.comp hp2)
  have htt := primrec_decodeTTRep.comp (Primrec.snd.comp hp2)
  have hrels := primrec_opRelListRep.comp hp1 hwords
  have hcn := (primrec_buildCompiledNums dRep r0Rep).comp
    ((hp1.pair (hwords.pair hrels)).pair prt)
  have heps := (Primrec.const false).pair ((Primrec.const 1).pair (primrec_cn_epsInv.comp hcn))
  have hP0 := (Primrec.const false).pair ((primrec_cn_P0_nat.comp hcn).pair (Primrec.const 1))
  have hden := primrec_ratRepDiv.comp
    (primrec_ratRepSub.comp hP0 (primrec_effRtRep.comp (Primrec.const r0Rep) prt))
    (Primrec.const (effDRep dRep))
  exact (hcn.pair (hwords.pair (htt.pair hrels))).pair (heps.pair (hden.pair hP0))

def ctx_cn (c : CtxData) : CompiledNums := c.1.1
def ctx_words (c : CtxData) : List (List IntRep) := c.1.2.1
def ctx_tt (c : CtxData) : List Bool := c.1.2.2.1
def ctx_rels (c : CtxData) : List (ℕ × ℕ × ℕ) := c.1.2.2.2
def ctx_eps (c : CtxData) : RatRep := c.2.1
def ctx_denom (c : CtxData) : RatRep := c.2.2.1
def ctx_P0 (c : CtxData) : RatRep := c.2.2.2

lemma primrec_ctx_cn : Primrec ctx_cn := Primrec.fst.comp Primrec.fst
lemma primrec_ctx_words : Primrec ctx_words := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
lemma primrec_ctx_tt : Primrec ctx_tt :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
lemma primrec_ctx_rels : Primrec ctx_rels :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
lemma primrec_ctx_eps : Primrec ctx_eps := Primrec.fst.comp Primrec.snd
lemma primrec_ctx_denom : Primrec ctx_denom := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
lemma primrec_ctx_P0 : Primrec ctx_P0 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

/-- Maximum over `[0, n)` of a `ℕ`-valued function via `List.foldr`. -/
def maxRange (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range n).foldr (fun i acc => max (f i) acc) 0

lemma primrec_maxRange {α : Type*} [Primcodable α] {fn : α → ℕ} {f : α → ℕ → ℕ}
    (hfn : Primrec fn) (hf : Primrec₂ f) :
    Primrec (fun a => maxRange (fn a) (f a)) := by
  unfold maxRange
  have hstep : Primrec₂ (fun (a : α) (p : ℕ × ℕ) => max (f a p.1) p.2) := by
    refine Primrec₂.mk ?_
    have pa : Primrec (fun p : α × ℕ × ℕ => p.1) := Primrec.fst
    have pi : Primrec (fun p : α × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hv := hf.comp pa pi
    have hacc : Primrec (fun p : α × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    exact (Primrec.ite (Primrec.nat_le.comp hv hacc) hacc hv).of_eq (fun _ => by
      simp only [Nat.max_def])
  exact Primrec.list_foldr (Primrec.list_range.comp hfn)
    (Primrec.const 0 : Primrec (fun _ : α => 0)) hstep

lemma maxRange_eq_finSup {n : ℕ} (f : ℕ → ℕ) :
    maxRange n f = Finset.univ.sup (fun i : Fin n => f i.1) := by
  unfold maxRange
  have hgen : ∀ (L : List ℕ), L.foldr (fun i acc => max (f i) acc) 0 =
      L.toFinset.sup f := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldr_cons, List.toFinset_cons, Finset.sup_insert, ih]
  rw [hgen]
  apply le_antisymm
  · refine Finset.sup_le (fun i hi => ?_)
    have hi_lt : i < n := List.mem_range.mp (List.mem_toFinset.mp hi)
    exact Finset.le_sup (f := fun j : Fin n => f j.1) (Finset.mem_univ ⟨i, hi_lt⟩)
  · refine Finset.sup_le (fun i _ => ?_)
    exact Finset.le_sup (f := f) (List.mem_toFinset.mpr (List.mem_range.mpr i.2))

private lemma primrec_digitAt_of {α : Type*} [Primcodable α] {fb fx fi : α → ℕ}
    (hb : Primrec fb) (hx : Primrec fx) (hi : Primrec fi) :
    Primrec (fun a => digitAt (fb a) (fx a) (fi a)) := by
  unfold digitAt
  exact Primrec.nat_mod.comp (Primrec.nat_div.comp hx (primrec_nat_pow.comp hb hi)) hb

def mainRawNat (c : CtxData) (mIdx r : ℕ) : ℕ :=
  let q := cn_q (ctx_cn c)
  let l := cn_lSig (ctx_cn c)
  digitAt q (mIdx % q ^ (4 + l)) r

def mainSigNat (c : CtxData) (mIdx ℓ : ℕ) : ℕ :=
  let q := cn_q (ctx_cn c)
  let l := cn_lSig (ctx_cn c)
  digitAt q (mIdx % q ^ (4 + l)) (4 + ℓ)

def mainTagNat (c : CtxData) (mIdx : ℕ) : ℕ :=
  let q := cn_q (ctx_cn c)
  let l := cn_lSig (ctx_cn c)
  (mIdx / q ^ (4 + l)) % cn_T_tag (ctx_cn c)

lemma primrec_mainRawNat_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fm fr : α → ℕ}
    (hfc : Primrec fc) (hfm : Primrec fm) (hfr : Primrec fr) :
    Primrec (fun a => mainRawNat (fc a) (fm a) (fr a)) := by
  unfold mainRawNat
  have hq := primrec_cn_q.comp (primrec_ctx_cn.comp hfc)
  have hl := primrec_cn_lSig.comp (primrec_ctx_cn.comp hfc)
  have hpow := primrec_nat_pow.comp hq
    (Primrec.nat_add.comp (Primrec.const 4 : Primrec (fun _ : α => 4)) hl)
  have hmod := Primrec.nat_mod.comp hfm hpow
  exact primrec_digitAt_of hq hmod hfr

lemma primrec_mainRawNat :
    Primrec (fun p : CtxData × ℕ × ℕ => mainRawNat p.1 p.2.1 p.2.2) :=
  primrec_mainRawNat_of Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

lemma primrec_mainSigNat_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fm fl : α → ℕ}
    (hfc : Primrec fc) (hfm : Primrec fm) (hfl : Primrec fl) :
    Primrec (fun a => mainSigNat (fc a) (fm a) (fl a)) := by
  unfold mainSigNat
  have hq := primrec_cn_q.comp (primrec_ctx_cn.comp hfc)
  have hl := primrec_cn_lSig.comp (primrec_ctx_cn.comp hfc)
  have hpow := primrec_nat_pow.comp hq
    (Primrec.nat_add.comp (Primrec.const 4 : Primrec (fun _ : α => 4)) hl)
  have hmod := Primrec.nat_mod.comp hfm hpow
  exact primrec_digitAt_of hq hmod
    (Primrec.nat_add.comp (Primrec.const 4 : Primrec (fun _ : α => 4)) hfl)

lemma primrec_mainSigNat :
    Primrec (fun p : CtxData × ℕ × ℕ => mainSigNat p.1 p.2.1 p.2.2) :=
  primrec_mainSigNat_of Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

lemma primrec_mainTagNat_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fm : α → ℕ} (hfc : Primrec fc) (hfm : Primrec fm) :
    Primrec (fun a => mainTagNat (fc a) (fm a)) := by
  unfold mainTagNat
  have hq := primrec_cn_q.comp (primrec_ctx_cn.comp hfc)
  have hl := primrec_cn_lSig.comp (primrec_ctx_cn.comp hfc)
  have hT := primrec_cn_T_tag.comp (primrec_ctx_cn.comp hfc)
  have hpow := primrec_nat_pow.comp hq
    (Primrec.nat_add.comp (Primrec.const 4 : Primrec (fun _ : α => 4)) hl)
  exact Primrec.nat_mod.comp (Primrec.nat_div.comp hfm hpow) hT

lemma primrec_mainTagNat : Primrec (fun p : CtxData × ℕ => mainTagNat p.1 p.2) :=
  primrec_mainTagNat_of Primrec.fst Primrec.snd

/-- Generic empirical statistics on a function `f : ℕ → ℕ` over `[0, q)`. -/
def empCountNat (q : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  sumRange q (fun t => if f t = x then 1 else 0)

def dU_empRepFn (q : ℕ) (f : ℕ → ℕ) : RatRep :=
  let sumAbs := sumRange q (fun x =>
    let cnt := empCountNat q f x
    if cnt ≤ 1 then 1 - cnt else cnt - 1)
  ratRepDiv (false, sumAbs, 1) (false, 2 * q, 1)

def V_empRepFn (q : ℕ) (f : ℕ → ℕ) : RatRep :=
  let maxC := maxRange q (empCountNat q f)
  let b1 := ratRepSub (false, 1, 1) (ratRepDiv (false, maxC, 1) (false, q, 1))
  let b2 := ratRepSub (dU_empRepFn q f) (ratRepDiv (false, 1, 1) (false, q, 1))
  ratRepMin b1 b2

def F_empRepFn (q : ℕ) (f : ℕ → ℕ) : RatRep :=
  let val := ratRepSub (false, 2, 1) (ratRepMul (false, 4, 1) (dU_empRepFn q f))
  ratRepMin (false, 1, 1) (ratRepMax (false, 0, 1) val)

def isNearPrototypeNat (q : ℕ) (f : ℕ → ℕ) : Bool :=
  let maxC := maxRange q (empCountNat q f)
  decide (q - 1 ≤ maxC) || ratRepLe (dU_empRepFn q f) (ratRepDiv (false, 1, 1) (false, q, 1))

lemma empCountNat_eq {q : ℕ} (vals : Fin q → Fin q) (f : ℕ → ℕ)
    (hf : ∀ t : Fin q, f t.1 = (vals t).1) (x : Fin q) :
    empCountNat q f x.1 = empiricalCounts q vals x := by
  unfold empCountNat
  have hsum_rng : ∀ (n : ℕ) (g : ℕ → ℕ),
      sumRange n g = ∑ i ∈ Finset.range n, g i := by
    intro n g
    unfold sumRange
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
      simp
  have hsum : sumRange q (fun t => if f t = x.1 then 1 else 0) =
      ∑ t : Fin q, (if vals t = x then 1 else 0) := by
    rw [hsum_rng, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hf t]
    by_cases heq : vals t = x
    · simp [heq]
    · have hne : (vals t).1 ≠ x.1 := fun h => heq (Fin.ext h)
      simp [heq, hne]
  unfold empiricalCounts
  rw [Finset.card_filter]
  exact hsum

lemma dU_empRepFn_eq {q : ℕ} (_hq : 0 < q) (vals : Fin q → Fin q) (f : ℕ → ℕ)
    (hf : ∀ t : Fin q, f t.1 = (vals t).1) :
    ratRepToRat (dU_empRepFn q f) = dU_empQ q vals := by
  unfold dU_empRepFn dU_empQ
  rw [ratRepToRat_div]
  have hq0 : (ratRepToRat (false, 2 * q, 1)) = 2 * (q : ℚ) := by
    simp [ratRepToRat, Nat.cast_mul]
  have hsum_eq :
      (sumRange q (fun x =>
        let cnt := empCountNat q f x
        if cnt ≤ 1 then 1 - cnt else cnt - 1)) =
      ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) := by
    have h1 : ∀ (n : ℕ) (g : ℕ → ℕ),
        sumRange n g = ∑ i ∈ Finset.range n, g i := by
      intro n g
      unfold sumRange
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
    rw [h1, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [empCountNat_eq vals f hf x]
    by_cases hle : empiricalCounts q vals x ≤ 1
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte]; omega
  rw [hsum_eq, hq0]
  simp [ratRepToRat]

lemma V_empRepFn_eq {q : ℕ} (hq : 0 < q) (vals : Fin q → Fin q) (f : ℕ → ℕ)
    (hf : ∀ t : Fin q, f t.1 = (vals t).1) :
    ratRepToRat (V_empRepFn q f) = V_empQ q vals := by
  unfold V_empRepFn V_empQ
  rw [ratRepToRat_min, ratRepToRat_sub, ratRepToRat_sub, ratRepToRat_div, ratRepToRat_div,
    dU_empRepFn_eq hq vals f hf]
  have hmax : maxRange q (empCountNat q f) = Finset.univ.sup (empiricalCounts q vals) := by
    rw [maxRange_eq_finSup]
    refine Finset.sup_congr rfl (fun x _ => empCountNat_eq vals f hf x)
  rw [hmax]
  simp [ratRepToRat]

lemma F_empRepFn_eq {q : ℕ} (hq : 0 < q) (vals : Fin q → Fin q) (f : ℕ → ℕ)
    (hf : ∀ t : Fin q, f t.1 = (vals t).1) :
    ratRepToRat (F_empRepFn q f) = F_empQ q vals := by
  unfold F_empRepFn F_empQ
  rw [ratRepToRat_min, ratRepToRat_max, ratRepToRat_sub, ratRepToRat_mul,
    dU_empRepFn_eq hq vals f hf]
  simp [ratRepToRat]

lemma isNearPrototypeNat_eq {q : ℕ} (hq : 0 < q) (vals : Fin q → Fin q) (f : ℕ → ℕ)
    (hf : ∀ t : Fin q, f t.1 = (vals t).1) :
    isNearPrototypeNat q f = isNearPrototypeQ q vals := by
  unfold isNearPrototypeNat isNearPrototypeQ
  have hmax : maxRange q (empCountNat q f) = Finset.univ.sup (empiricalCounts q vals) := by
    rw [maxRange_eq_finSup]
    refine Finset.sup_congr rfl (fun x _ => empCountNat_eq vals f hf x)
  dsimp only
  rw [hmax]
  congr 1
  rw [Bool.eq_iff_iff, ratRepLe_iff, ratRepToRat_div, dU_empRepFn_eq hq vals f hf]
  simp [ratRepToRat]

lemma primrec_empCountNat {α : Type*} [Primcodable α] {qf : α → ℕ} {ff : α → ℕ → ℕ}
    {xf : α → ℕ} (hq : Primrec qf) (hf : Primrec₂ ff) (hx : Primrec xf) :
    Primrec (fun a => empCountNat (qf a) (ff a) (xf a)) := by
  unfold empCountNat
  refine primrec_sumRange hq (Primrec₂.mk ?_)
  have hval := hf.comp Primrec.fst Primrec.snd
  exact Primrec.ite (Primrec.eq.comp hval (hx.comp Primrec.fst))
    (Primrec.const 1) (Primrec.const 0)

lemma primrec_dU_empRepFn {α : Type*} [Primcodable α] {qf : α → ℕ} {ff : α → ℕ → ℕ}
    (hq : Primrec qf) (hf : Primrec₂ ff) :
    Primrec (fun a => dU_empRepFn (qf a) (ff a)) := by
  unfold dU_empRepFn
  have hsum : Primrec (fun a => sumRange (qf a) (fun x =>
      let cnt := empCountNat (qf a) (ff a) x
      if cnt ≤ 1 then 1 - cnt else cnt - 1)) := by
    have hff' : Primrec₂ (fun (p : α × ℕ) (t : ℕ) => ff p.1 t) :=
      Primrec₂.mk (hf.comp (Primrec.fst.comp (Primrec.fst :
        Primrec (fun z : (α × ℕ) × ℕ => z.1))) Primrec.snd)
    refine primrec_sumRange hq (Primrec₂.mk ?_)
    have hcnt : Primrec (fun p : α × ℕ => empCountNat (qf p.1) (ff p.1) p.2) :=
      primrec_empCountNat (hq.comp (Primrec.fst : Primrec (fun p : α × ℕ => p.1)))
        hff' Primrec.snd
    exact Primrec.ite (Primrec.nat_le.comp hcnt (Primrec.const 1))
      (Primrec.nat_sub.comp (Primrec.const 1) hcnt)
      (Primrec.nat_sub.comp hcnt (Primrec.const 1))
  exact primrec_ratRepDiv.comp ((Primrec.const false).pair (hsum.pair (Primrec.const 1)))
    ((Primrec.const false).pair ((Primrec.nat_mul.comp (Primrec.const 2) hq).pair
      (Primrec.const 1)))

lemma primrec_V_empRepFn {α : Type*} [Primcodable α] {qf : α → ℕ} {ff : α → ℕ → ℕ}
    (hq : Primrec qf) (hf : Primrec₂ ff) :
    Primrec (fun a => V_empRepFn (qf a) (ff a)) := by
  unfold V_empRepFn
  have hff' : Primrec₂ (fun (p : α × ℕ) (t : ℕ) => ff p.1 t) :=
    Primrec₂.mk (hf.comp (Primrec.fst.comp (Primrec.fst :
      Primrec (fun z : (α × ℕ) × ℕ => z.1))) Primrec.snd)
  have hcnt : Primrec (fun p : α × ℕ => empCountNat (qf p.1) (ff p.1) p.2) :=
    primrec_empCountNat (hq.comp (Primrec.fst : Primrec (fun p : α × ℕ => p.1))) hff' Primrec.snd
  have hcnt2 : Primrec₂ (fun a t => empCountNat (qf a) (ff a) t) := hcnt
  have hmax := primrec_maxRange hq hcnt2
  have hqRep := (Primrec.const false).pair (hq.pair (Primrec.const 1))
  have hb1 := primrec_ratRepSub.comp (Primrec.const (false, 1, 1))
    (primrec_ratRepDiv.comp ((Primrec.const false).pair (hmax.pair (Primrec.const 1))) hqRep)
  have hb2 := primrec_ratRepSub.comp (primrec_dU_empRepFn hq hf)
    (primrec_ratRepDiv.comp (Primrec.const (false, 1, 1)) hqRep)
  exact primrec_ratRepMin.comp hb1 hb2

lemma primrec_F_empRepFn {α : Type*} [Primcodable α] {qf : α → ℕ} {ff : α → ℕ → ℕ}
    (hq : Primrec qf) (hf : Primrec₂ ff) :
    Primrec (fun a => F_empRepFn (qf a) (ff a)) := by
  unfold F_empRepFn
  have hval := primrec_ratRepSub.comp (Primrec.const (false, 2, 1))
    (primrec_ratRepMul.comp (Primrec.const (false, 4, 1)) (primrec_dU_empRepFn hq hf))
  exact primrec_ratRepMin.comp (Primrec.const (false, 1, 1))
    (primrec_ratRepMax.comp (Primrec.const (false, 0, 1)) hval)

lemma primrec_isNearPrototypeNat {α : Type*} [Primcodable α] {qf : α → ℕ} {ff : α → ℕ → ℕ}
    (hq : Primrec qf) (hf : Primrec₂ ff) :
    Primrec (fun a => isNearPrototypeNat (qf a) (ff a)) := by
  unfold isNearPrototypeNat
  have hff' : Primrec₂ (fun (p : α × ℕ) (t : ℕ) => ff p.1 t) :=
    Primrec₂.mk (hf.comp (Primrec.fst.comp (Primrec.fst :
      Primrec (fun z : (α × ℕ) × ℕ => z.1))) Primrec.snd)
  have hcnt : Primrec (fun p : α × ℕ => empCountNat (qf p.1) (ff p.1) p.2) :=
    primrec_empCountNat (hq.comp (Primrec.fst : Primrec (fun p : α × ℕ => p.1))) hff' Primrec.snd
  have hcnt2 : Primrec₂ (fun a t => empCountNat (qf a) (ff a) t) := hcnt
  have hmax := primrec_maxRange hq hcnt2
  have hq1 := Primrec.nat_sub.comp hq (Primrec.const 1)
  have hc1 := Primrec.nat_le.comp hq1 hmax
  have hqRep := (Primrec.const false).pair (hq.pair (Primrec.const 1))
  have hc2 := primrec_ratRepLe.comp (primrec_dU_empRepFn hq hf)
    (primrec_ratRepDiv.comp (Primrec.const (false, 1, 1)) hqRep)
  exact Primrec.or.comp (hc1.decide.of_eq fun _ => rfl) hc2

/-- `RatRep` evaluation of probe and table costs inside `CtxData`. -/
def isPureTupleNat (q : ℕ) (f : ℕ → ℕ) : Bool :=
  allRange q (fun r => decide (f r = f 0))

def isLatinTupleNat (q : ℕ) (f : ℕ → ℕ) : Bool :=
  allRange q (fun x => anyRange q (fun r => decide (f r = x)))

def isValidProbeNat (c : CtxData) (pIdx : ℕ) : Bool :=
  let q := cn_q (ctx_cn c)
  let M0 := cn_M0 (ctx_cn c)
  let xs : ℕ → ℕ := fun r => digitAt M0 pIdx r
  allRange q (fun r1 => allRange q (fun r2 =>
    if mainTagNat c (xs r1) = mainTagNat c (xs r2) then decide (r1 = r2) else true)) &&
  allRange 4 (fun s =>
    isPureTupleNat q (fun r => mainRawNat c (xs r) s) ||
    isLatinTupleNat q (fun r => mainRawNat c (xs r) s))

def probeObservedMarkerNat (c : CtxData) (pIdx tVal : ℕ) : ℕ :=
  let q := cn_q (ctx_cn c)
  let M0 := cn_M0 (ctx_cn c)
  let l := cn_lSig (ctx_cn c)
  let rOpt := (List.range q).foldr (fun r acc =>
    if mainRawNat c (digitAt M0 pIdx r) 3 = tVal then some r else acc) none
  match rOpt with
  | some r => mainSigNat c (digitAt M0 pIdx r) (l - 1)
  | none => 0

def findAffineDatumNat (q mWords : ℕ) (obs : ℕ → ℕ) : Option ℕ :=
  (List.range (9 ^ mWords)).foldr (fun j acc =>
    let ok := anyRange q (fun γ =>
      decide (q - 1 ≤ sumRange q (fun t => if affineMarker q j γ t = obs t then 1 else 0)))
    if ok then some j else acc) none

def wordNameIdxFromCtx (c : CtxData) (r : ℕ) : ℕ :=
  let g := cn_g (ctx_cn c)
  let lens := (ctx_words c).map List.length
  suffixNameIdxData g lens r 0

def readOpFlagRep (zRaw : ℕ → RatRep) (zSig : ℕ → RatRep) (lSig u i : ℕ) : RatRep :=
  if u = 0 then zRaw i
  else if 3 * (u - 1) + i < lSig then zSig (3 * (u - 1) + i)
  else (false, 0, 1)

def psiPolyRep (c : CtxData) (j : ℕ) (zRaw : ℕ → RatRep) (zSig : ℕ → RatRep) : RatRep :=
  let cn := ctx_cn c
  let mWords := cn_mWords cn
  let nOps := cn_nOps cn
  let lSig := cn_lSig cn
  let rels := ctx_rels c
  let numRels := rels.length
  let mask := boolListToMask (colorMatchVec mWords j)
  let accVal : RatRep := if (ctx_tt c).getD mask false then (false, 1, 1) else (false, 0, 1)
  let t0 := ratRepSub (false, 1, 1) accVal
  let wordSq := ratSumRange mWords (fun r =>
    if colorMatchBit j r then
      let d := ratRepSub (readOpFlagRep zRaw zSig lSig (wordNameIdxFromCtx c r) 0) (zRaw 0)
      ratRepMul d d
    else (false, 0, 1))
  let relSum := ratSumRange numRels (fun idx =>
    let rel := rels.getD idx (0, 0, 0)
    let p1 := ratRepMul (readOpFlagRep zRaw zSig lSig rel.1 0)
      (readOpFlagRep zRaw zSig lSig rel.2.1 1)
    let p2 := ratRepMul (readOpFlagRep zRaw zSig lSig rel.2.2 0)
      (readOpFlagRep zRaw zSig lSig 0 1)
    ratRepMul (false, 2 ^ idx, 1) (ratRepSub p1 p2))
  let diagSum := ratSumRange nOps (fun u =>
    let p1 := ratRepMul (readOpFlagRep zRaw zSig lSig u 0)
      (readOpFlagRep zRaw zSig lSig u 2)
    let p2 := ratRepMul (readOpFlagRep zRaw zSig lSig 0 0)
      (readOpFlagRep zRaw zSig lSig 0 2)
    ratRepMul (false, 2 ^ (numRels + u), 1) (ratRepSub p1 p2))
  let colSum := ratSumRange (3 * mWords) (fun t =>
    let r := t / 3
    let d := t % 3
    let cp := colorPairAt j r
    let bEq : RatRep := if cp.2.1 = d then (false, 1, 1) else (false, 0, 1)
    let cEq : RatRep := if cp.1.1 = d then (false, 1, 1) else (false, 0, 1)
    let wIdx := wordNameIdxFromCtx c r
    let t1 := ratRepMul (ratRepMul bEq (readOpFlagRep zRaw zSig lSig wIdx 0))
      (ratRepSub (readOpFlagRep zRaw zSig lSig wIdx 1) (readOpFlagRep zRaw zSig lSig wIdx 2))
    let t2 := ratRepMul (ratRepMul cEq (readOpFlagRep zRaw zSig lSig 0 0))
      (ratRepSub (readOpFlagRep zRaw zSig lSig 0 1) (readOpFlagRep zRaw zSig lSig 0 2))
    ratRepMul (false, 2 ^ (numRels + nOps + t), 1) (ratRepSub t1 t2))
  ratRepAdd (ratRepAdd (ratRepAdd (ratRepAdd t0 wordSq) relSum) diagSum) colSum

def probePsiRep (c : CtxData) (pIdx : ℕ) : RatRep :=
  let cn := ctx_cn c
  let q := cn_q cn
  let M0 := cn_M0 cn
  let lSig := cn_lSig cn
  let mWords := cn_mWords cn
  let K := cn_K cn
  let nearAll := allRange lSig (fun ℓ =>
    isNearPrototypeNat q (fun r => mainSigNat c (digitAt M0 pIdx r) ℓ))
  if !nearAll then (true, K, 1)
  else
    let zRaw : ℕ → RatRep := fun i =>
      F_empRepFn q (fun r => mainRawNat c (digitAt M0 pIdx r) i)
    let zSig : ℕ → RatRep := fun ℓ =>
      F_empRepFn q (fun r => mainSigNat c (digitAt M0 pIdx r) ℓ)
    if isPureTupleNat q (fun r => mainRawNat c (digitAt M0 pIdx r) 3) then
      if ratRepLe (false, 1, 1) (zSig (lSig - 1)) &&
          ratRepLe (zSig (lSig - 1)) (false, 1, 1) then
        (false, K, 1)
      else
        ratMinRange (9 ^ mWords) (fun j => psiPolyRep c j zRaw zSig) (false, K, 1)
    else
      match findAffineDatumNat q mWords (probeObservedMarkerNat c pIdx) with
      | some j => psiPolyRep c j zRaw zSig
      | none => (false, K, 1)

def pairHeightRep (c : CtxData) (m1 m2 : ℕ) : RatRep :=
  let cn := ctx_cn c
  let q := cn_q cn
  let lSig := cn_lSig cn
  let B := cn_B cn
  let s := ratSumRange lSig (fun ℓ =>
    if mainSigNat c m1 ℓ = mainSigNat c m2 ℓ then (false, 0, 1)
    else (false, 64 * q * 2 ^ ℓ, 1))
  ratRepAdd (false, B, 1) (ratRepMul (false, 1, 2) s)

def probeHeightRep (c : CtxData) (pIdx : ℕ) : RatRep :=
  let cn := ctx_cn c
  let q := cn_q cn
  let M0 := cn_M0 cn
  let lSig := cn_lSig cn
  let B := cn_B cn
  let sigSum := ratSumRange lSig (fun ℓ =>
    let rSlot := if ℓ < lSig - 1 then ℓ % 3 else 3
    let v1 := V_empRepFn q (fun r => mainSigNat c (digitAt M0 pIdx r) ℓ)
    let v2 := V_empRepFn q (fun r => mainRawNat c (digitAt M0 pIdx r) rSlot)
    ratRepMul (false, 64 * q * 2 ^ ℓ, 1) (ratRepSub v1 v2))
  ratRepAdd (ratRepAdd (false, B, 1) sigSum) (ratRepMul (ctx_eps c) (probePsiRep c pIdx))

def mainQuestionCostRep (c : CtxData) (mainIdx qIdx actMain : ℕ) : RatRep :=
  let cn := ctx_cn c
  let M0 := cn_M0 cn
  let q := cn_q cn
  if qIdx < M0 * M0 then
    let m1 := qIdx / M0
    let m2 := qIdx % M0
    if m1 ≠ m2 ∧ allRange 4 (fun r => decide (mainRawNat c m1 r = mainRawNat c m2 r)) then
      let H := pairHeightRep c m1 m2
      if (actMain = 0 ∧ mainIdx = m1) ∨ (0 < actMain ∧ mainIdx = m2) then
        ratRepMul (false, 2, 1) H
      else (false, 0, 1)
    else (false, 0, 1)
  else
    let pIdx := qIdx - M0 * M0
    if isValidProbeNat c pIdx then
      if actMain < q then
        if digitAt M0 pIdx actMain = mainIdx then
          ratRepMul (false, q, 1) (probeHeightRep c pIdx)
        else (false, 0, 1)
      else (false, 0, 1)
    else (false, 0, 1)

def bufCostRep (c : CtxData) (y g : ℕ) : RatRep :=
  let cn := ctx_cn c
  let N_buf := cn_N_buf cn
  let N0 := cn_N0 cn
  let H_buf := cn_H_buf cn
  if (y + N_buf - g) % N_buf < N0 then (false, 0, 1) else (false, H_buf, 1)

def tableEntryRep (c : CtxData) (xIdx qIdx aIdx : ℕ) : RatRep :=
  let cn := ctx_cn c
  let N_buf := cn_N_buf cn
  let q := cn_q cn
  if aIdx < q * N_buf then
    let mc := mainQuestionCostRep c (xIdx / N_buf) qIdx (aIdx / N_buf)
    let bc := bufCostRep c (xIdx % N_buf) (aIdx % N_buf)
    ratRepDiv (ratRepAdd mc bc) (ctx_denom c)
  else
    ratRepDiv (ctx_P0 c) (ctx_denom c)

def compilePermTestTableCode (dRep r0Rep : RatRep) (xCode : ℕ) (rtRep : RatRep) : ℕ :=
  let c := makeCtx dRep r0Rep xCode rtRep
  let cn := ctx_cn c
  let X := cn_M cn
  let M0 := cn_M0 cn
  let q := cn_q cn
  let Q := M0 * M0 + M0 ^ q
  let A := 2 * (q * cn_N_buf cn)
  let entries : List ℕ :=
    ((List.range X).map fun x =>
      ((List.range Q).map fun qv =>
        (List.range A).map fun a =>
          encodeRatRep (tableEntryRep c x qv a)).foldr (· ++ ·) []).foldr (· ++ ·) []
  Nat.pair X (Nat.pair Q (Nat.pair A (encodeNatList entries)))

private lemma list_foldr_find?_eq {α : Type*} (p : α → Bool) (L : List α) :
    L.foldr (fun x acc => if p x then some x else acc) none = L.find? p := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    dsimp [List.foldr, List.find?]
    by_cases hpa : p a
    · simp [hpa]
    · simp [hpa, ih]

private lemma allRange_iff_forall {n : ℕ} {p : ℕ → Bool} :
    allRange n p = true ↔ ∀ i : Fin n, p i.1 = true := by
  unfold allRange
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact h i.1 (List.mem_range.mpr i.2)
  · intro h i hi
    exact h ⟨i, List.mem_range.mp hi⟩

private lemma anyRange_iff_exists {n : ℕ} {p : ℕ → Bool} :
    anyRange n p = true ↔ ∃ i : Fin n, p i.1 = true := by
  unfold anyRange
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hp⟩
    exact ⟨⟨i, List.mem_range.mp hi⟩, hp⟩
  · rintro ⟨i, hp⟩
    exact ⟨i.1, List.mem_range.mpr i.2, hp⟩

private lemma length_filter_list_range_eq_sumRange {n : ℕ} {p : ℕ → Bool} :
    ((List.range n).filter p).length = sumRange n (fun t => if p t then 1 else 0) := by
  unfold sumRange
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.map_append, List.sum_append,
      ih]
    cases hpk : p k <;> simp [hpk]

lemma find?_list_range_eq_finRange {q : ℕ} (p1 : ℕ → Bool) (p2 : Fin q → Bool)
    (hp : ∀ r : Fin q, p1 r.1 = p2 r) :
    (List.range q).find? p1 = Option.map Fin.val ((List.finRange q).find? p2) := by
  induction q generalizing p1 with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ_eq_map, List.finRange_succ, List.find?_cons, List.find?_cons]
    have h0_eq : p1 0 = p2 0 := by simpa using hp 0
    rw [h0_eq]
    cases h0 : p2 0
    · simp only [List.find?_map]
      have hih := ih (fun i => p1 (i + 1)) (fun i => p2 i.succ) (fun i => hp i.succ)
      simp only [Function.comp_def] at hih ⊢
      rw [hih]
      cases (List.finRange k).find? (fun i => p2 i.succ) <;> rfl
    · rfl

lemma primrec_isPureTupleNat {α : Type*} [Primcodable α] {qf : α → ℕ} {ff : α → ℕ → ℕ}
    (hq : Primrec qf) (hf : Primrec₂ ff) :
    Primrec (fun a => isPureTupleNat (qf a) (ff a)) := by
  unfold isPureTupleNat
  refine primrec_allRange hq (Primrec₂.mk ?_)
  have pa : Primrec (fun p : α × ℕ => p.1) := Primrec.fst
  have pi : Primrec (fun p : α × ℕ => p.2) := Primrec.snd
  have h1 := hf.comp pa pi
  have h0 := hf.comp pa (Primrec.const 0)
  exact ((PrimrecRel.decide Primrec.eq).comp h1 h0).of_eq fun p => by
    by_cases h : ff p.1 p.2 = ff p.1 0 <;> simp [h]

lemma primrec_isLatinTupleNat {α : Type*} [Primcodable α] {qf : α → ℕ} {ff : α → ℕ → ℕ}
    (hq : Primrec qf) (hf : Primrec₂ ff) :
    Primrec (fun a => isLatinTupleNat (qf a) (ff a)) := by
  unfold isLatinTupleNat
  refine primrec_allRange hq (Primrec₂.mk ?_)
  have pa1 : Primrec (fun p : α × ℕ => p.1) := Primrec.fst
  refine primrec_anyRange (hq.comp pa1) (Primrec₂.mk ?_)
  have pa2 : Primrec (fun p : (α × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have px : Primrec (fun p : (α × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have pr : Primrec (fun p : (α × ℕ) × ℕ => p.2) := Primrec.snd
  have hr := hf.comp pa2 pr
  exact ((PrimrecRel.decide Primrec.eq).comp hr px).of_eq fun p => by
    by_cases h : ff p.1.1 p.2 = p.1.2 <;> simp [h]

private lemma primrec_isValidProbeNat_c1_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fp : α → ℕ} (hfc : Primrec fc) (hfp : Primrec fp) :
    Primrec (fun a => allRange (cn_q (ctx_cn (fc a))) (fun r1 =>
      allRange (cn_q (ctx_cn (fc a))) (fun r2 =>
        if mainTagNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r1) =
            mainTagNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r2)
        then decide (r1 = r2) else true))) := by
  have hq : Primrec (fun a => cn_q (ctx_cn (fc a))) :=
    primrec_cn_q.comp (primrec_ctx_cn.comp hfc)
  refine primrec_allRange hq (Primrec₂.mk ?_)
  refine primrec_allRange (hq.comp Primrec.fst) (Primrec₂.mk ?_)
  have hc : Primrec (fun z : (α × ℕ) × ℕ => fc z.1.1) := hfc.comp (Primrec.fst.comp Primrec.fst)
  have hpIdx : Primrec (fun z : (α × ℕ) × ℕ => fp z.1.1) := hfp.comp (Primrec.fst.comp Primrec.fst)
  have hr1 : Primrec (fun z : (α × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have hr2 : Primrec (fun z : (α × ℕ) × ℕ => z.2) := Primrec.snd
  have hM0 : Primrec (fun z : (α × ℕ) × ℕ => cn_M0 (ctx_cn (fc z.1.1))) :=
    primrec_cn_M0.comp (primrec_ctx_cn.comp hc)
  have hm1 := primrec_digitAt_of hM0 hpIdx hr1
  have hm2 := primrec_digitAt_of hM0 hpIdx hr2
  have ht1 := primrec_mainTagNat_of hc hm1
  have ht2 := primrec_mainTagNat_of hc hm2
  have heqR := (PrimrecRel.decide Primrec.eq).comp hr1 hr2
  exact Primrec.ite (Primrec.eq.comp ht1 ht2) heqR
    (Primrec.const true : Primrec (fun _ : (α × ℕ) × ℕ => true))

private lemma primrec_isValidProbeNat_c2_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fp : α → ℕ} (hfc : Primrec fc) (hfp : Primrec fp) :
    Primrec (fun a => allRange 4 (fun s =>
      isPureTupleNat (cn_q (ctx_cn (fc a)))
        (fun r => mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) s) ||
      isLatinTupleNat (cn_q (ctx_cn (fc a)))
        (fun r => mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) s))) := by
  have hq : Primrec (fun a => cn_q (ctx_cn (fc a))) :=
    primrec_cn_q.comp (primrec_ctx_cn.comp hfc)
  refine primrec_allRange (Primrec.const 4 : Primrec (fun _ : α => 4)) (Primrec₂.mk ?_)
  have hq' : Primrec (fun q0 : α × ℕ => cn_q (ctx_cn (fc q0.1))) := hq.comp Primrec.fst
  have hfn : Primrec₂ (fun (q0 : α × ℕ) (r : ℕ) =>
      mainRawNat (fc q0.1) (digitAt (cn_M0 (ctx_cn (fc q0.1))) (fp q0.1) r) q0.2) := by
    refine Primrec₂.mk ?_
    have zc : Primrec (fun z : (α × ℕ) × ℕ => fc z.1.1) := hfc.comp (Primrec.fst.comp Primrec.fst)
    have zp : Primrec (fun z : (α × ℕ) × ℕ => fp z.1.1) := hfp.comp (Primrec.fst.comp Primrec.fst)
    have zs : Primrec (fun z : (α × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
    have zM0 : Primrec (fun z : (α × ℕ) × ℕ => cn_M0 (ctx_cn (fc z.1.1))) :=
      primrec_cn_M0.comp (primrec_ctx_cn.comp zc)
    exact primrec_mainRawNat_of zc (primrec_digitAt_of zM0 zp Primrec.snd) zs
  exact Primrec.or.comp (primrec_isPureTupleNat hq' hfn) (primrec_isLatinTupleNat hq' hfn)

lemma primrec_isValidProbeNat_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fp : α → ℕ} (hfc : Primrec fc) (hfp : Primrec fp) :
    Primrec (fun a => isValidProbeNat (fc a) (fp a)) := by
  unfold isValidProbeNat
  exact Primrec.and.comp (primrec_isValidProbeNat_c1_of hfc hfp)
    (primrec_isValidProbeNat_c2_of hfc hfp)

lemma primrec_isValidProbeNat : Primrec₂ isValidProbeNat :=
  Primrec₂.mk (primrec_isValidProbeNat_of Primrec.fst Primrec.snd)

lemma primrec_probeObservedMarkerNat_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fp ft : α → ℕ}
    (hfc : Primrec fc) (hfp : Primrec fp) (hft : Primrec ft) :
    Primrec (fun a => probeObservedMarkerNat (fc a) (fp a) (ft a)) := by
  unfold probeObservedMarkerNat
  dsimp only
  have hq := primrec_cn_q.comp (primrec_ctx_cn.comp hfc)
  have hstep : Primrec₂ (fun (a : α) (z : ℕ × Option ℕ) =>
      if mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) z.1) 3 = ft a
      then some z.1 else z.2) := by
    refine Primrec₂.mk ?_
    have zc : Primrec (fun w : α × ℕ × Option ℕ => fc w.1) := hfc.comp Primrec.fst
    have zp : Primrec (fun w : α × ℕ × Option ℕ => fp w.1) := hfp.comp Primrec.fst
    have zt : Primrec (fun w : α × ℕ × Option ℕ => ft w.1) := hft.comp Primrec.fst
    have zr : Primrec (fun w : α × ℕ × Option ℕ => w.2.1) := Primrec.fst.comp Primrec.snd
    have zacc : Primrec (fun w : α × ℕ × Option ℕ => w.2.2) := Primrec.snd.comp Primrec.snd
    have zM0 := primrec_cn_M0.comp (primrec_ctx_cn.comp zc)
    have hraw := primrec_mainRawNat_of zc (primrec_digitAt_of zM0 zp zr)
      (Primrec.const 3 : Primrec (fun _ : α × ℕ × Option ℕ => 3))
    exact Primrec.ite (Primrec.eq.comp hraw zt) (Primrec.option_some.comp zr) zacc
  have hrOpt : Primrec (fun a => (List.range (cn_q (ctx_cn (fc a)))).foldr
      (fun r acc =>
        if mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) 3 = ft a
        then some r else acc) none) :=
    Primrec.list_foldr (Primrec.list_range.comp hq)
      (Primrec.const (none : Option ℕ) : Primrec (fun _ : α => (none : Option ℕ))) hstep
  have hsome : Primrec₂ (fun (a : α) (r : ℕ) =>
      mainSigNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r)
        (cn_lSig (ctx_cn (fc a)) - 1)) := by
    refine Primrec₂.mk ?_
    have zc := hfc.comp (Primrec.fst : Primrec (fun w : α × ℕ => w.1))
    have zp := hfp.comp (Primrec.fst : Primrec (fun w : α × ℕ => w.1))
    have zM0 := primrec_cn_M0.comp (primrec_ctx_cn.comp zc)
    have zl := primrec_cn_lSig.comp (primrec_ctx_cn.comp zc)
    exact primrec_mainSigNat_of zc (primrec_digitAt_of zM0 zp Primrec.snd)
      (Primrec.nat_sub.comp zl (Primrec.const 1 : Primrec (fun _ : α × ℕ => 1)))
  exact (Primrec.option_casesOn hrOpt
    (Primrec.const 0 : Primrec (fun _ : α => 0)) hsome).of_eq (fun a => by
    cases (List.range (cn_q (ctx_cn (fc a)))).foldr (fun r acc =>
      if mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) 3 = ft a
      then some r else acc) none <;> rfl)

lemma primrec_probeObservedMarkerNat :
    Primrec (fun p : CtxData × ℕ × ℕ => probeObservedMarkerNat p.1 p.2.1 p.2.2) :=
  primrec_probeObservedMarkerNat_of Primrec.fst
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

lemma primrec_findAffineDatumNat {α : Type*} [Primcodable α] {qf mf : α → ℕ}
    {obs : α → ℕ → ℕ} (hq : Primrec qf) (hm : Primrec mf) (hobs : Primrec₂ obs) :
    Primrec (fun a => findAffineDatumNat (qf a) (mf a) (obs a)) := by
  unfold findAffineDatumNat
  dsimp only
  have h9m := primrec_nat_pow.comp (Primrec.const 9 : Primrec (fun _ : α => 9)) hm
  have hstep : Primrec₂ (fun (a : α) (z : ℕ × Option ℕ) =>
      let ok := anyRange (qf a) (fun γ =>
        decide (qf a - 1 ≤ sumRange (qf a) (fun t =>
          if affineMarker (qf a) z.1 γ t = obs a t then 1 else 0)))
      if ok = true then some z.1 else z.2) := by
    refine Primrec₂.mk ?_
    dsimp only
    have ha : Primrec (fun z : α × ℕ × Option ℕ => z.1) := Primrec.fst
    have hj : Primrec (fun z : α × ℕ × Option ℕ => z.2.1) := Primrec.fst.comp Primrec.snd
    have hacc : Primrec (fun z : α × ℕ × Option ℕ => z.2.2) := Primrec.snd.comp Primrec.snd
    have hok : Primrec (fun z : α × ℕ × Option ℕ => anyRange (qf z.1) (fun γ =>
        decide (qf z.1 - 1 ≤ sumRange (qf z.1) (fun t =>
          if affineMarker (qf z.1) z.2.1 γ t = obs z.1 t then 1 else 0)))) := by
      refine primrec_anyRange (hq.comp ha) (Primrec₂.mk ?_)
      have wa : Primrec (fun w : (α × ℕ × Option ℕ) × ℕ => w.1.1) := ha.comp Primrec.fst
      have hq1 := Primrec.nat_sub.comp (hq.comp wa)
        (Primrec.const 1 : Primrec (fun _ : (α × ℕ × Option ℕ) × ℕ => 1))
      have hsum : Primrec (fun w : (α × ℕ × Option ℕ) × ℕ => sumRange (qf w.1.1) (fun t =>
          if affineMarker (qf w.1.1) w.1.2.1 w.2 t = obs w.1.1 t then 1 else 0)) := by
        refine primrec_sumRange (hq.comp wa) (Primrec₂.mk ?_)
        have ua : Primrec (fun u : ((α × ℕ × Option ℕ) × ℕ) × ℕ => u.1.1.1) :=
          ha.comp (Primrec.fst.comp Primrec.fst)
        have wq := hq.comp ua
        have wj : Primrec (fun u : ((α × ℕ × Option ℕ) × ℕ) × ℕ => u.1.1.2.1) :=
          hj.comp (Primrec.fst.comp Primrec.fst)
        have wg : Primrec (fun u : ((α × ℕ × Option ℕ) × ℕ) × ℕ => u.1.2) :=
          Primrec.snd.comp Primrec.fst
        have wt : Primrec (fun u : ((α × ℕ × Option ℕ) × ℕ) × ℕ => u.2) := Primrec.snd
        have haff : Primrec (fun u : ((α × ℕ × Option ℕ) × ℕ) × ℕ =>
            affineMarker (qf u.1.1.1) u.1.1.2.1 u.1.2 u.2) := by
          unfold affineMarker
          have h2j1 := Primrec.nat_add.comp (Primrec.nat_mul.comp
            (Primrec.const 2 : Primrec (fun _ : ((α × ℕ × Option ℕ) × ℕ) × ℕ => 2)) wj)
            (Primrec.const 1 : Primrec (fun _ : ((α × ℕ × Option ℕ) × ℕ) × ℕ => 1))
          exact Primrec.nat_mod.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp h2j1 wt) wg) wq
        have hob := hobs.comp ua wt
        exact Primrec.ite (Primrec.eq.comp haff hob) (Primrec.const 1) (Primrec.const 0)
      exact (PrimrecRel.decide Primrec.nat_le).comp hq1 hsum
    exact Primrec.ite (Primrec.eq.comp hok (Primrec.const true))
      (Primrec.option_some.comp hj) hacc
  exact Primrec.list_foldr (Primrec.list_range.comp h9m)
    (Primrec.const (none : Option ℕ) : Primrec (fun _ : α => (none : Option ℕ))) hstep

lemma primrec_wordNameIdxFromCtx_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fr : α → ℕ} (hfc : Primrec fc) (hfr : Primrec fr) :
    Primrec (fun a => wordNameIdxFromCtx (fc a) (fr a)) := by
  unfold wordNameIdxFromCtx
  have hg := primrec_cn_g.comp (primrec_ctx_cn.comp hfc)
  have hlen_fn : Primrec (fun z : α × List IntRep => z.2.length) :=
    Primrec.list_length.comp (Primrec.snd : Primrec (fun z : α × List IntRep => z.2))
  have hlen_fn2 : Primrec₂ (fun (_ : α) (w : List IntRep) => w.length) := hlen_fn
  have hlens := Primrec.list_map (primrec_ctx_words.comp hfc) hlen_fn2
  exact primrec_suffixNameIdxData_of hg hlens hfr
    (Primrec.const 0 : Primrec (fun _ : α => 0))

lemma primrec_wordNameIdxFromCtx : Primrec₂ wordNameIdxFromCtx :=
  Primrec₂.mk (primrec_wordNameIdxFromCtx_of Primrec.fst Primrec.snd)

lemma primrec_colorPairAt : Primrec₂ colorPairAt := by
  refine Primrec₂.mk ?_
  unfold colorPairAt
  have hd : Primrec (fun p : ℕ × ℕ => (p.1 / 9 ^ p.2) % 9) :=
    Primrec.nat_mod.comp
      (Primrec.nat_div.comp Primrec.fst (primrec_nat_pow.comp (Primrec.const 9) Primrec.snd))
      (Primrec.const 9)
  have h1 : Primrec (fun p : ℕ × ℕ => (⟨((p.1 / 9 ^ p.2) % 9) / 3, by omega⟩ : Fin 3)) :=
    Primrec.fin_val_iff.mp (Primrec.nat_div.comp hd (Primrec.const 3))
  have h2 : Primrec (fun p : ℕ × ℕ => (⟨((p.1 / 9 ^ p.2) % 9) % 3, by omega⟩ : Fin 3)) :=
    Primrec.fin_val_iff.mp (Primrec.nat_mod.comp hd (Primrec.const 3))
  exact h1.pair h2

lemma primrec_colorMatchBit : Primrec₂ colorMatchBit := by
  refine Primrec₂.mk ?_
  unfold colorMatchBit
  have h1 := Primrec.fst.comp (primrec_colorPairAt.comp Primrec.fst Primrec.snd)
  have h2 := Primrec.snd.comp (primrec_colorPairAt.comp Primrec.fst Primrec.snd)
  exact (PrimrecRel.decide Primrec.eq).comp h1 h2

lemma primrec_colorMatchVec : Primrec₂ colorMatchVec := by
  refine Primrec₂.mk ?_
  unfold colorMatchVec
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.to₂ (primrec_colorMatchBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma primrec_readOpFlagRep {α : Type*} [Primcodable α]
    {zRaw zSig : α → ℕ → RatRep} {lf uf ifn : α → ℕ}
    (hzR : Primrec₂ zRaw) (hzS : Primrec₂ zSig)
    (hl : Primrec lf) (hu : Primrec uf) (hi : Primrec ifn) :
    Primrec (fun a => readOpFlagRep (zRaw a) (zSig a) (lf a) (uf a) (ifn a)) := by
  unfold readOpFlagRep
  have hu0 := Primrec.eq.comp hu (Primrec.const 0)
  have hidx := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_sub.comp hu (Primrec.const 1))) hi
  have hlt := Primrec.nat_lt.comp hidx hl
  exact Primrec.ite hu0 (hzR.comp Primrec.id hi)
    (Primrec.ite hlt (hzS.comp Primrec.id hidx) (Primrec.const (false, 0, 1)))

lemma primrec_psiPolyRep {α : Type*} [Primcodable α]
    {cf : α → CtxData} {jf : α → ℕ} {zRaw zSig : α → ℕ → RatRep}
    (hc : Primrec cf) (hj : Primrec jf) (hzR : Primrec₂ zRaw) (hzS : Primrec₂ zSig) :
    Primrec (fun a => psiPolyRep (cf a) (jf a) (zRaw a) (zSig a)) := by
  unfold psiPolyRep
  have hcn := primrec_ctx_cn.comp hc
  have hm := primrec_cn_mWords.comp hcn
  have hn := primrec_cn_nOps.comp hcn
  have hl := primrec_cn_lSig.comp hcn
  have hrels := primrec_ctx_rels.comp hc
  have hnumR := Primrec.list_length.comp hrels
  have htt := primrec_ctx_tt.comp hc
  have hmask := primrec_boolListToMask.comp (primrec_colorMatchVec.comp hm hj)
  have haccB := (Primrec.list_getD false).comp htt hmask
  have haccV := Primrec.ite (Primrec.eq.comp haccB (Primrec.const true))
    (Primrec.const (false, 1, 1)) (Primrec.const (false, 0, 1))
  have ht0 := primrec_ratRepSub.comp (Primrec.const (false, 1, 1)) haccV
  have pa : Primrec (fun p : α × ℕ => p.1) := Primrec.fst
  have pi : Primrec (fun p : α × ℕ => p.2) := Primrec.snd
  have zRa : Primrec₂ (fun (p : α × ℕ) (i : ℕ) => zRaw p.1 i) :=
    Primrec.to₂ (hzR.comp (pa.comp (Primrec.fst : Primrec (fun z : (α × ℕ) × ℕ => z.1)))
      (Primrec.snd : Primrec (fun z : (α × ℕ) × ℕ => z.2)))
  have zSa : Primrec₂ (fun (p : α × ℕ) (i : ℕ) => zSig p.1 i) :=
    Primrec.to₂ (hzS.comp (pa.comp (Primrec.fst : Primrec (fun z : (α × ℕ) × ℕ => z.1)))
      (Primrec.snd : Primrec (fun z : (α × ℕ) × ℕ => z.2)))
  have hwordSq : Primrec (fun a => ratSumRange (cn_mWords (ctx_cn (cf a))) (fun r =>
      if colorMatchBit (jf a) r then
        let d := ratRepSub (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a)))
          (wordNameIdxFromCtx (cf a) r) 0) (zRaw a 0)
        ratRepMul d d
      else (false, 0, 1))) := by
    refine primrec_ratSumRange hm (Primrec₂.mk ?_)
    have hbit := Primrec.eq.comp (primrec_colorMatchBit.comp (hj.comp pa) pi)
      (Primrec.const true : Primrec (fun _ : α × ℕ => true))
    have hwf := primrec_wordNameIdxFromCtx_of (hc.comp pa) pi
    have hrf := primrec_readOpFlagRep zRa zSa (hl.comp pa) hwf (Primrec.const 0)
    have hd := primrec_ratRepSub.comp hrf (hzR.comp pa (Primrec.const 0))
    exact Primrec.ite hbit (primrec_ratRepMul.comp hd hd) (Primrec.const (false, 0, 1))
  have hrelSum : Primrec (fun a => ratSumRange (ctx_rels (cf a)).length (fun idx =>
      let rel := (ctx_rels (cf a)).getD idx (0, 0, 0)
      let p1 := ratRepMul (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) rel.1 0)
        (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) rel.2.1 1)
      let p2 := ratRepMul (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) rel.2.2 0)
        (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) 0 1)
      ratRepMul (false, 2 ^ idx, 1) (ratRepSub p1 p2))) := by
    refine primrec_ratSumRange hnumR (Primrec₂.mk ?_)
    have hrel := (Primrec.list_getD (0, 0, 0)).comp (hrels.comp pa) pi
    have hl' := hl.comp pa
    have rf1 := primrec_readOpFlagRep zRa zSa hl' (Primrec.fst.comp hrel) (Primrec.const 0)
    have rf2 := primrec_readOpFlagRep zRa zSa hl' (Primrec.fst.comp (Primrec.snd.comp hrel))
      (Primrec.const 1)
    have rf3 := primrec_readOpFlagRep zRa zSa hl' (Primrec.snd.comp (Primrec.snd.comp hrel))
      (Primrec.const 0)
    have rf4 := primrec_readOpFlagRep zRa zSa hl' (Primrec.const 0) (Primrec.const 1)
    have hpow := (Primrec.const false).pair
      ((primrec_nat_pow.comp (Primrec.const 2) pi).pair (Primrec.const 1))
    exact primrec_ratRepMul.comp hpow
      (primrec_ratRepSub.comp (primrec_ratRepMul.comp rf1 rf2) (primrec_ratRepMul.comp rf3 rf4))
  have hdiagSum : Primrec (fun a => ratSumRange (cn_nOps (ctx_cn (cf a))) (fun u =>
      let p1 := ratRepMul (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) u 0)
        (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) u 2)
      let p2 := ratRepMul (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) 0 0)
        (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) 0 2)
      ratRepMul (false, 2 ^ ((ctx_rels (cf a)).length + u), 1) (ratRepSub p1 p2))) := by
    refine primrec_ratSumRange hn (Primrec₂.mk ?_)
    have hl' := hl.comp pa
    have rf1 := primrec_readOpFlagRep zRa zSa hl' pi (Primrec.const 0)
    have rf2 := primrec_readOpFlagRep zRa zSa hl' pi (Primrec.const 2)
    have rf3 := primrec_readOpFlagRep zRa zSa hl' (Primrec.const 0) (Primrec.const 0)
    have rf4 := primrec_readOpFlagRep zRa zSa hl' (Primrec.const 0) (Primrec.const 2)
    have hpow := (Primrec.const false).pair ((primrec_nat_pow.comp (Primrec.const 2)
      (Primrec.nat_add.comp (hnumR.comp pa) pi)).pair (Primrec.const 1))
    exact primrec_ratRepMul.comp hpow
      (primrec_ratRepSub.comp (primrec_ratRepMul.comp rf1 rf2) (primrec_ratRepMul.comp rf3 rf4))
  have hcolSum : Primrec (fun a => ratSumRange (3 * cn_mWords (ctx_cn (cf a))) (fun t =>
      let r := t / 3
      let d := t % 3
      let cp := colorPairAt (jf a) r
      let bEq : RatRep := if cp.2.1 = d then (false, 1, 1) else (false, 0, 1)
      let cEq : RatRep := if cp.1.1 = d then (false, 1, 1) else (false, 0, 1)
      let wIdx := wordNameIdxFromCtx (cf a) r
      let t1 := ratRepMul (ratRepMul bEq (readOpFlagRep (zRaw a) (zSig a)
        (cn_lSig (ctx_cn (cf a))) wIdx 0))
        (ratRepSub (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) wIdx 1)
          (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) wIdx 2))
      let t2 := ratRepMul (ratRepMul cEq (readOpFlagRep (zRaw a) (zSig a)
        (cn_lSig (ctx_cn (cf a))) 0 0))
        (ratRepSub (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) 0 1)
          (readOpFlagRep (zRaw a) (zSig a) (cn_lSig (ctx_cn (cf a))) 0 2))
      ratRepMul (false, 2 ^ ((ctx_rels (cf a)).length + cn_nOps (ctx_cn (cf a)) + t), 1)
        (ratRepSub t1 t2))) := by
    refine primrec_ratSumRange (Primrec.nat_mul.comp (Primrec.const 3) hm) (Primrec₂.mk ?_)
    have hr := Primrec.nat_div.comp pi (Primrec.const 3)
    have hd := Primrec.nat_mod.comp pi (Primrec.const 3)
    have hcp := primrec_colorPairAt.comp (hj.comp pa) hr
    have hbEq := Primrec.ite (Primrec.eq.comp (Primrec.fin_val.comp (Primrec.snd.comp hcp)) hd)
      (Primrec.const (false, 1, 1)) (Primrec.const (false, 0, 1))
    have hcEq := Primrec.ite (Primrec.eq.comp (Primrec.fin_val.comp (Primrec.fst.comp hcp)) hd)
      (Primrec.const (false, 1, 1)) (Primrec.const (false, 0, 1))
    have hwIdx := primrec_wordNameIdxFromCtx_of (hc.comp pa) hr
    have hl' := hl.comp pa
    have rw0 := primrec_readOpFlagRep zRa zSa hl' hwIdx (Primrec.const 0)
    have rw1 := primrec_readOpFlagRep zRa zSa hl' hwIdx (Primrec.const 1)
    have rw2 := primrec_readOpFlagRep zRa zSa hl' hwIdx (Primrec.const 2)
    have r00 := primrec_readOpFlagRep zRa zSa hl' (Primrec.const 0) (Primrec.const 0)
    have r01 := primrec_readOpFlagRep zRa zSa hl' (Primrec.const 0) (Primrec.const 1)
    have r02 := primrec_readOpFlagRep zRa zSa hl' (Primrec.const 0) (Primrec.const 2)
    have ht1 := primrec_ratRepMul.comp (primrec_ratRepMul.comp hbEq rw0)
      (primrec_ratRepSub.comp rw1 rw2)
    have ht2 := primrec_ratRepMul.comp (primrec_ratRepMul.comp hcEq r00)
      (primrec_ratRepSub.comp r01 r02)
    have hexp := Primrec.nat_add.comp (Primrec.nat_add.comp (hnumR.comp pa)
      (hn.comp pa)) pi
    have hpow := (Primrec.const false).pair ((primrec_nat_pow.comp (Primrec.const 2) hexp).pair
      (Primrec.const 1))
    exact primrec_ratRepMul.comp hpow (primrec_ratRepSub.comp ht1 ht2)
  exact primrec_ratRepAdd.comp (primrec_ratRepAdd.comp (primrec_ratRepAdd.comp
    (primrec_ratRepAdd.comp ht0 hwordSq) hrelSum) hdiagSum) hcolSum

lemma primrec_probePsiRep_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fp : α → ℕ} (hfc : Primrec fc) (hfp : Primrec fp) :
    Primrec (fun a => probePsiRep (fc a) (fp a)) := by
  unfold probePsiRep
  have hcn := primrec_ctx_cn.comp hfc
  have hq := primrec_cn_q.comp hcn
  have hM0 := primrec_cn_M0.comp hcn
  have hl := primrec_cn_lSig.comp hcn
  have hm := primrec_cn_mWords.comp hcn
  have hK := primrec_cn_K.comp hcn
  have hnear : Primrec (fun a => allRange (cn_lSig (ctx_cn (fc a))) (fun ℓ =>
      isNearPrototypeNat (cn_q (ctx_cn (fc a)))
        (fun r => mainSigNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) ℓ))) := by
    refine primrec_allRange hl (Primrec₂.mk ?_)
    have wc : Primrec (fun w : (α × ℕ) × ℕ => fc w.1.1) :=
      hfc.comp (Primrec.fst.comp Primrec.fst)
    have wp : Primrec (fun w : (α × ℕ) × ℕ => fp w.1.1) :=
      hfp.comp (Primrec.fst.comp Primrec.fst)
    have wl : Primrec (fun w : (α × ℕ) × ℕ => w.1.2) := Primrec.snd.comp Primrec.fst
    have wr : Primrec (fun w : (α × ℕ) × ℕ => w.2) := Primrec.snd
    have wM0 := primrec_cn_M0.comp (primrec_ctx_cn.comp wc)
    exact primrec_isNearPrototypeNat (hq.comp Primrec.fst)
      (Primrec₂.mk (primrec_mainSigNat_of wc (primrec_digitAt_of wM0 wp wr) wl))
  have hzRaw : Primrec₂ (fun (a : α) (i : ℕ) => F_empRepFn (cn_q (ctx_cn (fc a)))
      (fun r => mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) i)) := by
    refine Primrec₂.mk ?_
    have wc : Primrec (fun w : (α × ℕ) × ℕ => fc w.1.1) :=
      hfc.comp (Primrec.fst.comp Primrec.fst)
    have wp : Primrec (fun w : (α × ℕ) × ℕ => fp w.1.1) :=
      hfp.comp (Primrec.fst.comp Primrec.fst)
    have wi : Primrec (fun w : (α × ℕ) × ℕ => w.1.2) := Primrec.snd.comp Primrec.fst
    have wr : Primrec (fun w : (α × ℕ) × ℕ => w.2) := Primrec.snd
    have wM0 := primrec_cn_M0.comp (primrec_ctx_cn.comp wc)
    exact primrec_F_empRepFn (hq.comp Primrec.fst)
      (Primrec₂.mk (primrec_mainRawNat_of wc (primrec_digitAt_of wM0 wp wr) wi))
  have hzSig : Primrec₂ (fun (a : α) (ℓ : ℕ) => F_empRepFn (cn_q (ctx_cn (fc a)))
      (fun r => mainSigNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) ℓ)) := by
    refine Primrec₂.mk ?_
    have wc : Primrec (fun w : (α × ℕ) × ℕ => fc w.1.1) :=
      hfc.comp (Primrec.fst.comp Primrec.fst)
    have wp : Primrec (fun w : (α × ℕ) × ℕ => fp w.1.1) :=
      hfp.comp (Primrec.fst.comp Primrec.fst)
    have wl : Primrec (fun w : (α × ℕ) × ℕ => w.1.2) := Primrec.snd.comp Primrec.fst
    have wr : Primrec (fun w : (α × ℕ) × ℕ => w.2) := Primrec.snd
    have wM0 := primrec_cn_M0.comp (primrec_ctx_cn.comp wc)
    exact primrec_F_empRepFn (hq.comp Primrec.fst)
      (Primrec₂.mk (primrec_mainSigNat_of wc (primrec_digitAt_of wM0 wp wr) wl))
  have hpure : Primrec (fun a => isPureTupleNat (cn_q (ctx_cn (fc a)))
      (fun r => mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) 3)) :=
    primrec_isPureTupleNat hq (Primrec₂.mk (primrec_mainRawNat_of (hfc.comp Primrec.fst)
      (primrec_digitAt_of (hM0.comp Primrec.fst) (hfp.comp Primrec.fst) Primrec.snd)
      (Primrec.const 3 : Primrec (fun _ : α × ℕ => 3))))
  have hmark1 : Primrec (fun a =>
      ratRepLe (false, 1, 1) (F_empRepFn (cn_q (ctx_cn (fc a)))
        (fun r => mainSigNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r)
          (cn_lSig (ctx_cn (fc a)) - 1))) &&
      ratRepLe (F_empRepFn (cn_q (ctx_cn (fc a)))
        (fun r => mainSigNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r)
          (cn_lSig (ctx_cn (fc a)) - 1))) (false, 1, 1)) := by
    have hzL := hzSig.comp Primrec.id
      (Primrec.nat_sub.comp hl (Primrec.const 1 : Primrec (fun _ : α => 1)))
    exact Primrec.and.comp
      (primrec_ratRepLe.comp (Primrec.const (false, 1, 1) : Primrec (fun _ : α => (false, 1, 1)))
        hzL)
      (primrec_ratRepLe.comp hzL
        (Primrec.const (false, 1, 1) : Primrec (fun _ : α => (false, 1, 1))))
  have hK_pos : Primrec (fun a => (false, cn_K (ctx_cn (fc a)), 1)) :=
    (Primrec.const false : Primrec (fun _ : α => false)).pair
      (hK.pair (Primrec.const 1 : Primrec (fun _ : α => 1)))
  have hK_neg : Primrec (fun a => (true, cn_K (ctx_cn (fc a)), 1)) :=
    (Primrec.const true : Primrec (fun _ : α => true)).pair
      (hK.pair (Primrec.const 1 : Primrec (fun _ : α => 1)))
  have hzRaw' : Primrec₂ (fun (z : α × ℕ) (i : ℕ) =>
      F_empRepFn (cn_q (ctx_cn (fc z.1)))
        (fun r => mainRawNat (fc z.1) (digitAt (cn_M0 (ctx_cn (fc z.1))) (fp z.1) r) i)) :=
    Primrec₂.mk (hzRaw.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hzSig' : Primrec₂ (fun (z : α × ℕ) (ℓ : ℕ) =>
      F_empRepFn (cn_q (ctx_cn (fc z.1)))
        (fun r => mainSigNat (fc z.1) (digitAt (cn_M0 (ctx_cn (fc z.1))) (fp z.1) r) ℓ)) :=
    Primrec₂.mk (hzSig.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hpsi2 : Primrec₂ (fun (a : α) (j : ℕ) => psiPolyRep (fc a) j
      (fun i => F_empRepFn (cn_q (ctx_cn (fc a)))
        (fun r => mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) i))
      (fun ℓ => F_empRepFn (cn_q (ctx_cn (fc a)))
        (fun r => mainSigNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) ℓ))) :=
    Primrec₂.mk (primrec_psiPolyRep (hfc.comp Primrec.fst) Primrec.snd hzRaw' hzSig')
  have hmin : Primrec (fun a => ratMinRange (9 ^ cn_mWords (ctx_cn (fc a)))
      (fun j => psiPolyRep (fc a) j
        (fun i => F_empRepFn (cn_q (ctx_cn (fc a)))
          (fun r => mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) i))
        (fun ℓ => F_empRepFn (cn_q (ctx_cn (fc a)))
          (fun r => mainSigNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) ℓ)))
      (false, cn_K (ctx_cn (fc a)), 1)) :=
    primrec_ratMinRange
      (primrec_nat_pow.comp (Primrec.const 9 : Primrec (fun _ : α => 9)) hm) hpsi2 hK_pos
  have hobs_fn : Primrec (fun z : α × ℕ => probeObservedMarkerNat (fc z.1) (fp z.1) z.2) :=
    primrec_probeObservedMarkerNat_of
      (hfc.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1)))
      (hfp.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))) Primrec.snd
  have hobs_fn2 : Primrec₂ (fun a tVal => probeObservedMarkerNat (fc a) (fp a) tVal) := hobs_fn
  have hfind := primrec_findAffineDatumNat hq hm hobs_fn2
  have hmatch : Primrec (fun a =>
      match findAffineDatumNat (cn_q (ctx_cn (fc a))) (cn_mWords (ctx_cn (fc a)))
        (probeObservedMarkerNat (fc a) (fp a)) with
      | some j => psiPolyRep (fc a) j
          (fun i => F_empRepFn (cn_q (ctx_cn (fc a)))
            (fun r => mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) i))
          (fun ℓ => F_empRepFn (cn_q (ctx_cn (fc a)))
            (fun r => mainSigNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) ℓ))
      | none => (false, cn_K (ctx_cn (fc a)), 1)) :=
    (Primrec.option_casesOn hfind hK_pos hpsi2).of_eq (fun a => by
      cases findAffineDatumNat (cn_q (ctx_cn (fc a))) (cn_mWords (ctx_cn (fc a)))
        (probeObservedMarkerNat (fc a) (fp a)) <;> rfl)
  have hnotNear := Primrec.not.comp hnear
  exact Primrec.ite (Primrec.eq.comp hnotNear (Primrec.const true)) hK_neg
    (Primrec.ite (Primrec.eq.comp hpure (Primrec.const true))
      (Primrec.ite (Primrec.eq.comp hmark1 (Primrec.const true)) hK_pos hmin)
      hmatch)

lemma primrec_probePsiRep : Primrec₂ probePsiRep :=
  Primrec₂.mk (primrec_probePsiRep_of Primrec.fst Primrec.snd)

lemma primrec_pairHeightRep_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fm1 fm2 : α → ℕ}
    (hfc : Primrec fc) (hfm1 : Primrec fm1) (hfm2 : Primrec fm2) :
    Primrec (fun a => pairHeightRep (fc a) (fm1 a) (fm2 a)) := by
  unfold pairHeightRep
  have hcn := primrec_ctx_cn.comp hfc
  have hq := primrec_cn_q.comp hcn
  have hl := primrec_cn_lSig.comp hcn
  have hB := primrec_cn_B.comp hcn
  have hs : Primrec (fun a => ratSumRange (cn_lSig (ctx_cn (fc a))) (fun ℓ =>
      if mainSigNat (fc a) (fm1 a) ℓ = mainSigNat (fc a) (fm2 a) ℓ then (false, 0, 1)
      else (false, 64 * cn_q (ctx_cn (fc a)) * 2 ^ ℓ, 1))) := by
    refine primrec_ratSumRange hl (Primrec₂.mk ?_)
    have zc := hfc.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))
    have zm1 := hfm1.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))
    have zm2 := hfm2.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))
    have zl : Primrec (fun z : α × ℕ => z.2) := Primrec.snd
    have hs1 := primrec_mainSigNat_of zc zm1 zl
    have hs2 := primrec_mainSigNat_of zc zm2 zl
    have ha := (Primrec.const false : Primrec (fun _ : α × ℕ => false)).pair
      ((Primrec.nat_mul.comp (Primrec.nat_mul.comp
        (Primrec.const 64 : Primrec (fun _ : α × ℕ => 64)) (hq.comp Primrec.fst))
        (primrec_nat_pow.comp (Primrec.const 2 : Primrec (fun _ : α × ℕ => 2)) zl)).pair
        (Primrec.const 1 : Primrec (fun _ : α × ℕ => 1)))
    exact Primrec.ite (Primrec.eq.comp hs1 hs2)
      (Primrec.const (false, 0, 1) : Primrec (fun _ : α × ℕ => (false, 0, 1))) ha
  exact primrec_ratRepAdd.comp ((Primrec.const false : Primrec (fun _ : α => false)).pair
    (hB.pair (Primrec.const 1 : Primrec (fun _ : α => 1))))
    (primrec_ratRepMul.comp
      (Primrec.const (false, 1, 2) : Primrec (fun _ : α => (false, 1, 2))) hs)

lemma primrec_pairHeightRep :
    Primrec (fun p : CtxData × ℕ × ℕ => pairHeightRep p.1 p.2.1 p.2.2) :=
  primrec_pairHeightRep_of Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

lemma primrec_probeHeightRep_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fp : α → ℕ} (hfc : Primrec fc) (hfp : Primrec fp) :
    Primrec (fun a => probeHeightRep (fc a) (fp a)) := by
  unfold probeHeightRep
  have hcn := primrec_ctx_cn.comp hfc
  have hq := primrec_cn_q.comp hcn
  have hM0 := primrec_cn_M0.comp hcn
  have hl := primrec_cn_lSig.comp hcn
  have hB := primrec_cn_B.comp hcn
  have hsigSum : Primrec (fun a => ratSumRange (cn_lSig (ctx_cn (fc a))) (fun ℓ =>
      let rSlot := if ℓ < cn_lSig (ctx_cn (fc a)) - 1 then ℓ % 3 else 3
      let v1 := V_empRepFn (cn_q (ctx_cn (fc a)))
        (fun r => mainSigNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) ℓ)
      let v2 := V_empRepFn (cn_q (ctx_cn (fc a)))
        (fun r => mainRawNat (fc a) (digitAt (cn_M0 (ctx_cn (fc a))) (fp a) r) rSlot)
      ratRepMul (false, 64 * cn_q (ctx_cn (fc a)) * 2 ^ ℓ, 1) (ratRepSub v1 v2))) := by
    refine primrec_ratSumRange hl (Primrec₂.mk ?_)
    have zl : Primrec (fun z : α × ℕ => z.2) := Primrec.snd
    have wc := hfc.comp (Primrec.fst.comp (Primrec.fst :
      Primrec (fun w : (α × ℕ) × ℕ => w.1)))
    have wp := hfp.comp (Primrec.fst.comp (Primrec.fst :
      Primrec (fun w : (α × ℕ) × ℕ => w.1)))
    have w2 : Primrec (fun w : (α × ℕ) × ℕ => w.1.2) := Primrec.snd.comp Primrec.fst
    have wr : Primrec (fun w : (α × ℕ) × ℕ => w.2) := Primrec.snd
    have wM0 := primrec_cn_M0.comp (primrec_ctx_cn.comp wc)
    have hrSlot : Primrec (fun z : α × ℕ => if z.2 < cn_lSig (ctx_cn (fc z.1)) - 1
        then z.2 % 3 else 3) :=
      Primrec.ite
        (Primrec.nat_lt.comp zl
          (Primrec.nat_sub.comp (hl.comp Primrec.fst)
            (Primrec.const 1 : Primrec (fun _ : α × ℕ => 1))))
        (Primrec.nat_mod.comp zl (Primrec.const 3 : Primrec (fun _ : α × ℕ => 3)))
        (Primrec.const 3 : Primrec (fun _ : α × ℕ => 3))
    have hsig2 : Primrec₂ (fun (z : α × ℕ) (r : ℕ) =>
        mainSigNat (fc z.1) (digitAt (cn_M0 (ctx_cn (fc z.1))) (fp z.1) r) z.2) :=
      primrec_mainSigNat_of wc (primrec_digitAt_of wM0 wp wr) w2
    have hraw2 : Primrec₂ (fun (z : α × ℕ) (r : ℕ) =>
        mainRawNat (fc z.1) (digitAt (cn_M0 (ctx_cn (fc z.1))) (fp z.1) r)
          (if z.2 < cn_lSig (ctx_cn (fc z.1)) - 1 then z.2 % 3 else 3)) :=
      primrec_mainRawNat_of wc (primrec_digitAt_of wM0 wp wr)
        (hrSlot.comp (Primrec.fst : Primrec (fun w : (α × ℕ) × ℕ => w.1)))
    have hv1 := primrec_V_empRepFn (hq.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))) hsig2
    have hv2 := primrec_V_empRepFn (hq.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))) hraw2
    have ha := (Primrec.const false : Primrec (fun _ : α × ℕ => false)).pair
      ((Primrec.nat_mul.comp (Primrec.nat_mul.comp
        (Primrec.const 64 : Primrec (fun _ : α × ℕ => 64)) (hq.comp Primrec.fst))
        (primrec_nat_pow.comp (Primrec.const 2 : Primrec (fun _ : α × ℕ => 2)) zl)).pair
        (Primrec.const 1 : Primrec (fun _ : α × ℕ => 1)))
    exact primrec_ratRepMul.comp ha (primrec_ratRepSub.comp hv1 hv2)
  exact primrec_ratRepAdd.comp
    (primrec_ratRepAdd.comp ((Primrec.const false : Primrec (fun _ : α => false)).pair
      (hB.pair (Primrec.const 1 : Primrec (fun _ : α => 1)))) hsigSum)
    (primrec_ratRepMul.comp (primrec_ctx_eps.comp hfc) (primrec_probePsiRep_of hfc hfp))

lemma primrec_probeHeightRep : Primrec₂ probeHeightRep :=
  Primrec₂.mk (primrec_probeHeightRep_of Primrec.fst Primrec.snd)

lemma primrec_mainQuestionCostRep_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fmIdx fqIdx faM : α → ℕ}
    (hfc : Primrec fc) (hfmIdx : Primrec fmIdx) (hfqIdx : Primrec fqIdx) (hfaM : Primrec faM) :
    Primrec (fun a => mainQuestionCostRep (fc a) (fmIdx a) (fqIdx a) (faM a)) := by
  unfold mainQuestionCostRep
  have hM0 := primrec_cn_M0.comp (primrec_ctx_cn.comp hfc)
  have hq := primrec_cn_q.comp (primrec_ctx_cn.comp hfc)
  have hm1 := Primrec.nat_div.comp hfqIdx hM0
  have hm2 := Primrec.nat_mod.comp hfqIdx hM0
  have hpairCond := Primrec.nat_lt.comp hfqIdx (Primrec.nat_mul.comp hM0 hM0)
  have hrawEq : Primrec (fun a =>
      allRange 4 (fun r => decide (mainRawNat (fc a) (fqIdx a / cn_M0 (ctx_cn (fc a))) r =
        mainRawNat (fc a) (fqIdx a % cn_M0 (ctx_cn (fc a))) r))) := by
    refine primrec_allRange (Primrec.const 4 : Primrec (fun _ : α => 4)) (Primrec₂.mk ?_)
    have zc := hfc.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))
    have zm1 := hm1.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))
    have zm2 := hm2.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))
    have zr : Primrec (fun z : α × ℕ => z.2) := Primrec.snd
    have mr1 := primrec_mainRawNat_of zc zm1 zr
    have mr2 := primrec_mainRawNat_of zc zm2 zr
    exact (PrimrecRel.decide Primrec.eq).comp mr1 mr2
  have hm12Ne : PrimrecPred (fun a =>
      fqIdx a / cn_M0 (ctx_cn (fc a)) ≠ fqIdx a % cn_M0 (ctx_cn (fc a))) :=
    PrimrecPred.not (Primrec.eq.comp hm1 hm2)
  have hcondPair : PrimrecPred (fun a =>
      fqIdx a / cn_M0 (ctx_cn (fc a)) ≠ fqIdx a % cn_M0 (ctx_cn (fc a)) ∧
      allRange 4 (fun r => decide (mainRawNat (fc a) (fqIdx a / cn_M0 (ctx_cn (fc a))) r =
        mainRawNat (fc a) (fqIdx a % cn_M0 (ctx_cn (fc a))) r)) = true) :=
    PrimrecPred.and hm12Ne (Primrec.eq.comp hrawEq (Primrec.const true))
  have hH := primrec_pairHeightRep_of hfc hm1 hm2
  have hactPair : PrimrecPred (fun a =>
      (faM a = 0 ∧ fmIdx a = fqIdx a / cn_M0 (ctx_cn (fc a))) ∨
      (0 < faM a ∧ fmIdx a = fqIdx a % cn_M0 (ctx_cn (fc a)))) :=
    PrimrecPred.or
      (PrimrecPred.and (Primrec.eq.comp hfaM (Primrec.const 0 : Primrec (fun _ : α => 0)))
        (Primrec.eq.comp hfmIdx hm1))
      (PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0 : Primrec (fun _ : α => 0)) hfaM)
        (Primrec.eq.comp hfmIdx hm2))
  have hpBranch := Primrec.ite hcondPair
    (Primrec.ite hactPair
      (primrec_ratRepMul.comp
        (Primrec.const (false, 2, 1) : Primrec (fun _ : α => (false, 2, 1))) hH)
      (Primrec.const (false, 0, 1) : Primrec (fun _ : α => (false, 0, 1))))
    (Primrec.const (false, 0, 1) : Primrec (fun _ : α => (false, 0, 1)))
  have hpIdx := Primrec.nat_sub.comp hfqIdx (Primrec.nat_mul.comp hM0 hM0)
  have hvalProbe := primrec_isValidProbeNat_of hfc hpIdx
  have hdigEq := Primrec.eq.comp (primrec_digitAt_of hM0 hpIdx hfaM) hfmIdx
  have hprobeBranch := Primrec.ite
    (Primrec.eq.comp hvalProbe (Primrec.const true : Primrec (fun _ : α => true)))
    (Primrec.ite (Primrec.nat_lt.comp hfaM hq)
      (Primrec.ite hdigEq
        (primrec_ratRepMul.comp ((Primrec.const false : Primrec (fun _ : α => false)).pair
          (hq.pair (Primrec.const 1 : Primrec (fun _ : α => 1))))
          (primrec_probeHeightRep_of hfc hpIdx))
        (Primrec.const (false, 0, 1) : Primrec (fun _ : α => (false, 0, 1))))
      (Primrec.const (false, 0, 1) : Primrec (fun _ : α => (false, 0, 1))))
    (Primrec.const (false, 0, 1) : Primrec (fun _ : α => (false, 0, 1)))
  exact Primrec.ite hpairCond hpBranch hprobeBranch

lemma primrec_mainQuestionCostRep :
    Primrec (fun p : CtxData × ℕ × ℕ × ℕ => mainQuestionCostRep p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  primrec_mainQuestionCostRep_of Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

lemma primrec_bufCostRep_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fy fg : α → ℕ}
    (hfc : Primrec fc) (hfy : Primrec fy) (hfg : Primrec fg) :
    Primrec (fun a => bufCostRep (fc a) (fy a) (fg a)) := by
  unfold bufCostRep
  have hN := primrec_cn_N_buf.comp (primrec_ctx_cn.comp hfc)
  have hN0 := primrec_cn_N0.comp (primrec_ctx_cn.comp hfc)
  have hH := primrec_cn_H_buf.comp (primrec_ctx_cn.comp hfc)
  have hmod := Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp hfy hN) hfg) hN
  exact Primrec.ite (Primrec.nat_lt.comp hmod hN0)
    (Primrec.const (false, 0, 1) : Primrec (fun _ : α => (false, 0, 1)))
    ((Primrec.const false : Primrec (fun _ : α => false)).pair
      (hH.pair (Primrec.const 1 : Primrec (fun _ : α => 1))))

lemma primrec_bufCostRep : Primrec (fun p : CtxData × ℕ × ℕ => bufCostRep p.1 p.2.1 p.2.2) :=
  primrec_bufCostRep_of Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

lemma primrec_tableEntryRep_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fx fq fa : α → ℕ}
    (hfc : Primrec fc) (hfx : Primrec fx) (hfq : Primrec fq) (hfa : Primrec fa) :
    Primrec (fun a => tableEntryRep (fc a) (fx a) (fq a) (fa a)) := by
  unfold tableEntryRep
  have hN := primrec_cn_N_buf.comp (primrec_ctx_cn.comp hfc)
  have hqCN := primrec_cn_q.comp (primrec_ctx_cn.comp hfc)
  have hcond := Primrec.nat_lt.comp hfa (Primrec.nat_mul.comp hqCN hN)
  have hmc := primrec_mainQuestionCostRep_of hfc
    (Primrec.nat_div.comp hfx hN) hfq (Primrec.nat_div.comp hfa hN)
  have hbc := primrec_bufCostRep_of hfc
    (Primrec.nat_mod.comp hfx hN) (Primrec.nat_mod.comp hfa hN)
  have hden := primrec_ctx_denom.comp hfc
  have hP0 := primrec_ctx_P0.comp hfc
  exact Primrec.ite hcond (primrec_ratRepDiv.comp (primrec_ratRepAdd.comp hmc hbc) hden)
    (primrec_ratRepDiv.comp hP0 hden)

lemma primrec_tableEntryRep :
    Primrec (fun p : CtxData × ℕ × ℕ × ℕ => tableEntryRep p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  primrec_tableEntryRep_of Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

private lemma primrec_compilePermTestRow_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fx fq : α → ℕ}
    (hfc : Primrec fc) (hfx : Primrec fx) (hfq : Primrec fq) :
    Primrec (fun a =>
      (List.range (2 * (cn_q (ctx_cn (fc a)) * cn_N_buf (ctx_cn (fc a))))).map fun b =>
        encodeRatRep (tableEntryRep (fc a) (fx a) (fq a) b)) := by
  have hcn := primrec_ctx_cn.comp hfc
  have hA := Primrec.nat_mul.comp (Primrec.const 2 : Primrec (fun _ : α => 2))
    (Primrec.nat_mul.comp (primrec_cn_q.comp hcn) (primrec_cn_N_buf.comp hcn))
  refine Primrec.list_map (Primrec.list_range.comp hA) (Primrec₂.mk ?_)
  have wc := hfc.comp (Primrec.fst : Primrec (fun w : α × ℕ => w.1))
  have wx := hfx.comp (Primrec.fst : Primrec (fun w : α × ℕ => w.1))
  have wq := hfq.comp (Primrec.fst : Primrec (fun w : α × ℕ => w.1))
  exact primrec_encodeRatRep.comp (primrec_tableEntryRep_of wc wx wq Primrec.snd)

private lemma primrec_compilePermTestQBlock_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} {fx : α → ℕ} (hfc : Primrec fc) (hfx : Primrec fx) :
    Primrec (fun a =>
      ((List.range (cn_M0 (ctx_cn (fc a)) * cn_M0 (ctx_cn (fc a)) +
          cn_M0 (ctx_cn (fc a)) ^ cn_q (ctx_cn (fc a)))).map fun qv =>
        (List.range (2 * (cn_q (ctx_cn (fc a)) * cn_N_buf (ctx_cn (fc a))))).map fun b =>
          encodeRatRep (tableEntryRep (fc a) (fx a) qv b)).foldr (· ++ ·) []) := by
  have hcn := primrec_ctx_cn.comp hfc
  have hM0 := primrec_cn_M0.comp hcn
  have hq := primrec_cn_q.comp hcn
  have hQ := Primrec.nat_add.comp (Primrec.nat_mul.comp hM0 hM0) (primrec_nat_pow.comp hM0 hq)
  have happ : Primrec₂ (fun (_ : α) (p : List ℕ × List ℕ) => p.1 ++ p.2) :=
    Primrec₂.mk (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have hrow : Primrec (fun z : α × ℕ =>
      (List.range (2 * (cn_q (ctx_cn (fc z.1)) * cn_N_buf (ctx_cn (fc z.1))))).map fun b =>
        encodeRatRep (tableEntryRep (fc z.1) (fx z.1) z.2 b)) :=
    primrec_compilePermTestRow_of (hfc.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1)))
      (hfx.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))) Primrec.snd
  exact Primrec.list_foldr (Primrec.list_map (Primrec.list_range.comp hQ) (Primrec₂.mk hrow))
    (Primrec.const ([] : List ℕ) : Primrec (fun _ : α => ([] : List ℕ))) happ

private lemma primrec_compilePermTestEntries_of {α : Type*} [Primcodable α]
    {fc : α → CtxData} (hfc : Primrec fc) :
    Primrec (fun a =>
      ((List.range (cn_M (ctx_cn (fc a)))).map fun x =>
        ((List.range (cn_M0 (ctx_cn (fc a)) * cn_M0 (ctx_cn (fc a)) +
            cn_M0 (ctx_cn (fc a)) ^ cn_q (ctx_cn (fc a)))).map fun qv =>
          (List.range (2 * (cn_q (ctx_cn (fc a)) * cn_N_buf (ctx_cn (fc a))))).map fun b =>
            encodeRatRep (tableEntryRep (fc a) x qv b)).foldr (· ++ ·) []).foldr (· ++ ·) []) := by
  have hX := primrec_cn_M.comp (primrec_ctx_cn.comp hfc)
  have happ : Primrec₂ (fun (_ : α) (p : List ℕ × List ℕ) => p.1 ++ p.2) :=
    Primrec₂.mk (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have hqblk : Primrec (fun z : α × ℕ =>
      ((List.range (cn_M0 (ctx_cn (fc z.1)) * cn_M0 (ctx_cn (fc z.1)) +
          cn_M0 (ctx_cn (fc z.1)) ^ cn_q (ctx_cn (fc z.1)))).map fun qv =>
        (List.range (2 * (cn_q (ctx_cn (fc z.1)) * cn_N_buf (ctx_cn (fc z.1))))).map fun b =>
          encodeRatRep (tableEntryRep (fc z.1) z.2 qv b)).foldr (· ++ ·) []) :=
    primrec_compilePermTestQBlock_of
      (hfc.comp (Primrec.fst : Primrec (fun z : α × ℕ => z.1))) Primrec.snd
  exact Primrec.list_foldr (Primrec.list_map (Primrec.list_range.comp hX) (Primrec₂.mk hqblk))
    (Primrec.const ([] : List ℕ) : Primrec (fun _ : α => ([] : List ℕ))) happ

lemma primrec_compilePermTestTableCode (dRep r0Rep : RatRep) :
    Primrec (fun p : ℕ × RatRep => compilePermTestTableCode dRep r0Rep p.1 p.2) := by
  unfold compilePermTestTableCode
  have hc := primrec_makeCtx dRep r0Rep
  have hcn := primrec_ctx_cn.comp hc
  have hX := primrec_cn_M.comp hcn
  have hM0 := primrec_cn_M0.comp hcn
  have hq := primrec_cn_q.comp hcn
  have hQ := Primrec.nat_add.comp (Primrec.nat_mul.comp hM0 hM0) (primrec_nat_pow.comp hM0 hq)
  have hA := Primrec.nat_mul.comp (Primrec.const 2 : Primrec (fun _ : ℕ × RatRep => 2))
    (Primrec.nat_mul.comp hq (primrec_cn_N_buf.comp hcn))
  have hfold := primrec_compilePermTestEntries_of hc
  exact Primrec₂.natPair.comp hX (Primrec₂.natPair.comp hQ
    (Primrec₂.natPair.comp hA (primrec_encodeNatList.comp hfold)))

private lemma tableEntryRep_psi_eq (T : PermTest) (P : CompilerParams) (c : CtxData)
    (hmW_T : P.mWords = T.words.length) (hlP : P.lSig = 3 * (P.nOps - 1) + 1)
    (hcn_g : cn_g (ctx_cn c) = T.numGens)
    (hwords : ctx_words c = T.words.map (List.map intToIntRep))
    (htt : ctx_tt c = (List.range (2 ^ T.words.length)).map
      (fun m => T.accept (maskToBoolList T.words.length m)))
    (hrels : ctx_rels c = opRelList T)
    (hmW : cn_mWords (ctx_cn c) = P.mWords)
    (hnO : cn_nOps (ctx_cn c) = P.nOps)
    (hlS : cn_lSig (ctx_cn c) = P.lSig)
    (j : ℕ) (zR zS : ℕ → RatRep)
    (zRQ : Fin 3 → ℚ) (zSQ : Fin (3 * (P.nOps - 1) + 1) → ℚ)
    (hzRQ : ∀ i : Fin 3, ratRepToRat (zR i.1) = zRQ i)
    (hzSQ : ∀ ℓ : Fin (3 * (P.nOps - 1) + 1), ratRepToRat (zS ℓ.1) = zSQ ℓ) :
    ratRepToRat (psiPolyRep c j zR zS) =
      psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j zRQ zSQ := by
  unfold psiPolyRep psiPolyQ
  dsimp only
  rw [hmW, hnO, hlS, hrels]
  have hwordIdx_eq : ∀ r : ℕ, wordNameIdxFromCtx c r = wordNameIdx T r := by
    intro r
    unfold wordNameIdxFromCtx wordNameIdx suffixNameIdx
    have hlens : (ctx_words c).map List.length = T.words.map List.length := by
      rw [hwords, List.map_map]
      exact List.map_congr_left (fun w _ => List.length_map _)
    rw [hcn_g, hlens]
  have hacc_eq : (ctx_tt c).getD (boolListToMask (colorMatchVec P.mWords j)) false =
      T.accept (colorMatchVec P.mWords j) := by
    rw [htt]
    have hlen_cm : (colorMatchVec P.mWords j).length = T.words.length := by
      unfold colorMatchVec
      simp [hmW_T]
    have hm_lt : boolListToMask (colorMatchVec P.mWords j) < 2 ^ T.words.length := by
      rw [← hlen_cm]
      exact boolListToMask_lt _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm_lt,
      Option.map_some, Option.getD_some, ← hlen_cm, maskToBoolList_boolListToMask]
  have hrf_eq : ∀ u (i : Fin 3),
      ratRepToRat (readOpFlagRep zR zS P.lSig u i.1) =
        (if u = 0 then zRQ i
         else if h : 3 * (u - 1) + i.1 < 3 * (P.nOps - 1) + 1 then
           zSQ ⟨3 * (u - 1) + i.1, h⟩
         else 0) := by
    intro u i
    unfold readOpFlagRep
    rw [hlP]
    split_ifs with h1 h2
    · exact hzRQ i
    · exact hzSQ ⟨3 * (u - 1) + i.1, h2⟩
    · simp [ratRepToRat]
  have hrf0 : ∀ u, ratRepToRat (readOpFlagRep zR zS P.lSig u 0) =
      (if u = 0 then zRQ 0
       else if h : 3 * (u - 1) + (0 : Fin 3).1 < 3 * (P.nOps - 1) + 1 then
         zSQ ⟨3 * (u - 1) + (0 : Fin 3).1, h⟩
       else 0) := fun u => hrf_eq u 0
  have hrf1 : ∀ u, ratRepToRat (readOpFlagRep zR zS P.lSig u 1) =
      (if u = 0 then zRQ 1
       else if h : 3 * (u - 1) + (1 : Fin 3).1 < 3 * (P.nOps - 1) + 1 then
         zSQ ⟨3 * (u - 1) + (1 : Fin 3).1, h⟩
       else 0) := fun u => hrf_eq u 1
  have hrf2 : ∀ u, ratRepToRat (readOpFlagRep zR zS P.lSig u 2) =
      (if u = 0 then zRQ 2
       else if h : 3 * (u - 1) + (2 : Fin 3).1 < 3 * (P.nOps - 1) + 1 then
         zSQ ⟨3 * (u - 1) + (2 : Fin 3).1, h⟩
       else 0) := fun u => hrf_eq u 2
  rw [ratRepToRat_add, ratRepToRat_add, ratRepToRat_add, ratRepToRat_add, ratRepToRat_sub]
  have hacc_rat : ratRepToRat (if (ctx_tt c).getD (boolListToMask (colorMatchVec P.mWords j))
      false then (false, 1, 1) else (false, 0, 1)) =
      if T.accept (colorMatchVec P.mWords j) then 1 else 0 := by
    rw [hacc_eq]
    cases T.accept (colorMatchVec P.mWords j) <;> simp [ratRepToRat]
  rw [hacc_rat, show ratRepToRat (false, 1, 1) = 1 from by simp [ratRepToRat]]
  rw [ratRepToRat_ratSumRange, ratRepToRat_ratSumRange, ratRepToRat_ratSumRange,
    ratRepToRat_ratSumRange]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) rfl ?_) ?_) ?_) ?_
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    by_cases hcb : colorMatchBit j r.1 = true
    · simp only [hcb, ↓reduceIte]
      have hzRQ0 : ratRepToRat (zR 0) = zRQ 0 := hzRQ 0
      rw [ratRepToRat_mul, ratRepToRat_sub, hwordIdx_eq, hrf0 (wordNameIdx T r.1), hzRQ0]
      ring
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte, ratRepToRat, Nat.one_ne_zero,
        Nat.cast_zero, zero_div]
  · refine Finset.sum_congr rfl (fun idx _ => ?_)
    rw [ratRepToRat_mul, ratRepToRat_sub, ratRepToRat_mul, ratRepToRat_mul,
      show (opRelList T).getD idx.1 (0, 0, 0) = (opRelList T)[idx] from by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.2]; rfl]
    rw [hrf0 _, hrf1 _, hrf0 _, hrf1 0]
    simp only [ratRepToRat, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, Nat.cast_one, div_one]
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [ratRepToRat_mul, ratRepToRat_sub, ratRepToRat_mul, ratRepToRat_mul,
      hrf0 u.1, hrf2 u.1, hrf0 0, hrf2 0]
    simp only [ratRepToRat, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, Nat.cast_one, div_one]
  · have hind_fin : ∀ (m : ℕ) (f : ℕ → ℚ),
        (∑ i : Fin (3 * m), f i.1) = ∑ rd : Fin m × Fin 3, f (3 * rd.1.1 + rd.2.1) := by
      intro m f
      rw [Fin.sum_univ_eq_sum_range]
      induction m with
      | zero => simp
      | succ k ih =>
        rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 from by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        conv_rhs => rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
        rw [Fintype.sum_prod_type]
        have h0 : ((0 : Fin 3) : ℕ) = 0 := rfl
        have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
        have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
        simp only [Fin.val_castSucc, Fin.val_last, Fin.sum_univ_three, h0, h1, h2, add_zero]
        ring
    refine (hind_fin P.mWords (fun t => ratRepToRat (ratRepMul
      (false, 2 ^ ((opRelList T).length + P.nOps + t), 1)
      (ratRepSub
        (ratRepMul (ratRepMul
          (if (colorPairAt j (t / 3)).2.1 = t % 3 then (false, 1, 1) else (false, 0, 1))
          (readOpFlagRep zR zS P.lSig (wordNameIdxFromCtx c (t / 3)) 0))
          (ratRepSub (readOpFlagRep zR zS P.lSig (wordNameIdxFromCtx c (t / 3)) 1)
            (readOpFlagRep zR zS P.lSig (wordNameIdxFromCtx c (t / 3)) 2)))
        (ratRepMul (ratRepMul
          (if (colorPairAt j (t / 3)).1.1 = t % 3 then (false, 1, 1) else (false, 0, 1))
          (readOpFlagRep zR zS P.lSig 0 0))
          (ratRepSub (readOpFlagRep zR zS P.lSig 0 1)
            (readOpFlagRep zR zS P.lSig 0 2))))))).trans ?_
    refine Finset.sum_congr rfl (fun rd _ => ?_)
    have hdiv : (3 * rd.1.1 + rd.2.1) / 3 = rd.1.1 := by omega
    have hmod : (3 * rd.1.1 + rd.2.1) % 3 = rd.2.1 := by omega
    rw [hdiv, hmod, ratRepToRat_mul, ratRepToRat_sub, ratRepToRat_mul, ratRepToRat_mul,
      ratRepToRat_mul, ratRepToRat_mul, ratRepToRat_sub, ratRepToRat_sub, hwordIdx_eq,
      hrf0 (wordNameIdx T rd.1.1), hrf1 (wordNameIdx T rd.1.1),
      hrf2 (wordNameIdx T rd.1.1), hrf0 0, hrf1 0, hrf2 0]
    have hbe : (if (colorPairAt j rd.1.1).2.1 = rd.2.1 then (1 : ℚ) else 0) =
        if (colorPairAt j rd.1.1).2 = rd.2 then 1 else 0 := by
      by_cases h : (colorPairAt j rd.1.1).2 = rd.2
      · simp [h]
      · have hne : (colorPairAt j rd.1.1).2.1 ≠ rd.2.1 := fun e => h (Fin.ext e)
        simp [h, hne]
    have hce : (if (colorPairAt j rd.1.1).1.1 = rd.2.1 then (1 : ℚ) else 0) =
        if (colorPairAt j rd.1.1).1 = rd.2 then 1 else 0 := by
      by_cases h : (colorPairAt j rd.1.1).1 = rd.2
      · simp [h]
      · have hne : (colorPairAt j rd.1.1).1.1 ≠ rd.2.1 := fun e => h (Fin.ext e)
        simp [h, hne]
    have hb_cast : ratRepToRat (if (colorPairAt j rd.1.1).2.1 = rd.2.1 then
        (false, 1, 1) else (false, 0, 1)) =
        if (colorPairAt j rd.1.1).2 = rd.2 then 1 else 0 := by
      rw [← hbe]; split_ifs <;> simp [ratRepToRat]
    have hc_cast : ratRepToRat (if (colorPairAt j rd.1.1).1.1 = rd.2.1 then
        (false, 1, 1) else (false, 0, 1)) =
        if (colorPairAt j rd.1.1).1 = rd.2 then 1 else 0 := by
      rw [← hce]; split_ifs <;> simp [ratRepToRat]
    rw [hb_cast, hc_cast]
    rw [show (opRelList T).length + P.nOps + (3 * rd.1.1 + rd.2.1) =
        (opRelList T).length + P.nOps + 3 * rd.1.1 + rd.2.1 from by omega]
    simp only [ratRepToRat, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true]
    ring

private lemma findAffineDatumNat_eq_findAffineDatum (q m : ℕ) (f1 f2 : ℕ → ℕ)
    (hf : ∀ t, f1 t = f2 t) :
    findAffineDatumNat q m f1 = findAffineDatum q m f2 := by
  unfold findAffineDatumNat findAffineDatum anyRange
  dsimp only
  rw [list_foldr_find?_eq]
  refine congrArg (fun p => (List.range (9 ^ m)).find? p) (funext fun j => ?_)
  refine congrArg (fun p => (List.range q).any p) (funext fun γ => ?_)
  rw [length_filter_list_range_eq_sumRange]
  have hsum : sumRange q (fun t => if affineMarker q j γ t = f1 t then 1 else 0) =
      sumRange q (fun t => if affineMarker q j γ t = f2 t then 1 else 0) := by
    unfold sumRange
    congr 1
    exact List.map_congr_left (fun t _ => by rw [hf t])
  rw [hsum]
  simp only [decide_eq_true_eq]

private lemma tableEntryRep_probePsi_eq (T : PermTest) (P : CompilerParams) (c : CtxData)
    (hmW_T : P.mWords = T.words.length) (hnO_T : P.nOps = totalOps T)
    (hr_T : P.numRels = (opRelList T).length) (hlP : P.lSig = 3 * (P.nOps - 1) + 1)
    (hcn_g : cn_g (ctx_cn c) = T.numGens)
    (hwords : ctx_words c = T.words.map (List.map intToIntRep))
    (htt : ctx_tt c = (List.range (2 ^ T.words.length)).map
      (fun m => T.accept (maskToBoolList T.words.length m)))
    (hrels : ctx_rels c = opRelList T)
    (hmW : cn_mWords (ctx_cn c) = P.mWords)
    (hnO : cn_nOps (ctx_cn c) = P.nOps)
    (hlS : cn_lSig (ctx_cn c) = P.lSig)
    (hqEq : cn_q (ctx_cn c) = P.q)
    (hKEq : cn_K (ctx_cn c) = P.K)
    (hM0Eq : cn_M0 (ctx_cn c) = P.M0)
    (hM0_pos : 0 < P.M0)
    (hmainRaw_eq : ∀ mIdx (r : Fin 4), mainRawNat c mIdx r.1 = (mainRaw P mIdx r).1)
    (hmainSig_eq : ∀ mIdx (ℓ : Fin P.lSig), mainSigNat c mIdx ℓ.1 = (mainSig P mIdx ℓ).1)
    (pIdx : ℕ) :
    ratRepToRat (probePsiRep c pIdx) = probePsiQ T P (natToTuple hM0_pos P.q pIdx) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hobs_eq : ∀ tVal, probeObservedMarkerNat c pIdx tVal =
      probeObservedMarker P (natToTuple hM0_pos P.q pIdx) tVal := by
    intro tVal
    unfold probeObservedMarkerNat probeObservedMarker
    dsimp only
    have hfold_fn :
        (fun r (acc : Option ℕ) =>
          if mainRawNat c (digitAt P.M0 pIdx r) 3 = tVal then some r else acc) =
        (fun r (acc : Option ℕ) =>
          if decide (mainRawNat c (digitAt P.M0 pIdx r) 3 = tVal) then some r else acc) := by
      funext r acc
      by_cases h : mainRawNat c (digitAt P.M0 pIdx r) 3 = tVal <;> simp [h]
    rw [hqEq, hM0Eq, hlS, hfold_fn, list_foldr_find?_eq]
    have hfind := find?_list_range_eq_finRange
      (fun r => decide (mainRawNat c (digitAt P.M0 pIdx r) 3 = tVal))
      (fun r : Fin P.q => decide ((mainRaw P (natToTuple hM0_pos P.q pIdx r).1 3).1 = tVal))
      (fun r => by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        have hraw3 : mainRawNat c (digitAt P.M0 pIdx r.1) 3 =
            (mainRaw P (natToTuple hM0_pos P.q pIdx r).1 3).1 := by
          dsimp only [natToTuple]; exact hmainRaw_eq _ 3
        rw [hraw3])
    rw [hfind]
    cases (List.finRange P.q).find?
        (fun r => decide ((mainRaw P (natToTuple hM0_pos P.q pIdx r).1 3).1 = tVal)) with
    | none => rfl
    | some r =>
      simp only [Option.map_some]
      have hidx : P.lSig - 1 < P.lSig := Nat.sub_lt P.lSig_pos zero_lt_one
      exact hmainSig_eq _ ⟨P.lSig - 1, hidx⟩
  unfold probePsiRep probePsiQ
  dsimp only
  rw [hqEq, hM0Eq, hlS, hmW, hKEq]
  have hnear_eq : allRange P.lSig (fun ℓ => isNearPrototypeNat P.q
      (fun r => mainSigNat c (digitAt P.M0 pIdx r) ℓ)) =
      (List.finRange P.lSig).all (fun ℓ => isNearPrototypeQ P.q
        (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1 ℓ)) := by
    rw [Bool.eq_iff_iff, allRange_iff_forall, List.all_eq_true]
    have hnear_at : ∀ ℓ : Fin P.lSig,
        isNearPrototypeNat P.q (fun r => mainSigNat c (digitAt P.M0 pIdx r) ℓ.1) =
        isNearPrototypeQ P.q (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1 ℓ) :=
      fun ℓ => isNearPrototypeNat_eq hq_pos _ _ (fun r => by
        dsimp only [natToTuple]
        exact hmainSig_eq (digitAt P.M0 pIdx r.1) ℓ)
    constructor
    · intro h ℓ _
      rw [← hnear_at ℓ]
      exact h ℓ
    · intro h ℓ
      rw [hnear_at ℓ]
      exact h ℓ (List.mem_finRange ℓ)
  rw [hnear_eq]
  cases hna : (List.finRange P.lSig).all (fun ℓ => isNearPrototypeQ P.q
      (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1 ℓ))
  · simp only [Bool.not_false, ↓reduceIte, ratRepToRat, Nat.one_ne_zero, Nat.cast_one, div_one]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hzRQ : ∀ i : Fin 3, ratRepToRat (F_empRepFn P.q
        (fun r => mainRawNat c (digitAt P.M0 pIdx r) i.1)) =
        F_empQ P.q (fun r => mainRaw P (natToTuple hM0_pos P.q pIdx r).1 ⟨i.1, by omega⟩) :=
      fun i => F_empRepFn_eq hq_pos _ _ (fun r => by
        dsimp only [natToTuple]
        exact hmainRaw_eq (digitAt P.M0 pIdx r.1) ⟨i.1, by omega⟩)
    have hzSQ : ∀ ℓ : Fin (3 * (P.nOps - 1) + 1), ratRepToRat (F_empRepFn P.q
        (fun r => mainSigNat c (digitAt P.M0 pIdx r) ℓ.1)) =
        F_empQ P.q (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1
          ⟨ℓ.1, by rw [hlP]; exact ℓ.2⟩) :=
      fun ℓ => F_empRepFn_eq hq_pos _ _ (fun r => by
        dsimp only [natToTuple]
        exact hmainSig_eq (digitAt P.M0 pIdx r.1) ⟨ℓ.1, by rw [hlP]; exact ℓ.2⟩)
    have hpure_eq : isPureTupleNat P.q (fun r => mainRawNat c (digitAt P.M0 pIdx r) 3) =
        isPureTuple P.q hq_pos (fun r => mainRaw P (natToTuple hM0_pos P.q pIdx r).1 3) := by
      unfold isPureTupleNat isPureTuple
      rw [Bool.eq_iff_iff, allRange_iff_forall, decide_eq_true_eq]
      constructor
      · intro h r
        ext
        dsimp only [natToTuple]
        rw [← hmainRaw_eq (digitAt P.M0 pIdx r.1) 3, ← hmainRaw_eq (digitAt P.M0 pIdx 0) 3]
        exact of_decide_eq_true (h r)
      · intro h r
        rw [decide_eq_true_eq]
        have heq1 := hmainRaw_eq (digitAt P.M0 pIdx r.1) 3
        have heq0 := hmainRaw_eq (digitAt P.M0 pIdx 0) 3
        have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
        rw [h3] at heq1 heq0
        dsimp only [natToTuple] at h
        dsimp only
        rw [heq1, heq0]
        exact congrArg Fin.val (h r)
    rw [hpure_eq]
    have hpsi_j : ∀ j : ℕ, ratRepToRat (psiPolyRep c j
        (fun i => F_empRepFn P.q (fun r => mainRawNat c (digitAt P.M0 pIdx r) i))
        (fun ℓ => F_empRepFn P.q (fun r => mainSigNat c (digitAt P.M0 pIdx r) ℓ))) =
        psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j
          (fun i => F_empQ P.q (fun r => mainRaw P (natToTuple hM0_pos P.q pIdx r).1
            ⟨i.1, by omega⟩))
          (fun ℓ => F_empQ P.q (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1
            ⟨ℓ.1, by rw [hlP]; exact ℓ.2⟩)) :=
      fun j => tableEntryRep_psi_eq T P c hmW_T hlP hcn_g hwords htt hrels hmW hnO hlS j
        _ _ _ _ hzRQ hzSQ
    cases hpure : isPureTuple P.q hq_pos
        (fun r => mainRaw P (natToTuple hM0_pos P.q pIdx r).1 3)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [findAffineDatumNat_eq_findAffineDatum P.q P.mWords _ _ hobs_eq]
      cases findAffineDatum P.q P.mWords
          (probeObservedMarker P (natToTuple hM0_pos P.q pIdx)) with
      | none => simp [ratRepToRat]
      | some j => exact hpsi_j j
    · simp only [↓reduceIte]
      have hm1_eq : (ratRepLe (false, 1, 1) (F_empRepFn P.q
          (fun r => mainSigNat c (digitAt P.M0 pIdx r) (P.lSig - 1))) &&
        ratRepLe (F_empRepFn P.q
          (fun r => mainSigNat c (digitAt P.M0 pIdx r) (P.lSig - 1))) (false, 1, 1)) =
          decide (F_empQ P.q (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1
            ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩) = 1) := by
        rw [Bool.eq_iff_iff, Bool.and_eq_true, ratRepLe_iff, ratRepLe_iff, decide_eq_true_eq]
        have h1 : ratRepToRat (false, 1, 1) = 1 := by simp [ratRepToRat]
        have hltL : P.lSig - 1 < 3 * (P.nOps - 1) + 1 := by
          rw [← hlP]; exact Nat.sub_lt P.lSig_pos zero_lt_one
        have hzL := hzSQ ⟨P.lSig - 1, hltL⟩
        rw [h1, hzL]
        exact ⟨fun ⟨a, b⟩ => le_antisymm b a, fun he => ⟨he.ge, he.le⟩⟩
      rw [hm1_eq]
      cases hmark : decide (F_empQ P.q (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1
          ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩) = 1)
      · have hne : F_empQ P.q (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1
            ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩) ≠ 1 := of_decide_eq_false hmark
        have hne_f : (F_empQ P.q (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1
            ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩) = 1) ↔ False := iff_false_intro hne
        simp only [Bool.false_eq_true, hne_f, ↓reduceIte]
        have h9pos : 0 < 9 ^ P.mWords := pow_pos (by norm_num) _
        have hinit : ∀ j : Fin (9 ^ P.mWords), ratRepToRat (psiPolyRep c j.1
            (fun i => F_empRepFn P.q (fun r => mainRawNat c (digitAt P.M0 pIdx r) i))
            (fun ℓ => F_empRepFn P.q (fun r => mainSigNat c (digitAt P.M0 pIdx r) ℓ))) ≤
            ratRepToRat (false, P.K, 1) := by
          intro j
          rw [hpsi_j j.1]
          have hbound := abs_psiPolyQ_le_K T P hmW_T hnO_T hr_T j.1
            (fun i => F_empQ_bounds P.q (fun r => mainRaw P (natToTuple hM0_pos P.q pIdx r).1
              ⟨i.1, by omega⟩))
            (fun ℓ => F_empQ_bounds P.q (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1
              ⟨ℓ.1, by rw [hlP]; exact ℓ.2⟩))
          have hK_rat : ratRepToRat (false, P.K, 1) = (P.K : ℚ) := by
            simp only [ratRepToRat, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true,
              Nat.cast_one, div_one]
          rw [hK_rat]
          exact (abs_le.mp hbound).2
        have hmin := ratRepToRat_ratMinRange_pos h9pos (fun j => psiPolyRep c j
            (fun i => F_empRepFn P.q (fun r => mainRawNat c (digitAt P.M0 pIdx r) i))
            (fun ℓ => F_empRepFn P.q (fun r => mainSigNat c (digitAt P.M0 pIdx r) ℓ)))
          (false, P.K, 1) hinit
        exact hmin.trans (congrArg (Finset.univ.inf' _) (funext fun j => hpsi_j j.1))
      · have heq : F_empQ P.q (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1
            ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩) = 1 := of_decide_eq_true hmark
        have heq_t : (F_empQ P.q (fun r => mainSig P (natToTuple hM0_pos P.q pIdx r).1
            ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩) = 1) ↔ True := iff_true_intro heq
        simp only [heq_t, ↓reduceIte, ratRepToRat, Nat.one_ne_zero, Bool.false_eq_true,
          Nat.cast_one, div_one]

private lemma tableEntryRep_mainCost_eq (T : PermTest) (P : CompilerParams) (c : CtxData)
    (hlS : cn_lSig (ctx_cn c) = P.lSig)
    (hqEq : cn_q (ctx_cn c) = P.q)
    (hBEq : cn_B (ctx_cn c) = P.B)
    (hM0Eq : cn_M0 (ctx_cn c) = P.M0)
    (hM0_pos : 0 < P.M0)
    (heps_val : ratRepToRat (ctx_eps c) = P.eps)
    (hmainRaw_eq : ∀ mIdx (r : Fin 4), mainRawNat c mIdx r.1 = (mainRaw P mIdx r).1)
    (hmainSig_eq : ∀ mIdx (ℓ : Fin P.lSig), mainSigNat c mIdx ℓ.1 = (mainSig P mIdx ℓ).1)
    (hvalid_eq : ∀ pIdx : ℕ, isValidProbeNat c pIdx = isValidProbe P (natToTuple hM0_pos P.q pIdx))
    (hprobePsi_eq : ∀ pIdx,
      ratRepToRat (probePsiRep c pIdx) = probePsiQ T P (natToTuple hM0_pos P.q pIdx))
    (mainIdx qIdx actMain : ℕ) :
    ratRepToRat (mainQuestionCostRep c mainIdx qIdx actMain) =
      mainQuestionCostQ T P mainIdx qIdx actMain := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have h0_rat : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
  have h2_rat : ratRepToRat (false, 2, 1) = 2 := by simp [ratRepToRat]
  unfold mainQuestionCostRep mainQuestionCostQ
  dsimp only
  rw [hM0Eq, hqEq]
  by_cases hpair : qIdx < P.M0 * P.M0
  · simp only [hpair, ↓reduceIte]
    have hc_eq : (qIdx / P.M0 ≠ qIdx % P.M0 ∧ allRange 4 (fun r =>
        decide (mainRawNat c (qIdx / P.M0) r = mainRawNat c (qIdx % P.M0) r)) = true) ↔
        (qIdx / P.M0 ≠ qIdx % P.M0 ∧ ∀ r : Fin 4,
          mainRaw P (qIdx / P.M0) r = mainRaw P (qIdx % P.M0) r) := by
      rw [allRange_iff_forall]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun r => Fin.ext ?_⟩
        rw [← hmainRaw_eq, ← hmainRaw_eq]; exact of_decide_eq_true (h2 r)
      · rintro ⟨h1, h2⟩; refine ⟨h1, fun r => decide_eq_true ?_⟩
        rw [hmainRaw_eq, hmainRaw_eq]; exact congrArg Fin.val (h2 r)
    by_cases hc1 : qIdx / P.M0 ≠ qIdx % P.M0 ∧ allRange 4 (fun r =>
        decide (mainRawNat c (qIdx / P.M0) r = mainRawNat c (qIdx % P.M0) r)) = true
    · have hc2 := hc_eq.mp hc1
      have h1_t : (qIdx / P.M0 ≠ qIdx % P.M0 ∧ allRange 4 (fun r =>
          decide (mainRawNat c (qIdx / P.M0) r = mainRawNat c (qIdx % P.M0) r)) = true) ↔ True :=
        iff_true_intro hc1
      have h2_t : (qIdx / P.M0 ≠ qIdx % P.M0 ∧ ∀ r : Fin 4,
          mainRaw P (qIdx / P.M0) r = mainRaw P (qIdx % P.M0) r) ↔ True :=
        iff_true_intro hc2
      simp only [h1_t, h2_t, ↓reduceIte]
      by_cases hact : (actMain = 0 ∧ mainIdx = qIdx / P.M0) ∨
          (0 < actMain ∧ mainIdx = qIdx % P.M0)
      · simp only [hact, ↓reduceIte]
        rw [ratRepToRat_mul]
        unfold pairHeightRep pairHeightQ
        rw [ratRepToRat_add, ratRepToRat_mul, hBEq, hlS, hqEq]
        have hhalf : ratRepToRat (false, 1, 2) = (1 / 2 : ℚ) := by simp [ratRepToRat]
        rw [h2_rat, hhalf, show ratRepToRat (false, P.B, 1) = (P.B : ℚ) from by simp [ratRepToRat]]
        refine congrArg (2 * ·) (congrArg ((P.B : ℚ) + ·) (congrArg ((1 / 2 : ℚ) * ·) ?_))
        rw [ratRepToRat_ratSumRange]
        refine Finset.sum_congr rfl (fun ℓ _ => ?_)
        rw [hmainSig_eq, hmainSig_eq]
        by_cases hs : mainSig P (qIdx / P.M0) ℓ = mainSig P (qIdx % P.M0) ℓ
        · simp [hs, ratRepToRat]
        · have hne : (mainSig P (qIdx / P.M0) ℓ).1 ≠ (mainSig P (qIdx % P.M0) ℓ).1 :=
            fun e => hs (Fin.ext e)
          simp [hs, hne, ratRepToRat, CompilerParams.aSig, CompilerParams.wSig]
      · simp only [hact, ↓reduceIte, h0_rat]
    · have hc2 : ¬(qIdx / P.M0 ≠ qIdx % P.M0 ∧ ∀ r : Fin 4,
          mainRaw P (qIdx / P.M0) r = mainRaw P (qIdx % P.M0) r) := fun h => hc1 (hc_eq.mpr h)
      have h1_f : (qIdx / P.M0 ≠ qIdx % P.M0 ∧ allRange 4 (fun r =>
          decide (mainRawNat c (qIdx / P.M0) r = mainRawNat c (qIdx % P.M0) r)) = true) ↔ False :=
        iff_false_intro hc1
      have h2_f : (qIdx / P.M0 ≠ qIdx % P.M0 ∧ ∀ r : Fin 4,
          mainRaw P (qIdx / P.M0) r = mainRaw P (qIdx % P.M0) r) ↔ False :=
        iff_false_intro hc2
      simp only [h1_f, h2_f, ↓reduceIte, h0_rat]
  · simp only [hpair, ↓reduceIte]
    rw [hvalid_eq]
    cases hv : isValidProbe P (natToTuple hM0_pos P.q (qIdx - P.M0 * P.M0))
    · simp only [Bool.false_eq_true, ↓reduceIte, h0_rat]
    · simp only [↓reduceIte]
      by_cases ha : actMain < P.q
      · simp only [ha, ↓reduceDIte, ↓reduceIte]
        by_cases hd : digitAt P.M0 (qIdx - P.M0 * P.M0) actMain = mainIdx
        · have hd' : (natToTuple hM0_pos P.q (qIdx - P.M0 * P.M0) ⟨actMain, ha⟩).1 = mainIdx := hd
          simp only [hd, hd', ↓reduceIte]
          rw [ratRepToRat_mul]
          have hq_rat : ratRepToRat (false, P.q, 1) = (P.q : ℚ) := by simp [ratRepToRat]
          rw [hq_rat]
          congr 1
          unfold probeHeightRep probeHeightQ
          rw [ratRepToRat_add, ratRepToRat_add, ratRepToRat_mul, heps_val,
            hprobePsi_eq, hBEq, hlS]
          rw [show ratRepToRat (false, P.B, 1) = (P.B : ℚ) from by simp [ratRepToRat]]
          congr 2
          rw [ratRepToRat_ratSumRange, hqEq, hM0Eq]
          refine Finset.sum_congr rfl (fun ℓ _ => ?_)
          rw [ratRepToRat_mul, ratRepToRat_sub]
          have ha_rat : ratRepToRat (false, 64 * P.q * 2 ^ ℓ.1, 1) = (P.aSig ℓ.1 : ℚ) := by
            simp [ratRepToRat, CompilerParams.aSig, CompilerParams.wSig]
          have hv1 := V_empRepFn_eq hq_pos
            (fun r => mainSig P (natToTuple hM0_pos P.q (qIdx - P.M0 * P.M0) r).1 ℓ)
            (fun r => mainSigNat c (digitAt P.M0 (qIdx - P.M0 * P.M0) r) ℓ.1)
            (fun r => by dsimp only [natToTuple]; exact hmainSig_eq _ ℓ)
          have hrslot_eq : (if ℓ.1 < P.lSig - 1 then ℓ.1 % 3 else 3) = (sigRawSlot P ℓ).1 := by
            unfold sigRawSlot; split_ifs <;> rfl
          have hv2 := V_empRepFn_eq hq_pos
            (fun r => mainRaw P (natToTuple hM0_pos P.q (qIdx - P.M0 * P.M0) r).1
              (sigRawSlot P ℓ))
            (fun r => mainRawNat c (digitAt P.M0 (qIdx - P.M0 * P.M0) r)
              (if ℓ.1 < P.lSig - 1 then ℓ.1 % 3 else 3))
            (fun r => by dsimp only [natToTuple]; rw [hrslot_eq, hmainRaw_eq])
          rw [ha_rat, hv1, hv2]
        · have hd' : (natToTuple hM0_pos P.q (qIdx - P.M0 * P.M0) ⟨actMain, ha⟩).1 ≠ mainIdx := hd
          simp only [hd, hd', ↓reduceIte, h0_rat]
      · simp only [ha, ↓reduceDIte, ↓reduceIte, h0_rat]

private lemma ratRepCanonical_ratRepDiv (a b : RatRep) :
    ratRepCanonical (ratRepDiv a b) = true := by
  unfold ratRepDiv
  by_cases hb0 : b.2.1 = 0 ∨ b.2.2 = 0
  · simp [hb0, ratRepCanonical]
  · simp only [hb0, ↓reduceIte]
    unfold ratRepMul
    dsimp only
    exact ratRepCanonical_normRatRep _ _ _

private lemma tableEntryRep_valid_eq (P : CompilerParams) (c : CtxData)
    (hqEq : cn_q (ctx_cn c) = P.q) (hM0Eq : cn_M0 (ctx_cn c) = P.M0)
    (hM0_pos : 0 < P.M0)
    (hmainRaw_eq : ∀ mIdx (r : Fin 4), mainRawNat c mIdx r.1 = (mainRaw P mIdx r).1)
    (hmainTag_eq : ∀ mIdx, mainTagNat c mIdx = (mainTag P mIdx).1)
    (pIdx : ℕ) :
    isValidProbeNat c pIdx = isValidProbe P (natToTuple hM0_pos P.q pIdx) := by
  unfold isValidProbeNat isValidProbe
  dsimp only
  rw [hqEq, hM0Eq, Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true]
  refine and_congr ?_ ?_
  · rw [allRange_iff_forall, decide_eq_true_eq]
    constructor
    · intro h r1 r2 heq
      have h1 := h r1
      rw [allRange_iff_forall] at h1
      have h2 := h1 r2
      have htag : mainTagNat c (digitAt P.M0 pIdx r1.1) =
          mainTagNat c (digitAt P.M0 pIdx r2.1) := by
        rw [hmainTag_eq, hmainTag_eq]
        exact congrArg Fin.val heq
      exact Fin.ext (by simpa [htag, natToTuple] using h2)
    · intro h r1
      rw [allRange_iff_forall]
      intro r2
      by_cases heq : mainTagNat c (digitAt P.M0 pIdx r1.1) =
          mainTagNat c (digitAt P.M0 pIdx r2.1)
      · simp only [heq, ↓reduceIte, decide_eq_true_eq]
        have := h r1 r2 (by
          ext
          rw [← hmainTag_eq, ← hmainTag_eq]
          exact heq)
        exact congrArg Fin.val this
      · simp [heq]
  · rw [allRange_iff_forall, decide_eq_true_eq]
    constructor
    · intro h s
      have hs := h s
      simp only [Bool.or_eq_true] at hs ⊢
      rcases hs with hp | hl
      · left
        unfold isPureTupleNat at hp
        unfold isPureTuple
        rw [allRange_iff_forall] at hp
        rw [decide_eq_true_eq]
        intro r
        ext
        dsimp only [natToTuple]
        rw [← hmainRaw_eq (digitAt P.M0 pIdx r.1) s, ← hmainRaw_eq (digitAt P.M0 pIdx 0) s]
        exact of_decide_eq_true (hp r)
      · right
        unfold isLatinTupleNat at hl
        unfold isLatinTuple
        rw [allRange_iff_forall] at hl
        rw [decide_eq_true_eq]
        intro xv
        have hx := hl xv
        rw [anyRange_iff_exists] at hx
        obtain ⟨r, hr⟩ := hx
        refine ⟨r, ?_⟩
        ext
        dsimp only [natToTuple]
        rw [← hmainRaw_eq (digitAt P.M0 pIdx r.1) s]
        exact of_decide_eq_true hr
    · intro h s
      rw [Bool.or_eq_true]
      rcases h s with hp | hl
      · left
        unfold isPureTupleNat
        unfold isPureTuple at hp
        rw [allRange_iff_forall]
        intro r
        dsimp only
        rw [decide_eq_true_eq, hmainRaw_eq, hmainRaw_eq]
        exact congrArg Fin.val (of_decide_eq_true hp r)
      · right
        unfold isLatinTupleNat
        unfold isLatinTuple at hl
        rw [allRange_iff_forall]
        intro xv
        rw [anyRange_iff_exists]
        obtain ⟨r, hr⟩ := of_decide_eq_true hl xv
        refine ⟨r, ?_⟩
        dsimp only
        rw [decide_eq_true_eq, hmainRaw_eq]
        exact congrArg Fin.val hr

private lemma ratRepCanonical_tableEntryRep (c : CtxData) (x q a : ℕ) :
    ratRepCanonical (tableEntryRep c x q a) = true := by
  unfold tableEntryRep
  dsimp only [tableEntryRep]
  by_cases h : a < cn_q (ctx_cn c) * cn_N_buf (ctx_cn c) <;>
    simp [h, ratRepCanonical_ratRepDiv]

private lemma tableEntryRep_val_eq_of (T : PermTest) (P : CompilerParams) (c : CtxData)
    (hqEq : cn_q (ctx_cn c) = P.q) (hNEq : cn_N_buf (ctx_cn c) = P.N_buf)
    (hden_val : ratRepToRat (ctx_denom c) = P.denom)
    (hP0_val : ratRepToRat (ctx_P0 c) = P.P0)
    (hmainCost_eq : ∀ mainIdx qIdx actMain,
      ratRepToRat (mainQuestionCostRep c mainIdx qIdx actMain) =
        mainQuestionCostQ T P mainIdx qIdx actMain)
    (hbufCost_eq : ∀ (y g : Fin P.N_buf), ratRepToRat (bufCostRep c y.1 g.1) = bufCostQ P y g)
    (hN_pos : 0 < P.N_buf)
    (x : Fin P.M) (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (a : Fin (2 * (P.q * P.N_buf))) :
    ratRepToRat (tableEntryRep c x.1 q.1 a.1) =
      if a.1 < P.q * P.N_buf then
        (mainQuestionCostQ T P (x.1 / P.N_buf) q.1 (a.1 / P.N_buf) +
          bufCostQ P ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩
            ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩) / P.denom
      else P.P0 / P.denom := by
  unfold tableEntryRep
  dsimp only [tableEntryRep]
  rw [hqEq, hNEq]
  by_cases hact : a.1 < P.q * P.N_buf
  · simp only [hact, ↓reduceIte]
    rw [ratRepToRat_div, ratRepToRat_add, hmainCost_eq, hden_val]
    rw [hbufCost_eq ⟨x.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩ ⟨a.1 % P.N_buf, Nat.mod_lt _ hN_pos⟩]
  · simp only [hact, ↓reduceIte]
    rw [ratRepToRat_div, hP0_val, hden_val]

private lemma tableEntryRep_eq_of_params (T : PermTest) (P : CompilerParams) (c : CtxData)
    (hmW_T : P.mWords = T.words.length) (hnO_T : P.nOps = totalOps T)
    (hr_T : P.numRels = (opRelList T).length) (hlP : P.lSig = 3 * (P.nOps - 1) + 1)
    (hcn_g : cn_g (ctx_cn c) = T.numGens)
    (hwords_c : ctx_words c = T.words.map (List.map intToIntRep))
    (htt_c : ctx_tt c = (List.range (2 ^ T.words.length)).map
      (fun m => T.accept (maskToBoolList T.words.length m)))
    (hrels_eq : ctx_rels c = opRelList T)
    (hmW : cn_mWords (ctx_cn c) = P.mWords) (hnO : cn_nOps (ctx_cn c) = P.nOps)
    (hlS : cn_lSig (ctx_cn c) = P.lSig) (hqEq : cn_q (ctx_cn c) = P.q)
    (hKEq : cn_K (ctx_cn c) = P.K)
    (hBEq : cn_B (ctx_cn c) = P.B) (hTEq : cn_T_tag (ctx_cn c) = P.T_tag)
    (hHEq : cn_H_buf (ctx_cn c) = P.H_buf) (hNEq : cn_N_buf (ctx_cn c) = P.N_buf)
    (hN0Eq : cn_N0 (ctx_cn c) = P.N0) (hM0Eq : cn_M0 (ctx_cn c) = P.M0)
    (heps_val : ratRepToRat (ctx_eps c) = P.eps)
    (hP0_val : ratRepToRat (ctx_P0 c) = P.P0)
    (hden_val : ratRepToRat (ctx_denom c) = P.denom) :
    ∀ (x : Fin P.M) (q : Fin (P.M0 * P.M0 + P.M0 ^ P.q)) (a : Fin (2 * (P.q * P.N_buf))),
      encodeRatRep (tableEntryRep c x.1 q.1 a.1) =
        encodeRat (if a.1 < P.q * P.N_buf then
          (mainQuestionCostQ T P (x.1 / P.N_buf) q.1 (a.1 / P.N_buf) +
            bufCostQ P ⟨x.1 % P.N_buf, Nat.mod_lt _ P.N_buf_bounds.1⟩
              ⟨a.1 % P.N_buf, Nat.mod_lt _ P.N_buf_bounds.1⟩) / P.denom
          else P.P0 / P.denom) := by
  intro x q a
  have hcan := ratRepCanonical_tableEntryRep c x.1 q.1 a.1
  rw [← encodeRat_ratRepToRat_of_canonical hcan]
  refine congrArg encodeRat ?_
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hmainRaw_eq : ∀ mIdx (r : Fin 4), mainRawNat c mIdx r.1 = (mainRaw P mIdx r).1 := by
    intro mIdx r
    unfold mainRawNat mainRaw
    rw [hqEq, hlS]
    rfl
  have hmainSig_eq : ∀ mIdx (ℓ : Fin P.lSig),
      mainSigNat c mIdx ℓ.1 = (mainSig P mIdx ℓ).1 := by
    intro mIdx ℓ
    unfold mainSigNat mainSig
    rw [hqEq, hlS]
    rfl
  have hmainTag_eq : ∀ mIdx, mainTagNat c mIdx = (mainTag P mIdx).1 := by
    intro mIdx
    unfold mainTagNat mainTag
    rw [hqEq, hlS, hTEq]
  have hvalid_eq : ∀ pIdx : ℕ, isValidProbeNat c pIdx =
      isValidProbe P (natToTuple hM0_pos P.q pIdx) :=
    tableEntryRep_valid_eq P c hqEq hM0Eq hM0_pos hmainRaw_eq hmainTag_eq
  have hprobePsi_eq : ∀ pIdx, ratRepToRat (probePsiRep c pIdx) =
      probePsiQ T P (natToTuple hM0_pos P.q pIdx) :=
    tableEntryRep_probePsi_eq T P c hmW_T hnO_T hr_T hlP hcn_g hwords_c htt_c hrels_eq hmW
      hnO hlS hqEq hKEq hM0Eq hM0_pos hmainRaw_eq hmainSig_eq
  have hmainCost_eq : ∀ mainIdx qIdx actMain,
      ratRepToRat (mainQuestionCostRep c mainIdx qIdx actMain) =
        mainQuestionCostQ T P mainIdx qIdx actMain :=
    tableEntryRep_mainCost_eq T P c hlS hqEq hBEq hM0Eq hM0_pos heps_val hmainRaw_eq
      hmainSig_eq hvalid_eq hprobePsi_eq
  have hbufCost_eq : ∀ (y g : Fin P.N_buf),
      ratRepToRat (bufCostRep c y.1 g.1) = bufCostQ P y g := by
    intro y g
    unfold bufCostRep bufCostQ
    dsimp only [bufCostRep]
    rw [hNEq, hN0Eq, hHEq]
    split_ifs <;> simp [ratRepToRat]
  exact tableEntryRep_val_eq_of T P c hqEq hNEq hden_val hP0_val hmainCost_eq hbufCost_eq
    P.N_buf_bounds.1 x q a

private lemma tableEntryRep_dims_eq_params (T : PermTest) (D r0 rt : ℚ) :
    let c := makeCtx (ratToRatRep D) (ratToRatRep r0) (encodePermTest T) (ratToRatRep rt)
    let L := permTestToLossTable T D r0 rt
    cn_M (ctx_cn c) = L.X ∧
    cn_M0 (ctx_cn c) * cn_M0 (ctx_cn c) + cn_M0 (ctx_cn c) ^ cn_q (ctx_cn c) = L.Q ∧
    2 * (cn_q (ctx_cn c) * cn_N_buf (ctx_cn c)) = L.A := by
  intro c L
  have hf := decodePermTest_fields_of_encode T
  have hcn_eq : ctx_cn c = buildCompiledNums (ratToRatRep D) (ratToRatRep r0) T.numGens
      (T.words.map (List.map intToIntRep)) (opRelList T) (ratToRatRep rt) := by
    dsimp only [c, makeCtx, ctx_cn]
    rw [hf.1, hf.2.1]; rfl
  have hbp := buildCompiledNums_eq_params T D r0 rt
  rw [← hcn_eq] at hbp
  rcases hbp with ⟨_, _, _, _, hqEq, _, _, _, _, _, _, _, _, hNEq, _, hM0Eq, hMEq, _⟩
  refine ⟨hMEq, ?_, ?_⟩
  · rw [hM0Eq, hqEq]; rfl
  · rw [hqEq, hNEq]; rfl

private lemma tableEntryRep_ctx_vals (T : PermTest) (D r0 rt : ℚ)
    {P : CompilerParams} (hP : compilerParamsOf T D r0 rt = P) :
    let c := makeCtx (ratToRatRep D) (ratToRatRep r0) (encodePermTest T) (ratToRatRep rt)
    cn_g (ctx_cn c) = T.numGens ∧
    ctx_words c = T.words.map (List.map intToIntRep) ∧
    ctx_tt c = (List.range (2 ^ T.words.length)).map
      (fun m => T.accept (maskToBoolList T.words.length m)) ∧
    ctx_rels c = opRelList T ∧
    ratRepToRat (ctx_eps c) = P.eps ∧
    ratRepToRat (ctx_P0 c) = P.P0 ∧
    ratRepToRat (ctx_denom c) = P.denom := by
  intro c
  have hf := decodePermTest_fields_of_encode T
  have hrels_eq : ctx_rels c = opRelList T := by
    dsimp only [c, makeCtx, ctx_rels]
    rw [hf.1, hf.2.1]; rfl
  have hcn_eq : ctx_cn c = buildCompiledNums (ratToRatRep D) (ratToRatRep r0) T.numGens
      (T.words.map (List.map intToIntRep)) (opRelList T) (ratToRatRep rt) := by
    dsimp only [c, makeCtx, ctx_cn]
    rw [hf.1, hf.2.1]; rfl
  have hcn_g : cn_g (ctx_cn c) = T.numGens := by rw [hcn_eq]; rfl
  have hwords_c : ctx_words c = T.words.map (List.map intToIntRep) := by
    dsimp only [c, makeCtx, ctx_words]; exact hf.2.1
  have htt_c : ctx_tt c = (List.range (2 ^ T.words.length)).map
      (fun m => T.accept (maskToBoolList T.words.length m)) := by
    dsimp only [c, makeCtx, ctx_tt]; exact hf.2.2
  have hbp := buildCompiledNums_eq_params T D r0 rt
  rw [← hcn_eq, hP] at hbp
  rcases hbp with ⟨_, _, _, _, _, _, _, hepsEq, _, _, _, _, _, _, _, _, _, hP0Eq⟩
  have heps_val : ratRepToRat (ctx_eps c) = P.eps := by
    have : ctx_eps c = (false, 1, cn_epsInv (ctx_cn c)) := rfl
    rw [this, hepsEq]
    unfold CompilerParams.eps ratRepToRat
    have hpos : P.epsInv ≠ 0 := P.epsInv_pos.ne'
    simp [hpos]
  have hP0_val : ratRepToRat (ctx_P0 c) = P.P0 := by
    have : ctx_P0 c = (false, cn_P0_nat (ctx_cn c), 1) := rfl
    rw [this, hP0Eq]
    unfold CompilerParams.P0 ratRepToRat
    simp only [Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, Nat.cast_one, div_one]
  have hrt_eq : effRt r0 rt = P.rt := by rw [← hP]; rfl
  have hD_eq : effD D = P.D := by rw [← hP]; rfl
  have hden_val : ratRepToRat (ctx_denom c) = P.denom := by
    have : ctx_denom c = ratRepDiv (ratRepSub (ctx_P0 c)
        (effRtRep (ratToRatRep r0) (ratToRatRep rt))) (effDRep (ratToRatRep D)) := rfl
    rw [this, ratRepToRat_div, ratRepToRat_sub, hP0_val, ratRepToRat_effRtRep,
      ratRepToRat_effDRep]
    simp only [ratRepToRat_ratToRatRep]
    rw [hrt_eq, hD_eq]
    rfl
  exact ⟨hcn_g, hwords_c, htt_c, hrels_eq, heps_val, hP0_val, hden_val⟩

private lemma tableEntryRep_entry_eq_params (T : PermTest) (D r0 rt : ℚ) :
    let c := makeCtx (ratToRatRep D) (ratToRatRep r0) (encodePermTest T) (ratToRatRep rt)
    let L := permTestToLossTable T D r0 rt
    ∀ (x : Fin L.X) (q : Fin L.Q) (a : Fin L.A),
      encodeRatRep (tableEntryRep c x.1 q.1 a.1) = encodeRat (L.c x q a) := by
  intro c L x q a
  obtain ⟨P, hP⟩ : ∃ P : CompilerParams, compilerParamsOf T D r0 rt = P := ⟨_, rfl⟩
  have hX_eq : L.X = P.M := by rw [← hP]; exact permTestToLossTable_X T D r0 rt
  have hQ_eq : L.Q = P.M0 * P.M0 + P.M0 ^ P.q := by
    rw [← hP]; exact permTestToLossTable_Q T D r0 rt
  have hA_eq : L.A = 2 * (P.q * P.N_buf) := by
    rw [← hP]; exact permTestToLossTable_A T D r0 rt
  let x' : Fin P.M := Fin.cast hX_eq x
  let q' : Fin (P.M0 * P.M0 + P.M0 ^ P.q) := Fin.cast hQ_eq q
  let a' : Fin (2 * (P.q * P.N_buf)) := Fin.cast hA_eq a
  have hctx := tableEntryRep_ctx_vals T D r0 rt hP
  rcases hctx with ⟨hcn_g, hwords_c, htt_c, hrels_eq, heps_val, hP0_val, hden_val⟩
  have hf := decodePermTest_fields_of_encode T
  have hcn_eq : ctx_cn c = buildCompiledNums (ratToRatRep D) (ratToRatRep r0) T.numGens
      (T.words.map (List.map intToIntRep)) (opRelList T) (ratToRatRep rt) := by
    dsimp only [c, makeCtx, ctx_cn]
    rw [hf.1, hf.2.1]; rfl
  have hbp := buildCompiledNums_eq_params T D r0 rt
  rw [← hcn_eq, hP] at hbp
  rcases hbp with ⟨hmW, hnO, hlS, _hkP, hqEq, _hSaEq, hKEq, _hepsEq, hBEq, hTEq, _hs0Eq, _hhEq,
    hHEq, hNEq, hN0Eq, hM0Eq, _hMEq, _hP0Eq⟩
  have hmW_T : P.mWords = T.words.length := by rw [← hP]; rfl
  have hnO_T : P.nOps = totalOps T := by rw [← hP]; rfl
  have hr_T : P.numRels = (opRelList T).length := by rw [← hP]; rfl
  have hlP : P.lSig = 3 * (P.nOps - 1) + 1 := rfl
  rw [permTestToLossTable_c_eq T D r0 rt hP hX_eq hQ_eq hA_eq x q a]
  have hx_val : x.1 = x'.1 := (fin_val_cast hX_eq x).symm
  have hq_val : q.1 = q'.1 := (fin_val_cast hQ_eq q).symm
  have ha_val : a.1 = a'.1 := (fin_val_cast hA_eq a).symm
  rw [hx_val, hq_val, ha_val]
  exact tableEntryRep_eq_of_params T P c hmW_T hnO_T hr_T hlP hcn_g hwords_c htt_c hrels_eq
    hmW hnO hlS hqEq hKEq hBEq hTEq hHEq hNEq hN0Eq hM0Eq heps_val hP0_val hden_val x' q' a'

/-- Value equivalence between `tableEntryRep` on encoded `T` and `(permTestToLossTable T ...).c`. -/
lemma tableEntryRep_eq_permTestToLossTable (T : PermTest) (D r0 rt : ℚ) :
    let c := makeCtx (ratToRatRep D) (ratToRatRep r0) (encodePermTest T) (ratToRatRep rt)
    let L := permTestToLossTable T D r0 rt
    (cn_M (ctx_cn c) = L.X ∧
     cn_M0 (ctx_cn c) * cn_M0 (ctx_cn c) + cn_M0 (ctx_cn c) ^ cn_q (ctx_cn c) = L.Q ∧
     2 * (cn_q (ctx_cn c) * cn_N_buf (ctx_cn c)) = L.A) ∧
    ∀ (x : Fin L.X) (q : Fin L.Q) (a : Fin L.A),
      encodeRatRep (tableEntryRep c x.1 q.1 a.1) = encodeRat (L.c x q a) :=
  ⟨tableEntryRep_dims_eq_params T D r0 rt, tableEntryRep_entry_eq_params T D r0 rt⟩

lemma compilePermTestTableCode_eq (T : PermTest) (D r0 rt : ℚ) :
    compilePermTestTableCode (ratToRatRep D) (ratToRatRep r0) (encodePermTest T)
        (ratToRatRep rt) =
      encodeLossTable (permTestToLossTable T D r0 rt) := by
  unfold compilePermTestTableCode encodeLossTable
  dsimp only
  obtain ⟨⟨hX, hQ, hA⟩, hentry⟩ := tableEntryRep_eq_permTestToLossTable T D r0 rt
  rw [hX, hQ, hA]
  let L := permTestToLossTable T D r0 rt
  refine congrArg (fun lst => Nat.pair L.X (Nat.pair L.Q (Nat.pair L.A (encodeNatList lst)))) ?_
  have hfold_range : ∀ (m : ℕ) (g : ℕ → List ℕ) (g' : Fin m → List ℕ)
      (heq : ∀ i : Fin m, g i.1 = g' i),
      ((List.range m).map g).foldr (· ++ ·) [] =
        ((List.finRange m).map g').foldr (· ++ ·) [] := by
    intro m g g' heq
    have hfin : ((List.range m).map g) = ((List.finRange m).map g') := by
      refine List.ext_getElem (by simp) (fun i hi1 _ => ?_)
      have him : i < m := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
      exact heq ⟨i, him⟩
    rw [hfin]
  refine hfold_range L.X _ _ (fun x => ?_)
  refine hfold_range L.Q _ _ (fun q => ?_)
  refine List.ext_getElem (by simp) (fun i hi1 _ => ?_)
  have hiA : i < L.A := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  exact hentry x q ⟨i, hiA⟩

def compilePermTestTableCodeNat (dRep r0Rep : RatRep) (z : ℕ) : ℕ :=
  compilePermTestTableCode dRep r0Rep (Nat.unpair z).1
    ((decodeRatRep (Nat.unpair z).2).getD (false, 0, 1))

private lemma primrec_compilePermTestTableCodeNat (dRep r0Rep : RatRep) :
    Primrec (compilePermTestTableCodeNat dRep r0Rep) := by
  unfold compilePermTestTableCodeNat compilePermTestTableCode
  have h1 : Primrec (fun z : ℕ => (Nat.unpair z).1) := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec (fun z : ℕ => (decodeRatRep (Nat.unpair z).2).getD (false, 0, 1)) :=
    (Primrec.option_getD.comp primrec_decodeRatRep
      (Primrec.const (false, 0, 1) : Primrec (fun _ : ℕ => (false, 0, 1)))).comp
      (Primrec.snd.comp Primrec.unpair)
  have hc := (primrec_makeCtx dRep r0Rep).comp (h1.pair h2)
  have hcn := primrec_ctx_cn.comp hc
  have hX := primrec_cn_M.comp hcn
  have hM0 := primrec_cn_M0.comp hcn
  have hq := primrec_cn_q.comp hcn
  have hQ := Primrec.nat_add.comp (Primrec.nat_mul.comp hM0 hM0) (primrec_nat_pow.comp hM0 hq)
  have hA := Primrec.nat_mul.comp (Primrec.const 2 : Primrec (fun _ : ℕ => 2))
    (Primrec.nat_mul.comp hq (primrec_cn_N_buf.comp hcn))
  have hfold := primrec_compilePermTestEntries_of hc
  exact Primrec₂.natPair.comp hX (Primrec₂.natPair.comp hQ
    (Primrec₂.natPair.comp hA (primrec_encodeNatList.comp hfold)))

private lemma computable_compilePermTestTableCodeNat (dRep r0Rep : RatRep) :
    Computable (compilePermTestTableCodeNat dRep r0Rep) :=
  (primrec_compilePermTestTableCodeNat dRep r0Rep).to_comp

theorem permTestToLossTable_computable (D r0 : ℚ) (rt : ℕ → ℚ)
    (hrt : Computable (fun e => encodeRat (rt e)))
    (compile : ℕ → PermTest)
    (hcomp : mathlibComputableModel.ComputableEncodePermTest compile) :
    Computable (fun e => encodeLossTable (permTestToLossTable (compile e) D r0 (rt e))) := by
  have hnatPair : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
  have hpair : Computable (fun e => Nat.pair (encodePermTest (compile e)) (encodeRat (rt e))) :=
    hnatPair.comp hcomp hrt
  have hmain := (computable_compilePermTestTableCodeNat (ratToRatRep D) (ratToRatRep r0)).comp
    hpair
  refine hmain.of_eq (fun e => ?_)
  unfold compilePermTestTableCodeNat
  rw [Nat.unpair_pair, decodeRatRep_encodeRat]
  exact compilePermTestTableCode_eq (compile e) D r0 (rt e)

theorem permTestToLossTable_computable_const (D r0 rt : ℚ)
    (compile : ℕ → PermTest)
    (hcomp : mathlibComputableModel.ComputableEncodePermTest compile) :
    Computable (fun e => encodeLossTable (permTestToLossTable (compile e) D r0 rt)) :=
  permTestToLossTable_computable D r0 (fun _ => rt) (Computable.const _) compile hcomp

def permTestLF_Gprod (cn : CompiledNums) : ℕ :=
  ∏ ℓ ∈ Finset.range (cn_lSig cn), (1 + 2 ^ ℓ)

private lemma primrec_permTestLF_Gprod_of {α : Type*} [Primcodable α] {fcn : α → CompiledNums}
    (hcn : Primrec fcn) : Primrec (fun a => permTestLF_Gprod (fcn a)) := by
  unfold permTestLF_Gprod
  have hstep : Primrec₂ (fun (_ : α) (ℓ : ℕ) => 1 + 2 ^ ℓ) :=
    Primrec.nat_add.comp (Primrec.const 1 : Primrec (fun _ : α × ℕ => 1))
      (primrec_nat_pow.comp (Primrec.const 2 : Primrec (fun _ : α × ℕ => 2))
        (Primrec.snd : Primrec (fun p : α × ℕ => p.2)))
  exact primrec_prodRange (primrec_cn_lSig.comp hcn) hstep

def permTestLF_D1 (cn : CompiledNums) : ℕ :=
  (4 + cn_lSig cn) * cn_kPow cn + 16 * (cn_B cn + 1) + cn_Sa cn + cn_H_buf cn + 2

private lemma primrec_permTestLF_D1_of {α : Type*} [Primcodable α] {fcn : α → CompiledNums}
    (hcn : Primrec fcn) : Primrec (fun a => permTestLF_D1 (fcn a)) := by
  unfold permTestLF_D1
  have hl := primrec_cn_lSig.comp hcn
  have hk := primrec_cn_kPow.comp hcn
  have hB := primrec_cn_B.comp hcn
  have hSa := primrec_cn_Sa.comp hcn
  have hH := primrec_cn_H_buf.comp hcn
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.const 4 : Primrec (fun _ : α => 4)) hl) hk)
      (Primrec.nat_mul.comp (Primrec.const 16 : Primrec (fun _ : α => 16))
        (Primrec.nat_add.comp hB (Primrec.const 1 : Primrec (fun _ : α => 1)))))
    hSa) hH) (Primrec.const 2 : Primrec (fun _ : α => 2))

def permTestLF_E0 (cn : CompiledNums) : ℕ :=
  1 + cn_Sa cn * (cn_lSig cn + 5) + 4 * (2 * cn_B cn + cn_s0 cn / 8) +
    2 * cn_B cn * cn_q cn * (cn_lSig cn + 9)

private lemma primrec_permTestLF_E0_of {α : Type*} [Primcodable α] {fcn : α → CompiledNums}
    (hcn : Primrec fcn) : Primrec (fun a => permTestLF_E0 (fcn a)) := by
  unfold permTestLF_E0
  have hSa := primrec_cn_Sa.comp hcn
  have hl := primrec_cn_lSig.comp hcn
  have hB := primrec_cn_B.comp hcn
  have hs0 := primrec_cn_s0.comp hcn
  have hq := primrec_cn_q.comp hcn
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.const 1 : Primrec (fun _ : α => 1)) (Primrec.nat_mul.comp hSa
      (Primrec.nat_add.comp hl (Primrec.const 5 : Primrec (fun _ : α => 5)))))
    (Primrec.nat_mul.comp (Primrec.const 4 : Primrec (fun _ : α => 4)) (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2 : Primrec (fun _ : α => 2)) hB)
      (Primrec.nat_div.comp hs0 (Primrec.const 8 : Primrec (fun _ : α => 8))))))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2 : Primrec (fun _ : α => 2)) hB) hq)
      (Primrec.nat_add.comp hl (Primrec.const 9 : Primrec (fun _ : α => 9))))

def permTestLF_E2 (cn : CompiledNums) : ℕ :=
  permTestLF_E0 cn * (1 + 8 * cn_B cn + 4 * cn_B cn * cn_q cn)

private lemma primrec_permTestLF_E2_of {α : Type*} [Primcodable α] {fcn : α → CompiledNums}
    (hcn : Primrec fcn) : Primrec (fun a => permTestLF_E2 (fcn a)) := by
  unfold permTestLF_E2
  have hE0 := primrec_permTestLF_E0_of hcn
  have hB := primrec_cn_B.comp hcn
  have hq := primrec_cn_q.comp hcn
  exact Primrec.nat_mul.comp hE0 (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.const 1 : Primrec (fun _ : α => 1))
    (Primrec.nat_mul.comp (Primrec.const 8 : Primrec (fun _ : α => 8)) hB))
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4 : Primrec (fun _ : α => 4)) hB) hq))

def permTestLF_wordSum (words : List (List IntRep)) : ℕ :=
  sumRange words.length (fun r => 14 + 16 * (words.getD r []).length)

private lemma primrec_permTestLF_wordSum_of {α : Type*} [Primcodable α]
    {fw : α → List (List IntRep)} (hw : Primrec fw) :
    Primrec (fun a => permTestLF_wordSum (fw a)) := by
  unfold permTestLF_wordSum
  have hstep : Primrec₂ (fun (a : α) (r : ℕ) => 14 + 16 * ((fw a).getD r []).length) :=
    Primrec.nat_add.comp (Primrec.const 14 : Primrec (fun _ : α × ℕ => 14))
      (Primrec.nat_mul.comp (Primrec.const 16 : Primrec (fun _ : α × ℕ => 16))
        (Primrec.list_length.comp ((Primrec.list_getD ([] : List IntRep)).comp
          (hw.comp (Primrec.fst : Primrec (fun p : α × ℕ => p.1)))
          (Primrec.snd : Primrec (fun p : α × ℕ => p.2)))))
  exact primrec_sumRange (Primrec.list_length.comp hw) hstep

def permTestLF_mCoeff (cn : CompiledNums) : ℕ :=
  1 + cn_Sa cn * (cn_lSig cn + 3) + 2 * cn_B cn * cn_q cn * (cn_lSig cn + 7)

private lemma primrec_permTestLF_mCoeff_of {α : Type*} [Primcodable α] {fcn : α → CompiledNums}
    (hcn : Primrec fcn) : Primrec (fun a => permTestLF_mCoeff (fcn a)) := by
  unfold permTestLF_mCoeff
  have hSa := primrec_cn_Sa.comp hcn
  have hl := primrec_cn_lSig.comp hcn
  have hB := primrec_cn_B.comp hcn
  have hq := primrec_cn_q.comp hcn
  exact Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.const 1 : Primrec (fun _ : α => 1))
    (Primrec.nat_mul.comp hSa
      (Primrec.nat_add.comp hl (Primrec.const 3 : Primrec (fun _ : α => 3)))))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2 : Primrec (fun _ : α => 2)) hB) hq)
      (Primrec.nat_add.comp hl (Primrec.const 7 : Primrec (fun _ : α => 7))))

private lemma primrec_mul3_step_of {α : Type*} [Primcodable α]
    {fb fq fk1 fk2 fk3 fx : α → ℕ} (hb : Primrec fb) (hq : Primrec fq)
    (hk1 : Primrec fk1) (hk2 : Primrec fk2) (hk3 : Primrec fk3) (hx : Primrec fx) :
    Primrec (fun a => fx a + 2 * fb a * fq a * fk1 a * fk2 a * fk3 a * fx a) :=
  Primrec.nat_add.comp hx (Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2 : Primrec (fun _ : α => 2)) hb) hq) hk1) hk2) hk3)
    hx)

private lemma primrec_mul4_step_of {α : Type*} [Primcodable α]
    {fb fq fk1 fk2 fk3 fk4 fx : α → ℕ} (hb : Primrec fb) (hq : Primrec fq)
    (hk1 : Primrec fk1) (hk2 : Primrec fk2) (hk3 : Primrec fk3) (hk4 : Primrec fk4)
    (hx : Primrec fx) :
    Primrec (fun a => fx a + 2 * fb a * fq a * fk1 a * fk2 a * fk3 a * fk4 a * fx a) :=
  Primrec.nat_add.comp hx (Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 2 : Primrec (fun _ : α => 2)) hb) hq) hk1) hk2) hk3)
      hk4) hx)

private lemma primrec_eps_step_of {α : Type*} [Primcodable α]
    {fb fq fe fx : α → ℕ} (hb : Primrec fb) (hq : Primrec fq) (he : Primrec fe)
    (hx : Primrec fx) :
    Primrec (fun a => fx a + 2 * fb a * fq a * 2 * fx a * fe a) :=
  Primrec.nat_add.comp hx (Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.const 2 : Primrec (fun _ : α => 2)) hb) hq)
      (Primrec.const 2 : Primrec (fun _ : α => 2))) hx) he)

def permTestLF_m1 (cn : CompiledNums) : ℕ :=
  let mC := permTestLF_mCoeff cn
  mC + 2 * cn_B cn * cn_q cn * (100000 * cn_q cn ^ 2) * 4 * cn_q cn * mC

private lemma primrec_permTestLF_m1_of {α : Type*} [Primcodable α] {fcn : α → CompiledNums}
    (hcn : Primrec fcn) : Primrec (fun a => permTestLF_m1 (fcn a)) := by
  unfold permTestLF_m1
  dsimp only [permTestLF_m1]
  have hB := primrec_cn_B.comp hcn
  have hq := primrec_cn_q.comp hcn
  have hCd := Primrec.nat_mul.comp (Primrec.const 100000 : Primrec (fun _ : α => 100000))
    (primrec_nat_pow.comp hq (Primrec.const 2 : Primrec (fun _ : α => 2)))
  exact primrec_mul3_step_of hB hq hCd (Primrec.const 4 : Primrec (fun _ : α => 4)) hq
    (primrec_permTestLF_mCoeff_of hcn)

def permTestLF_m2 (cn : CompiledNums) : ℕ :=
  let m1 := permTestLF_m1 cn
  m1 + 2 * cn_B cn * cn_q cn * cn_lSig cn * permTestLF_Gprod cn * 8 * cn_q cn * m1

private lemma primrec_permTestLF_m2_of {α : Type*} [Primcodable α] {fcn : α → CompiledNums}
    (hcn : Primrec fcn) : Primrec (fun a => permTestLF_m2 (fcn a)) := by
  unfold permTestLF_m2
  dsimp only [permTestLF_m2]
  exact primrec_mul4_step_of (primrec_cn_B.comp hcn) (primrec_cn_q.comp hcn)
    (primrec_cn_lSig.comp hcn) (primrec_permTestLF_Gprod_of hcn)
    (Primrec.const 8 : Primrec (fun _ : α => 8)) (primrec_cn_q.comp hcn)
    (primrec_permTestLF_m1_of hcn)

def permTestLF_m3 (cn : CompiledNums) : ℕ :=
  let m2 := permTestLF_m2 cn
  m2 + 2 * cn_B cn * cn_q cn * 2 * m2 * cn_epsInv cn

private lemma primrec_permTestLF_m3_of {α : Type*} [Primcodable α] {fcn : α → CompiledNums}
    (hcn : Primrec fcn) : Primrec (fun a => permTestLF_m3 (fcn a)) := by
  unfold permTestLF_m3
  dsimp only [permTestLF_m3]
  exact primrec_eps_step_of (primrec_cn_B.comp hcn) (primrec_cn_q.comp hcn)
    (primrec_cn_epsInv.comp hcn) (primrec_permTestLF_m2_of hcn)

def permTestLF_m4 (cn : CompiledNums) : ℕ :=
  let m3 := permTestLF_m3 cn
  m3 + 2 * cn_B cn * cn_q cn * 2 * m3 * cn_epsInv cn

private lemma primrec_permTestLF_m4_of {α : Type*} [Primcodable α] {fcn : α → CompiledNums}
    (hcn : Primrec fcn) : Primrec (fun a => permTestLF_m4 (fcn a)) := by
  unfold permTestLF_m4
  dsimp only [permTestLF_m4]
  exact primrec_eps_step_of (primrec_cn_B.comp hcn) (primrec_cn_q.comp hcn)
    (primrec_cn_epsInv.comp hcn) (primrec_permTestLF_m3_of hcn)

def permTestLF_Lstar (cn : CompiledNums) (words : List (List IntRep)) : RatRep :=
  ratRepMax (false, 1, 1) (ratRepMul
    (ratRepAdd (false, 2, 1) (false, permTestLF_wordSum words, 1))
    (false, permTestLF_m4 cn * cn_epsInv cn, 1))

private lemma primrec_permTestLF_Lstar_of {α : Type*} [Primcodable α]
    {fcn : α → CompiledNums} {fw : α → List (List IntRep)}
    (hcn : Primrec fcn) (hw : Primrec fw) :
    Primrec (fun a => permTestLF_Lstar (fcn a) (fw a)) := by
  unfold permTestLF_Lstar
  have hm4 := primrec_permTestLF_m4_of hcn
  have heps := primrec_cn_epsInv.comp hcn
  have hws := primrec_permTestLF_wordSum_of hw
  exact primrec_ratRepMax.comp (Primrec.const (false, 1, 1) : Primrec (fun _ : α => (false, 1, 1)))
    (primrec_ratRepMul.comp
      (primrec_ratRepAdd.comp (Primrec.const (false, 2, 1) : Primrec (fun _ : α => (false, 2, 1)))
        ((Primrec.const false : Primrec (fun _ : α => false)).pair
          (hws.pair (Primrec.const 1 : Primrec (fun _ : α => 1)))))
      ((Primrec.const false : Primrec (fun _ : α => false)).pair
        ((Primrec.nat_mul.comp hm4 heps).pair (Primrec.const 1 : Primrec (fun _ : α => 1)))))

def permTestLF_u0Inv (cn : CompiledNums) (r0' : RatRep) : RatRep :=
  let d1 := permTestLF_D1 cn
  let u0a := ratRepDiv (false, 4 * (5 + 4 * d1), 1) r0'
  let u0b := ratRepDiv (false, 16 * d1 * permTestLF_E0 cn, 1) r0'
  ratRepMax (false, 1, 1) (ratRepMax u0a u0b)

private lemma primrec_permTestLF_u0Inv_of {α : Type*} [Primcodable α]
    {fcn : α → CompiledNums} {fr : α → RatRep} (hcn : Primrec fcn) (hr : Primrec fr) :
    Primrec (fun a => permTestLF_u0Inv (fcn a) (fr a)) := by
  unfold permTestLF_u0Inv
  dsimp only [permTestLF_u0Inv]
  have hD1 := primrec_permTestLF_D1_of hcn
  have hE0 := primrec_permTestLF_E0_of hcn
  have hu0a := primrec_ratRepDiv.comp ((Primrec.const false : Primrec (fun _ : α => false)).pair
    ((Primrec.nat_mul.comp (Primrec.const 4 : Primrec (fun _ : α => 4))
      (Primrec.nat_add.comp (Primrec.const 5 : Primrec (fun _ : α => 5))
        (Primrec.nat_mul.comp (Primrec.const 4 : Primrec (fun _ : α => 4)) hD1))).pair
      (Primrec.const 1 : Primrec (fun _ : α => 1)))) hr
  have hu0b := primrec_ratRepDiv.comp ((Primrec.const false : Primrec (fun _ : α => false)).pair
    ((Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 16 : Primrec (fun _ : α => 16)) hD1) hE0).pair
      (Primrec.const 1 : Primrec (fun _ : α => 1)))) hr
  exact primrec_ratRepMax.comp (Primrec.const (false, 1, 1) : Primrec (fun _ : α => (false, 1, 1)))
    (primrec_ratRepMax.comp hu0a hu0b)

def permTestLF_cInv (cn : CompiledNums) (r0' : RatRep) : RatRep :=
  ratRepDiv (false, 8 * permTestLF_D1 cn, 1) r0'

private lemma primrec_permTestLF_cInv_of {α : Type*} [Primcodable α]
    {fcn : α → CompiledNums} {fr : α → RatRep} (hcn : Primrec fcn) (hr : Primrec fr) :
    Primrec (fun a => permTestLF_cInv (fcn a) (fr a)) := by
  unfold permTestLF_cInv
  have hD1 := primrec_permTestLF_D1_of hcn
  exact primrec_ratRepDiv.comp ((Primrec.const false : Primrec (fun _ : α => false)).pair
    ((Primrec.nat_mul.comp (Primrec.const 8 : Primrec (fun _ : α => 8)) hD1).pair
      (Primrec.const 1 : Primrec (fun _ : α => 1)))) hr

def permTestLF_body (cn : CompiledNums) (words : List (List IntRep))
    (r0' : RatRep) : RatRep :=
  ratRepMax (false, 1, 1) (ratRepMax (permTestLF_u0Inv cn r0')
    (ratRepMul (ratRepMul (permTestLF_Lstar cn words) (false, permTestLF_E2 cn, 1))
      (permTestLF_cInv cn r0')))

private lemma primrec_permTestLF_body_of {α : Type*} [Primcodable α]
    {fcn : α → CompiledNums} {fw : α → List (List IntRep)} {fr : α → RatRep}
    (hcn : Primrec fcn) (hw : Primrec fw) (hr : Primrec fr) :
    Primrec (fun a => permTestLF_body (fcn a) (fw a) (fr a)) := by
  unfold permTestLF_body
  have hu0 := primrec_permTestLF_u0Inv_of hcn hr
  have hLs := primrec_permTestLF_Lstar_of hcn hw
  have hE2 := primrec_permTestLF_E2_of hcn
  have hcInv := primrec_permTestLF_cInv_of hcn hr
  exact primrec_ratRepMax.comp (Primrec.const (false, 1, 1) : Primrec (fun _ : α => (false, 1, 1)))
    (primrec_ratRepMax.comp hu0 (primrec_ratRepMul.comp (primrec_ratRepMul.comp hLs
      ((Primrec.const false : Primrec (fun _ : α => false)).pair
        (hE2.pair (Primrec.const 1 : Primrec (fun _ : α => 1))))) hcInv))

def permTestLFRep (dRep r0Rep : RatRep) (xCode : ℕ) : RatRep :=
  let c := makeCtx dRep r0Rep xCode (effR0Rep r0Rep)
  permTestLF_body (ctx_cn c) (ctx_words c) (effR0Rep r0Rep)

private lemma permTestLFRep_eq (T : PermTest) (D r0 : ℚ) :
    encodeRatRep (permTestLFRep (ratToRatRep D) (ratToRatRep r0) (encodePermTest T)) =
      encodeRat (permTestLF T D r0) := by
  obtain ⟨P, hP⟩ : ∃ P : CompilerParams, compilerParamsOf T D r0 (effR0 r0) = P := ⟨_, rfl⟩
  have hf := decodePermTest_fields_of_encode T
  have hbp := buildCompiledNums_eq_params T D r0 (effR0 r0)
  rw [hP] at hbp
  have hrep_eq : ratRepToRat (permTestLFRep (ratToRatRep D) (ratToRatRep r0)
      (encodePermTest T)) = permTestLF T D r0 := by
    unfold permTestLFRep permTestLF_body permTestLF_Lstar permTestLF_u0Inv permTestLF_cInv
    unfold permTestLF_E2 permTestLF_m4 permTestLF_m3 permTestLF_m2 permTestLF_m1
    unfold permTestLF_D1 permTestLF_E0 permTestLF_mCoeff permTestLF_wordSum permTestLF_Gprod
    unfold permTestLF
    rw [hP]
    have hcn_eq : ctx_cn (makeCtx (ratToRatRep D) (ratToRatRep r0) (encodePermTest T)
        (effR0Rep (ratToRatRep r0))) =
        buildCompiledNums (ratToRatRep D) (ratToRatRep r0) T.numGens
          (T.words.map (List.map intToIntRep)) (opRelList T) (ratToRatRep (effR0 r0)) := by
      have hcan : ratRepCanonical (effR0Rep (ratToRatRep r0)) = true := by
        unfold effR0Rep
        split_ifs
        · exact ratRepCanonical_normRatRep _ _ _
        · rfl
      have hr_val : ratRepToRat (effR0Rep (ratToRatRep r0)) = effR0 r0 := by
        rw [ratRepToRat_effR0Rep, ratRepToRat_ratToRatRep]
      have he := encodeRat_ratRepToRat_of_canonical hcan
      rw [hr_val, encodeRat_eq_encodeRatRep] at he
      have hd := congrArg decodeRatRep he
      have hd1 := decodeRatRep_encodeRatRep_of_canonical hcan
      have hd2 : decodeRatRep (encodeRatRep (ratToRatRep (effR0 r0))) =
          some (ratToRatRep (effR0 r0)) := by
        rw [← encodeRat_eq_encodeRatRep]
        exact decodeRatRep_encodeRat (effR0 r0)
      rw [hd1, hd2] at hd
      have h_eff2 := Option.some.inj hd.symm
      dsimp only [makeCtx, ctx_cn]
      rw [hf.1, hf.2.1, h_eff2]
      rfl
    dsimp only
    rw [hcn_eq]
    rcases hbp with ⟨hmW, hnO, hlS, hkP, hqEq, hSaEq, hKEq, hepsEq, hBEq, hTEq, hs0Eq, hhEq,
      hHEq, hNEq, hN0Eq, hM0Eq, hMEq, hP0Eq⟩
    have hws_eq : sumRange (ctx_words (makeCtx (ratToRatRep D) (ratToRatRep r0)
        (encodePermTest T) (effR0Rep (ratToRatRep r0)))).length
        (fun r => 14 + 16 * ((ctx_words (makeCtx (ratToRatRep D) (ratToRatRep r0)
          (encodePermTest T) (effR0Rep (ratToRatRep r0)))).getD r []).length) =
        ∑ r : Fin T.words.length, (14 + 16 * (T.words[r]).length) := by
      have hw1 : ctx_words (makeCtx (ratToRatRep D) (ratToRatRep r0) (encodePermTest T)
          (effR0Rep (ratToRatRep r0))) = T.words.map (List.map intToIntRep) := by
        dsimp only [makeCtx, ctx_words]; rw [hf.2.1]
      rw [hw1]
      have hsum_rng : ∀ (n : ℕ) (f : ℕ → ℕ), sumRange n f = ∑ i ∈ Finset.range n, f i := by
        intro n f; unfold sumRange; induction n with
        | zero => simp
        | succ k ih => rw [List.range_succ, List.map_append, List.sum_append,
            Finset.sum_range_succ, ih]; simp
      rw [hsum_rng, List.length_map, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem r.2]
      simp
    have hGprod_eq : (∏ ℓ ∈ Finset.range P.lSig, (1 + 2 ^ ℓ)) = P.Gprod := rfl
    have hr0_eq : effR0 r0 = P.r0 := by rw [← hP]; rfl
    rw [hlS, hkP, hqEq, hSaEq, hBEq, hs0Eq, hHEq, hepsEq, hws_eq]
    rw [ratRepToRat_max, ratRepToRat_max, ratRepToRat_mul, ratRepToRat_mul,
      ratRepToRat_max, ratRepToRat_max, ratRepToRat_div, ratRepToRat_div,
      ratRepToRat_div, ratRepToRat_max, ratRepToRat_mul, ratRepToRat_add,
      ratRepToRat_effR0Rep, ratRepToRat_ratToRatRep]
    simp only [ratRepToRat, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, Nat.cast_one,
      div_one, hGprod_eq, hr0_eq]
    push_cast
    rfl
  have hcan_lf : ratRepCanonical (permTestLFRep (ratToRatRep D) (ratToRatRep r0)
      (encodePermTest T)) = true := by
    unfold permTestLFRep permTestLF_body
    dsimp only [permTestLFRep, permTestLF_body]
    rw [ratRepMax]
    split_ifs <;> exact ratRepCanonical_normRatRep _ _ _
  rw [← encodeRat_ratRepToRat_of_canonical hcan_lf, hrep_eq]

theorem permTestLF_computable (D r0 : ℚ) (compile : ℕ → PermTest)
    (hcomp : mathlibComputableModel.ComputableEncodePermTest compile) :
    Computable (fun e => encodeRat (permTestLF (compile e) D r0)) := by
  have hprim : Primrec
      (fun x : ℕ => encodeRatRep (permTestLFRep (ratToRatRep D) (ratToRatRep r0) x)) := by
    refine primrec_encodeRatRep.comp ?_
    unfold permTestLFRep
    dsimp only [permTestLFRep]
    have hr0' : Primrec (fun _ : ℕ => effR0Rep (ratToRatRep r0)) :=
      Primrec.const (effR0Rep (ratToRatRep r0))
    have hc := (primrec_makeCtx (ratToRatRep D) (ratToRatRep r0)).comp
      (Primrec.id.pair hr0')
    exact primrec_permTestLF_body_of (primrec_ctx_cn.comp hc) (primrec_ctx_words.comp hc) hr0'
  exact (hprim.to_comp.comp hcomp).of_eq (fun e => permTestLFRep_eq (compile e) D r0)

end PermTestCompiler

end UMT2
