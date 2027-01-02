/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import EMFFUnified.AxiomSlotTheoryB

/-!
# Bridge B-08: Continuous `U(1)` to Cyclic `C_M` Greedy Tie-Margin Stability & Sharp Witness
(`EMFFUnified/BridgeB08TieMargin.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-06
(`modules/GUT_06_oc02_theory_b_interface.md` §3, `certificates/check_gut06_b08_tie_margin.py`):
1. **Abstract Margin-Separated Tie-Stability (`Section 1`)**:
   Whenever a unique maximizer `iStar ∈ U` enjoys strict tie margin `γ > 2 * ε` against every
   competing candidate under uniform per-column score perturbation `|scoreHat i - score i| ≤ ε`,
   the greedy `argmax` set is invariant (`argmaxSet U scoreHat = argmaxSet U score = {iStar}`),
   eliminating all adversarial ties, and full depth-`k` greedy trajectories agree path-by-path
   with total surrogate evaluation error bounded by `k * ε`.
2. **Exact Finite-Group `C_M` Haar Insertion (`Section 2`)**:
   Specializes `ε = epsHaar M L_{θ,2} = (π² / (8 M²)) L_{θ,2}` to yield the sharp stability
   condition `γ_tie > (π² / (4 M²)) L_{θ,2}` (connected directly to `B08TieMarginGuard`),
   common-phase difference tightening `γ_tie > (π² / (8 M²)) L_{Δ,θ}`, and exact boundary
   sharpness (counterexample perturbation at `γ ≤ (π² / (4 M²)) L_{θ,2}`).
   *(Strictly scoped to per-column i.i.d. `U(1)` phase randomization / pairwise difference
   curvature `L_{Δ,θ}`, honoring Museum Exhibit `M-034B`: shared global carrier phase induces
   pilot-payload coupling `δ_0 > 0` and requires joint-orbit posteriors.)*
3. **Sharp Multi-Step Bayesian Posterior TV Algebraic Kernel (`Section 3`)**:
   Proves the dimension-free sharp upper bound
   `ρ p / (ρ p + (1 - p)) - p ≤ (√ρ - 1) / (√ρ + 1)` for all `ρ ≥ 1, p ∈ [0, 1]`, with exact
   attainment at `p* = 1 / (√ρ + 1)` (the algebraic core of Lemma B08-2b).
4. **Formalized Exact Rational Witness 1 (`Section 4`)**:
   Certifies the `m = 4, n_col = 3, k_read = 2, δ_0 = 0` exact BEC macroscopic collapse witness
   (`e_1 = 7/20, e_{2a} = e_{2b} = 27/40, e_3 = 9/25`): exact zero root tie margin
   `I({1}) = I({2}) = 13/20 > I({3}) = 16/25` bits, optimal two-step gain `O_opt = 129/100` bits,
   flipped two-step gain `G_collapsed = 871/800` bits, macroscopic drop `161/800` bits
   (`(161/800) ln 2` nats), exact collapsed ratio `871/1032`, and limiting `3/4` family.

Formalized cleanly under standard Lean foundations only (no unfinished proofs, no custom
postulates, no kernel-bypassing tactics).
-/

@[expose] public section

namespace EMFFUnified.BridgeB08

open scoped BigOperators
open EMFFUnified.TheoryB

/-! ## Section 1: Abstract Tie-Margin Preservation & Multi-Step Greedy Path Invariance -/

section AbstractTieStability

variable {Idx Hist : Type*}

/-- Exact greedy `argmax` set of a score function over a finite candidate set `U`. -/
def argmaxSet (U : Finset Idx) (score : Idx → ℝ) : Set Idx :=
  { i | i ∈ U ∧ ∀ j ∈ U, score j ≤ score i }

/-- Candidate `iStar ∈ U` is separated from all other candidates in `U` by strict tie margin `γ`. -/
def HasStrictTieMargin (U : Finset Idx) (score : Idx → ℝ) (iStar : Idx) (γ : ℝ) : Prop :=
  iStar ∈ U ∧ ∀ j ∈ U, j ≠ iStar → score j + γ ≤ score iStar

/-- **Theorem 1a (`b08_abstract_step_argmax_invariant`)**:
If `iStar ∈ U` has strict tie margin `γ` under `score`, uniform per-candidate perturbation obeys
`|scoreHat i - score i| ≤ ε` on `U`, and `2 * ε < γ`, then:
1. Every competing candidate `j ≠ iStar` in `U` is strictly beaten under `scoreHat`;
2. `argmaxSet U score = {iStar}`;
3. `argmaxSet U scoreHat = {iStar}`;
4. Consequently, `argmaxSet U scoreHat = argmaxSet U score` (exact argmax set invariance). -/
theorem b08_abstract_step_argmax_invariant
    (U : Finset Idx) (score scoreHat : Idx → ℝ) (iStar : Idx) (γ ε : ℝ)
    (hmargin : HasStrictTieMargin U score iStar γ)
    (hpert : ∀ i ∈ U, |scoreHat i - score i| ≤ ε)
    (hγ : 2 * ε < γ) :
    (∀ j ∈ U, j ≠ iStar → scoreHat j < scoreHat iStar) ∧
    argmaxSet U score = {iStar} ∧
    argmaxSet U scoreHat = {iStar} ∧
    argmaxSet U scoreHat = argmaxSet U score := by
  have hiU : iStar ∈ U := hmargin.1
  have hε_nn : 0 ≤ ε := le_trans (abs_nonneg (scoreHat iStar - score iStar)) (hpert iStar hiU)
  have hγ_pos : 0 < γ := by linarith
  have hstrict_hat : ∀ j ∈ U, j ≠ iStar → scoreHat j < scoreHat iStar := by
    intro j hjU hne
    have hsep : score j + γ ≤ score iStar := hmargin.2 j hjU hne
    have hbest : score iStar - ε ≤ scoreHat iStar := by
      linarith [(abs_le.mp (hpert iStar hiU)).1]
    have halt : scoreHat j ≤ score j + ε := by
      linarith [(abs_le.mp (hpert j hjU)).2]
    linarith
  have hargmax_true : argmaxSet U score = {iStar} := by
    ext x
    simp only [argmaxSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxU, hxmax⟩
      by_contra hne
      have hsep : score x + γ ≤ score iStar := hmargin.2 x hxU hne
      have hge : score iStar ≤ score x := hxmax iStar hiU
      linarith
    · intro hx
      rw [hx]
      refine ⟨hiU, fun j hjU => ?_⟩
      by_cases hji : j = iStar
      · subst hji; exact le_refl _
      · have hsep := hmargin.2 j hjU hji
        linarith
  have hargmax_hat : argmaxSet U scoreHat = {iStar} := by
    ext x
    simp only [argmaxSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxU, hxmax⟩
      by_contra hne
      have hlt : scoreHat x < scoreHat iStar := hstrict_hat x hxU hne
      have hge : scoreHat iStar ≤ scoreHat x := hxmax iStar hiU
      linarith
    · intro hx
      rw [hx]
      refine ⟨hiU, fun j hjU => ?_⟩
      by_cases hji : j = iStar
      · subst hji; exact le_refl _
      · exact (hstrict_hat j hjU hji).le
  exact ⟨hstrict_hat, hargmax_true, hargmax_hat, hargmax_hat.trans hargmax_true.symm⟩

/-- Deterministic greedy history rollout of depth `t` starting from root history `h0`. -/
def greedyTrace (step : Hist → Idx → Hist) (pick : Hist → Idx) (h0 : Hist) : ℕ → Hist
  | 0 => h0
  | t + 1 => step (greedyTrace step pick h0 t) (pick (greedyTrace step pick h0 t))

/-- **Theorem 1b (`b08_multistep_greedy_path_invariant`)**:
Suppose along the first `k` steps of the true greedy rollout starting from `h0`, every visited
history `h_t` satisfies strict tie margin `γ > 2 * ε` for `pickTrue h_t` and uniform perturbation
`|scoreHat h_t i - score h_t i| ≤ ε` on `unread h_t`. Then **every** adversarial legal greedy
selector `pickHat` obeying `pickHat h ∈ argmaxSet (unread h) (scoreHat h)` produces:
1. Identical histories `traceHat t = traceTrue t` for all `t ≤ k`;
2. Identical column selections `pickHat (traceHat t) = pickTrue (traceTrue t)` for all `t < k`;
3. Surrogate cumulative gain discrepancy bounded by `(k : ℝ) * ε`. -/
theorem b08_multistep_greedy_path_invariant
    (step : Hist → Idx → Hist)
    (unread : Hist → Finset Idx)
    (score scoreHat : Hist → Idx → ℝ)
    (pickTrue pickHat : Hist → Idx)
    (h0 : Hist) (k : ℕ) (γ ε : ℝ)
    (_hε_nn : 0 ≤ ε)
    (hγ : 2 * ε < γ)
    (hhat_legal : ∀ h, pickHat h ∈ argmaxSet (unread h) (scoreHat h))
    (hpath_margin : ∀ t < k,
      HasStrictTieMargin (unread (greedyTrace step pickTrue h0 t))
        (score (greedyTrace step pickTrue h0 t))
        (pickTrue (greedyTrace step pickTrue h0 t)) γ)
    (hpath_pert : ∀ t < k, ∀ i ∈ unread (greedyTrace step pickTrue h0 t),
      |scoreHat (greedyTrace step pickTrue h0 t) i -
        score (greedyTrace step pickTrue h0 t) i| ≤ ε) :
    (∀ t ≤ k, greedyTrace step pickHat h0 t = greedyTrace step pickTrue h0 t) ∧
    (∀ t < k,
      pickHat (greedyTrace step pickHat h0 t) = pickTrue (greedyTrace step pickTrue h0 t)) ∧
    |∑ t ∈ Finset.range k,
        scoreHat (greedyTrace step pickHat h0 t) (pickHat (greedyTrace step pickHat h0 t)) -
      ∑ t ∈ Finset.range k,
        score (greedyTrace step pickTrue h0 t) (pickTrue (greedyTrace step pickTrue h0 t))| ≤
      (k : ℝ) * ε := by
  have hpick_eq_on_true : ∀ t < k,
      pickHat (greedyTrace step pickTrue h0 t) = pickTrue (greedyTrace step pickTrue h0 t) := by
    intro t ht
    set h := greedyTrace step pickTrue h0 t
    have hinv := b08_abstract_step_argmax_invariant
      (unread h) (score h) (scoreHat h) (pickTrue h) γ ε (hpath_margin t ht) (hpath_pert t ht) hγ
    have hmem : pickHat h ∈ ({pickTrue h} : Set Idx) := by
      rw [← hinv.2.2.1]
      exact hhat_legal h
    exact Set.mem_singleton_iff.mp hmem
  have htrace_eq : ∀ t ≤ k,
      greedyTrace step pickHat h0 t = greedyTrace step pickTrue h0 t := by
    intro t
    induction t with
    | zero =>
      intro _
      rfl
    | succ t ih =>
      intro hts
      have ht_lt : t < k := Nat.lt_of_succ_le hts
      have hprev : greedyTrace step pickHat h0 t = greedyTrace step pickTrue h0 t :=
        ih (Nat.le_of_lt ht_lt)
      simp only [greedyTrace, hprev, hpick_eq_on_true t ht_lt]
  have hpick_eq : ∀ t < k,
      pickHat (greedyTrace step pickHat h0 t) = pickTrue (greedyTrace step pickTrue h0 t) := by
    intro t ht
    rw [htrace_eq t (Nat.le_of_lt ht)]
    exact hpick_eq_on_true t ht
  have hgain_err :
      |∑ t ∈ Finset.range k,
          scoreHat (greedyTrace step pickHat h0 t) (pickHat (greedyTrace step pickHat h0 t)) -
        ∑ t ∈ Finset.range k,
          score (greedyTrace step pickTrue h0 t) (pickTrue (greedyTrace step pickTrue h0 t))| ≤
        (k : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    have htri :
        |∑ t ∈ Finset.range k,
            (scoreHat (greedyTrace step pickHat h0 t) (pickHat (greedyTrace step pickHat h0 t)) -
              score (greedyTrace step pickTrue h0 t) (pickTrue (greedyTrace step pickTrue h0 t)))| ≤
          ∑ t ∈ Finset.range k,
            |scoreHat (greedyTrace step pickHat h0 t) (pickHat (greedyTrace step pickHat h0 t)) -
              score (greedyTrace step pickTrue h0 t) (pickTrue (greedyTrace step pickTrue h0 t))| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ t ∈ Finset.range k,
        |scoreHat (greedyTrace step pickHat h0 t) (pickHat (greedyTrace step pickHat h0 t)) -
          score (greedyTrace step pickTrue h0 t) (pickTrue (greedyTrace step pickTrue h0 t))| ≤ ε := by
      intro t ht_mem
      have ht : t < k := Finset.mem_range.mp ht_mem
      rw [htrace_eq t (Nat.le_of_lt ht), hpick_eq_on_true t ht]
      exact hpath_pert t ht (pickTrue (greedyTrace step pickTrue h0 t)) (hpath_margin t ht).1
    have hsum_le :
        ∑ t ∈ Finset.range k,
          |scoreHat (greedyTrace step pickHat h0 t) (pickHat (greedyTrace step pickHat h0 t)) -
            score (greedyTrace step pickTrue h0 t) (pickTrue (greedyTrace step pickTrue h0 t))| ≤
          ∑ _t ∈ Finset.range k, ε :=
      Finset.sum_le_sum hterm
    have hconst : ∑ _t ∈ Finset.range k, ε = (k : ℝ) * ε := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  exact ⟨htrace_eq, hpick_eq, hgain_err⟩

end AbstractTieStability

/-! ## Section 2: Exact `U(1) → C_M` Haar Discretization Insertion & Sharpness -/

section CyclicHaarInsertion

variable {Idx Hist : Type*}

/-- Sharp single-column Law I cyclic Haar discretization bound `ε_Haar(M, L_{θ,2}) = (π² / (8 M²)) L_{θ,2}`. -/
noncomputable def epsHaar (mHaar : ℕ) (lTheta2 : ℝ) : ℝ :=
  (Real.pi ^ 2 / (8 * (mHaar : ℝ) ^ 2)) * lTheta2

/-- Sharp pairwise tie-margin threshold `(π² / (4 M²)) L_{θ,2} = 2 * ε_Haar(M, L_{θ,2})`. -/
noncomputable def pairHaarThreshold (mHaar : ℕ) (lTheta2 : ℝ) : ℝ :=
  (Real.pi ^ 2 / (4 * (mHaar : ℝ) ^ 2)) * lTheta2

/-- Exact algebraic doubling identity `2 * epsHaar M L = pairHaarThreshold M L`. -/
lemma two_mul_epsHaar (mHaar : ℕ) (lTheta2 : ℝ) :
    2 * epsHaar mHaar lTheta2 = pairHaarThreshold mHaar lTheta2 := by
  unfold epsHaar pairHaarThreshold
  ring

/-- Nonnegativity of `epsHaar` when `0 ≤ lTheta2`. -/
lemma epsHaar_nonneg (mHaar : ℕ) (lTheta2 : ℝ) (hl : 0 ≤ lTheta2) :
    0 ≤ epsHaar mHaar lTheta2 := by
  unfold epsHaar
  positivity

/-- **Theorem 2a (`b08_cm_haar_step_argmax_invariant`)**:
Direct insertion of `B08TieMarginGuard` (`(π² / (4 M²)) L_{θ,2} < γ_tie^{min}`) into the abstract
tie-margin theorem guarantees exact greedy `argmax` set invariance under `C_M` discretization. -/
theorem b08_cm_haar_step_argmax_invariant
    (g : B08TieMarginGuard)
    (U : Finset Idx) (scoreU1 scoreCM : Idx → ℝ) (iStar : Idx)
    (hmargin : HasStrictTieMargin U scoreU1 iStar g.gammaTieMin)
    (hhaar : ∀ i ∈ U, |scoreCM i - scoreU1 i| ≤ epsHaar g.mHaar g.lTheta2) :
    argmaxSet U scoreCM = {iStar} ∧ argmaxSet U scoreCM = argmaxSet U scoreU1 := by
  have h2lt : 2 * epsHaar g.mHaar g.lTheta2 < g.gammaTieMin := by
    rw [two_mul_epsHaar]
    exact g.hmargin_gt
  have hres := b08_abstract_step_argmax_invariant
    U scoreU1 scoreCM iStar g.gammaTieMin (epsHaar g.mHaar g.lTheta2) hmargin hhaar h2lt
  exact ⟨hres.2.2.1, hres.2.2.2⟩

/-- **Theorem 2b (`b08_cm_haar_multistep_preservation`)**:
Under `B08TieMarginGuard`, full depth-`kRead` greedy path invariance and surrogate gain control
`|G_hat^{C_M} - G^{U(1)}| ≤ kRead * epsHaar M L_{θ,2}` hold unconditionally across all cosets. -/
theorem b08_cm_haar_multistep_preservation
    (g : B08TieMarginGuard)
    (step : Hist → Idx → Hist)
    (unread : Hist → Finset Idx)
    (scoreU1 scoreCM : Hist → Idx → ℝ)
    (pickU1 pickCM : Hist → Idx)
    (h0 : Hist) (kRead : ℕ)
    (hcm_legal : ∀ h, pickCM h ∈ argmaxSet (unread h) (scoreCM h))
    (hpath_margin : ∀ t < kRead,
      HasStrictTieMargin (unread (greedyTrace step pickU1 h0 t))
        (scoreU1 (greedyTrace step pickU1 h0 t))
        (pickU1 (greedyTrace step pickU1 h0 t)) g.gammaTieMin)
    (hpath_haar : ∀ t < kRead, ∀ i ∈ unread (greedyTrace step pickU1 h0 t),
      |scoreCM (greedyTrace step pickU1 h0 t) i -
        scoreU1 (greedyTrace step pickU1 h0 t) i| ≤ epsHaar g.mHaar g.lTheta2) :
    (∀ t ≤ kRead, greedyTrace step pickCM h0 t = greedyTrace step pickU1 h0 t) ∧
    (∀ t < kRead,
      pickCM (greedyTrace step pickCM h0 t) = pickU1 (greedyTrace step pickU1 h0 t)) ∧
    |∑ t ∈ Finset.range kRead,
        scoreCM (greedyTrace step pickCM h0 t) (pickCM (greedyTrace step pickCM h0 t)) -
      ∑ t ∈ Finset.range kRead,
        scoreU1 (greedyTrace step pickU1 h0 t) (pickU1 (greedyTrace step pickU1 h0 t))| ≤
      (kRead : ℝ) * epsHaar g.mHaar g.lTheta2 := by
  have h2lt : 2 * epsHaar g.mHaar g.lTheta2 < g.gammaTieMin := by
    rw [two_mul_epsHaar]
    exact g.hmargin_gt
  exact b08_multistep_greedy_path_invariant
    step unread scoreU1 scoreCM pickU1 pickCM h0 kRead g.gammaTieMin
    (epsHaar g.mHaar g.lTheta2) (epsHaar_nonneg g.mHaar g.lTheta2 g.hlTheta2_nonneg)
    h2lt hcm_legal hpath_margin hpath_haar

/-- **Theorem 2c (`b08_cm_common_phase_tightening`)**:
When pairwise differences `φ_{i*} - φ_j` have tighter curvature `lDelta2`, exact strict selection
holds under the half-width threshold `epsHaar mHaar lDelta2 < γ`. -/
theorem b08_cm_common_phase_tightening
    (mHaar : ℕ) (lDelta2 γ miBest miAlt miBestCM miAltCM : ℝ)
    (hsep : γ ≤ miBest - miAlt)
    (hdiff : |(miBestCM - miAltCM) - (miBest - miAlt)| ≤ epsHaar mHaar lDelta2)
    (hgt : epsHaar mHaar lDelta2 < γ) :
    miAltCM < miBestCM := by
  have hlo : (miBest - miAlt) - epsHaar mHaar lDelta2 ≤ miBestCM - miAltCM := by
    linarith [(abs_le.mp hdiff).1]
  linarith

/-- **Theorem 2d (`b08_exact_boundary_flip_sharpness`)**:
Neither the constant `π² / 4` nor the strict inequality `>` can be weakened: for any `mHaar ≥ 1`,
`0 ≤ lTheta2`, and `γ ≤ pairHaarThreshold mHaar lTheta2`, opposite-phase extremal perturbations
within `± epsHaar mHaar lTheta2` satisfy `miBestCM ≤ miAltCM` (strict flip when `<`, exact
adversarial tie when `=`). -/
theorem b08_exact_boundary_flip_sharpness
    (mHaar : ℕ) (lTheta2 γ c0 : ℝ)
    (hl : 0 ≤ lTheta2)
    (hγ_le : γ ≤ pairHaarThreshold mHaar lTheta2) :
    let miBest := c0 + γ
    let miAlt := c0
    let miBestCM := miBest - epsHaar mHaar lTheta2
    let miAltCM := miAlt + epsHaar mHaar lTheta2
    |miBestCM - miBest| ≤ epsHaar mHaar lTheta2 ∧
    |miAltCM - miAlt| ≤ epsHaar mHaar lTheta2 ∧
    miBestCM ≤ miAltCM ∧
    (γ < pairHaarThreshold mHaar lTheta2 → miBestCM < miAltCM) ∧
    (γ = pairHaarThreshold mHaar lTheta2 → miBestCM = miAltCM) := by
  dsimp only
  have heps_nn : 0 ≤ epsHaar mHaar lTheta2 := epsHaar_nonneg mHaar lTheta2 hl
  have h2eq : 2 * epsHaar mHaar lTheta2 = pairHaarThreshold mHaar lTheta2 :=
    two_mul_epsHaar mHaar lTheta2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsub : (c0 + γ - epsHaar mHaar lTheta2) - (c0 + γ) = -epsHaar mHaar lTheta2 := by ring
    rw [hsub, abs_neg, abs_of_nonneg heps_nn]
  · have hsub : (c0 + epsHaar mHaar lTheta2) - c0 = epsHaar mHaar lTheta2 := by ring
    rw [hsub, abs_of_nonneg heps_nn]
  · linarith
  · intro hlt; linarith
  · intro heq; linarith

end CyclicHaarInsertion

/-! ## Section 3: Sharp Multi-Step Bayesian Posterior TV Algebraic Kernel (Lemma B08-2b) -/

section PosteriorTVKernel

/-- **Theorem 3 (`b08_posterior_tv_binary_sharp`)**:
Exact dimension-free algebraic kernel of Lemma B08-2b:
for every ratio bound `ρ ≥ 1` and prior mass `p ∈ [0, 1]`,
`ρ p / (ρ p + (1 - p)) - p ≤ (√ρ - 1) / (√ρ + 1)`,
with exact equality attained at `p* = 1 / (√ρ + 1) ∈ (0, 1]`. -/
theorem b08_posterior_tv_binary_sharp (ρ : ℝ) (hρ : 1 ≤ ρ) :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      ρ * p / (ρ * p + (1 - p)) - p ≤ (Real.sqrt ρ - 1) / (Real.sqrt ρ + 1)) ∧
    (let pStar : ℝ := 1 / (Real.sqrt ρ + 1)
     0 < pStar ∧ pStar ≤ 1 ∧
     ρ * pStar / (ρ * pStar + (1 - pStar)) - pStar = (Real.sqrt ρ - 1) / (Real.sqrt ρ + 1)) := by
  set s : ℝ := Real.sqrt ρ
  have hρ_nn : 0 ≤ ρ := by linarith
  have hs_sq : s ^ 2 = ρ := Real.sq_sqrt hρ_nn
  have hs_ge_one : 1 ≤ s := by
    have h1 : Real.sqrt 1 ≤ Real.sqrt ρ := Real.sqrt_le_sqrt hρ
    rwa [Real.sqrt_one] at h1
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s + 1 := by linarith
  refine ⟨?_, ?_⟩
  · intro p hp0 hp1
    have hden_pos : 0 < ρ * p + (1 - p) := by
      have h1 : p ≤ ρ * p := by nlinarith
      linarith
    have hdiff_eq :
        (s - 1) / (s + 1) - (ρ * p / (ρ * p + (1 - p)) - p) =
          (s - 1) * ((s + 1) * p - 1) ^ 2 / ((s + 1) * (ρ * p + (1 - p))) := by
      have hprod_ne : (s + 1) * (ρ * p + (1 - p)) ≠ 0 :=
        mul_ne_zero hs1_pos.ne' hden_pos.ne'
      apply mul_right_cancel₀ hprod_ne
      have ha : ((s - 1) / (s + 1)) * (s + 1) = s - 1 := div_mul_cancel₀ _ hs1_pos.ne'
      have hb : (ρ * p / (ρ * p + (1 - p))) * (ρ * p + (1 - p)) = ρ * p :=
        div_mul_cancel₀ _ hden_pos.ne'
      have hc :
          ((s - 1) * ((s + 1) * p - 1) ^ 2 / ((s + 1) * (ρ * p + (1 - p)))) *
            ((s + 1) * (ρ * p + (1 - p))) = (s - 1) * ((s + 1) * p - 1) ^ 2 :=
        div_mul_cancel₀ _ hprod_ne
      calc
        ((s - 1) / (s + 1) - (ρ * p / (ρ * p + (1 - p)) - p)) *
            ((s + 1) * (ρ * p + (1 - p)))
            = (((s - 1) / (s + 1)) * (s + 1)) * (ρ * p + (1 - p)) -
              ((ρ * p / (ρ * p + (1 - p))) * (ρ * p + (1 - p))) * (s + 1) +
              p * ((s + 1) * (ρ * p + (1 - p))) := by ring
        _ = (s - 1) * (ρ * p + (1 - p)) - (ρ * p) * (s + 1) +
              p * ((s + 1) * (ρ * p + (1 - p))) := by rw [ha, hb]
        _ = (s - 1) * (s ^ 2 * p + (1 - p)) - (s ^ 2 * p) * (s + 1) +
              p * ((s + 1) * (s ^ 2 * p + (1 - p))) := by rw [← hs_sq]
        _ = (s - 1) * ((s + 1) * p - 1) ^ 2 := by ring
        _ = ((s - 1) * ((s + 1) * p - 1) ^ 2 / ((s + 1) * (ρ * p + (1 - p)))) *
              ((s + 1) * (ρ * p + (1 - p))) := hc.symm
    have hnum_nn : 0 ≤ (s - 1) * ((s + 1) * p - 1) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hs_ge_one) (sq_nonneg _)
    have hden_tot_pos : 0 < (s + 1) * (ρ * p + (1 - p)) := mul_pos hs1_pos hden_pos
    have hfrac_nn : 0 ≤ (s - 1) / (s + 1) - (ρ * p / (ρ * p + (1 - p)) - p) := by
      rw [hdiff_eq]
      exact div_nonneg hnum_nn hden_tot_pos.le
    linarith
  · dsimp only
    have hp_pos : 0 < 1 / (s + 1) := div_pos one_pos hs1_pos
    have hp_le : 1 / (s + 1) ≤ 1 := by
      rw [div_le_one hs1_pos]
      linarith
    have hden_val : ρ * (1 / (s + 1)) + (1 - 1 / (s + 1)) = s := by
      apply mul_right_cancel₀ hs1_pos.ne'
      have h1 : (1 / (s + 1)) * (s + 1) = 1 := div_mul_cancel₀ 1 hs1_pos.ne'
      calc
        (ρ * (1 / (s + 1)) + (1 - 1 / (s + 1))) * (s + 1)
            = ρ * ((1 / (s + 1)) * (s + 1)) + (s + 1) - (1 / (s + 1)) * (s + 1) := by ring
        _ = ρ * 1 + (s + 1) - 1 := by rw [h1]
        _ = s ^ 2 + s := by rw [← hs_sq]; ring
        _ = s * (s + 1) := by ring
    have heq : ρ * (1 / (s + 1)) / (ρ * (1 / (s + 1)) + (1 - 1 / (s + 1))) - 1 / (s + 1) =
        (s - 1) / (s + 1) := by
      rw [hden_val]
      apply mul_right_cancel₀ hs1_pos.ne'
      have h1 : (1 / (s + 1)) * (s + 1) = 1 := div_mul_cancel₀ 1 hs1_pos.ne'
      have h2 : ((s - 1) / (s + 1)) * (s + 1) = s - 1 := div_mul_cancel₀ (s - 1) hs1_pos.ne'
      have h3 : (ρ * (1 / (s + 1)) / s) * (s + 1) = s := by
        apply mul_right_cancel₀ hs_pos.ne'
        calc
          (ρ * (1 / (s + 1)) / s) * (s + 1) * s
              = ((ρ * (1 / (s + 1)) / s) * s) * (s + 1) := by ring
          _ = (ρ * (1 / (s + 1))) * (s + 1) := by rw [div_mul_cancel₀ _ hs_pos.ne']
          _ = ρ * ((1 / (s + 1)) * (s + 1)) := by ring
          _ = ρ * 1 := by rw [h1]
          _ = s * s := by rw [← hs_sq]; ring
      calc
        (ρ * (1 / (s + 1)) / s - 1 / (s + 1)) * (s + 1)
            = (ρ * (1 / (s + 1)) / s) * (s + 1) - (1 / (s + 1)) * (s + 1) := by ring
        _ = s - 1 := by rw [h3, h1]
        _ = ((s - 1) / (s + 1)) * (s + 1) := h2.symm
    exact ⟨hp_pos, hp_le, heq⟩

end PosteriorTVKernel

/-! ## Section 4: Formalized Exact Rational Witness 1 (`m=4, n_col=3, k_read=2, δ_0=0` Collapse) -/

section ExactRationalWitness1

/-- Exact rational erasure probability `e_1 = 7/20` for Column 1 of Witness 1 (`δ_0 = 0`). -/
def w1_e1 : ℚ := 7 / 20

/-- Exact rational erasure probability `e_{2a} = 27/40` on bit `A` for Column 2 of Witness 1. -/
def w1_e2a : ℚ := 27 / 40

/-- Exact rational erasure probability `e_{2b} = 27/40` on bit `B` for Column 2 of Witness 1. -/
def w1_e2b : ℚ := 27 / 40

/-- Exact rational erasure probability `e_3 = 9/25` for Column 3 of Witness 1. -/
def w1_e3 : ℚ := 9 / 25

/-- Exact single-column mutual information `I(T; Z_1)` in bits (multiples of `ln 2` nats). -/
def w1_I1 : ℚ := 1 - w1_e1

/-- Exact single-column mutual information `I(T; Z_2)` in bits (exact root tie with `w1_I1`). -/
def w1_I2 : ℚ := (1 - w1_e2a) + (1 - w1_e2b)

/-- Exact single-column mutual information `I(T; Z_3)` in bits (strictly below `w1_I1`). -/
def w1_I3 : ℚ := 1 - w1_e3

/-- Exact two-column joint mutual information `I(T; Z_1, Z_3)` under `δ_0 = 0` (in bits). -/
def w1_I13 : ℚ := (1 - w1_e1) + (1 - w1_e3)

/-- Exact two-column joint mutual information `I(T; Z_1, Z_2)` under `δ_0 = 0` (in bits). -/
def w1_I12 : ℚ := (1 - w1_e1 * w1_e2a) + (1 - w1_e2b)

/-- Exact two-column joint mutual information `I(T; Z_2, Z_3)` under `δ_0 = 0` (in bits). -/
def w1_I23 : ℚ := (1 - w1_e2a) + (1 - w1_e2b * w1_e3)

/-- Exact two-step greedy gain when Step 1 picks Column 1 (`U(1)` optimal branch). -/
def w1_Oopt : ℚ := max w1_I12 w1_I13

/-- Exact two-step greedy gain when Step 1 flips to Column 2 (`C_M` adversarial zero-margin flip). -/
def w1_Gcollapsed : ℚ := max w1_I12 w1_I23

/-- **Theorem 4a (`b08_witness1_exact_rational_collapse`)**:
Machine-checked exact rational certificate for Bridge B-08 Witness 1 (`δ_0 = 0`):
1. Exact zero root tie margin `w1_I1 = w1_I2 = 13/20` strictly above `w1_I3 = 16/25`;
2. Exact paired values `I({1,3}) = 129/100 > I({1,2}) = 871/800 > I({2,3}) = 541/500`;
3. Optimal two-step gain `O_opt = 129/100` bits vs. flipped greedy gain `G_collapsed = 871/800` bits;
4. Macroscopic `Θ(1)` drop `O_opt - G_collapsed = 161/800` bits and exact collapsed ratio
   `G_collapsed / O_opt = 871/1032`. -/
theorem b08_witness1_exact_rational_collapse :
    w1_I1 = 13 / 20 ∧
    w1_I2 = 13 / 20 ∧
    w1_I1 = w1_I2 ∧
    w1_I3 = 16 / 25 ∧
    w1_I3 < w1_I1 ∧
    w1_I13 = 129 / 100 ∧
    w1_I12 = 871 / 800 ∧
    w1_I23 = 541 / 500 ∧
    w1_Oopt = 129 / 100 ∧
    w1_Gcollapsed = 871 / 800 ∧
    w1_Oopt - w1_Gcollapsed = 161 / 800 ∧
    w1_Gcollapsed / w1_Oopt = 871 / 1032 := by
  have h1 : w1_I1 = 13 / 20 := by unfold w1_I1 w1_e1; norm_num
  have h2 : w1_I2 = 13 / 20 := by unfold w1_I2 w1_e2a w1_e2b; norm_num
  have h3 : w1_I3 = 16 / 25 := by unfold w1_I3 w1_e3; norm_num
  have h13 : w1_I13 = 129 / 100 := by unfold w1_I13 w1_e1 w1_e3; norm_num
  have h12 : w1_I12 = 871 / 800 := by unfold w1_I12 w1_e1 w1_e2a w1_e2b; norm_num
  have h23 : w1_I23 = 541 / 500 := by unfold w1_I23 w1_e2a w1_e2b w1_e3; norm_num
  have hO : w1_Oopt = 129 / 100 := by
    unfold w1_Oopt
    rw [h12, h13, max_eq_right (by norm_num : (871 / 800 : ℚ) ≤ 129 / 100)]
  have hG : w1_Gcollapsed = 871 / 800 := by
    unfold w1_Gcollapsed
    rw [h12, h23, max_eq_left (by norm_num : (541 / 500 : ℚ) ≤ 871 / 800)]
  refine ⟨h1, h2, by rw [h1, h2], h3, by rw [h1, h3]; norm_num, h13, h12, h23, hO, hG, ?_, ?_⟩
  · rw [hO, hG]; norm_num
  · rw [hO, hG]; norm_num

/-- **Theorem 4b (`b08_witness1_nats_positive_drop`)**:
Converted to canonical **nats** via exact `Real.log 2`, Witness 1 suffers a strictly positive
macroscopic mutual-information drop `(161 / 800) * ln 2 > 0` independent of `M`. -/
theorem b08_witness1_nats_positive_drop :
    ((w1_Oopt : ℝ) - (w1_Gcollapsed : ℝ)) * Real.log 2 = (161 / 800 : ℝ) * Real.log 2 ∧
    0 < (161 / 800 : ℝ) * Real.log 2 := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hsub : w1_Oopt - w1_Gcollapsed = 161 / 800 :=
    b08_witness1_exact_rational_collapse.2.2.2.2.2.2.2.2.2.2.1
  have hcast : ((w1_Oopt : ℝ) - (w1_Gcollapsed : ℝ)) = (161 / 800 : ℝ) := by
    rw [← Rat.cast_sub, hsub]
    norm_num
  exact ⟨by rw [hcast], by positivity⟩

/-- **Theorem 4c (`b08_bec_limit_ratio_three_quarters`)**:
Along the zero-margin `δ_0 = 0` BEC family `e_1 = 0, e_{2a} = e_{2b} = 1/2, e_3 = η ∈ (0, 1/2)`,
optimal gain is `(2 - η)` bits, flipped gain is `3/2` bits, and the macroscopic drop is
`(1/2 - η) > 0` bits (collapsed ratio `(3/2) / (2 - η) → 3/4` as `η ↓ 0`). -/
theorem b08_bec_limit_ratio_three_quarters (η : ℝ) (hη0 : 0 < η) (hηhalf : η < 1 / 2) :
    let I1 : ℝ := 1
    let I2 : ℝ := 1 / 2 + 1 / 2
    let I3 : ℝ := 1 - η
    let I13 : ℝ := 1 + (1 - η)
    let I12 : ℝ := 1 + 1 / 2
    let I23 : ℝ := 1 / 2 + (1 - (1 / 2) * η)
    I1 = I2 ∧ I3 < I1 ∧ I23 < I12 ∧ I12 < I13 ∧
    I13 - I12 = 1 / 2 - η ∧
    3 / 4 < I12 / I13 ∧ I12 / I13 < 1 := by
  dsimp only
  have h13_pos : 0 < (1 : ℝ) + (1 - η) := by linarith
  refine ⟨by norm_num, by linarith, by linarith, by linarith, by ring, ?_, ?_⟩
  · rw [lt_div_iff₀ h13_pos]
    linarith
  · rw [div_lt_one h13_pos]
    linarith

end ExactRationalWitness1

end EMFFUnified.BridgeB08
