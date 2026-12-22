import R304S79.Structure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# R304 S79 — Entropy Bounds, Rank Probabilities, and Adaptive Thinning

Faithful Lean 4.36.0 formalization of `supplements/proof79/entropy.md`:
- Gibbs variational identity (`gibbs_variational_identity`) and KL nonnegativity
- Adaptive binary generation tree log-loss bound (`adaptive_order_entropy_le_logloss`)
- 3-round reporting cross-entropy minus true-bit noise identity (`reporting_channel_loss_identity`)
- Rank probabilities (`rankP`, `rankE`, `binomP`, `binomE`, `yUnionWeight`)
- Y-root tie-breaking union bound (`y_root_union_bound`) and X-root 1/6 extra hint (`x_root_extra_hint_prob`)
- Backward-induction thinning regularity (`thinning_layer_regularity`).
-/

namespace R304S79.Entropy

open scoped BigOperators Finset
open R304S79.Structure

section GibbsAndAdaptiveLogLoss

/-- **Gibbs variational identity** (`entropy.md`, `79.md` §2.2):
`ln Ω(G) = H_μ(z) + ∑_i 𝔼_μ[ln W_i(z)]`. -/
theorem gibbs_variational_identity (enc : CrossingEnclosure) (G : TwoBankGraph) :
    Real.log (Omega_part enc G) =
      (∑ z : G.Assign, -gibbsLaw enc G z * Real.log (gibbsLaw enc G z)) +
        ∑ i : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * Real.log (W_weight enc G i z) := by
  have hΩ_pos : 0 < Omega_part enc G := Omega_part_pos enc G
  have hterm : ∀ z : G.Assign,
      -gibbsLaw enc G z * Real.log (gibbsLaw enc G z) +
        ∑ i : G.Vertex, gibbsLaw enc G z * Real.log (W_weight enc G i z) =
      gibbsLaw enc G z * Real.log (Omega_part enc G) := by
    intro z
    have hprod_ne : (∏ i : G.Vertex, W_weight enc G i z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (W_weight_pos enc G i z).ne'
    have hlog_mu : Real.log (gibbsLaw enc G z) =
        (∑ i : G.Vertex, Real.log (W_weight enc G i z)) - Real.log (Omega_part enc G) := by
      unfold gibbsLaw
      rw [Real.log_div hprod_ne hΩ_pos.ne']
      rw [Real.log_prod (fun i _ => (W_weight_pos enc G i z).ne')]
    rw [hlog_mu, ← Finset.mul_sum]
    ring
  symm
  calc (∑ z : G.Assign, -gibbsLaw enc G z * Real.log (gibbsLaw enc G z)) +
        ∑ i : G.Vertex, ∑ z : G.Assign, gibbsLaw enc G z * Real.log (W_weight enc G i z)
      = (∑ z : G.Assign, -gibbsLaw enc G z * Real.log (gibbsLaw enc G z)) +
          ∑ z : G.Assign, ∑ i : G.Vertex, gibbsLaw enc G z * Real.log (W_weight enc G i z) := by
        rw [Finset.sum_comm]
    _ = ∑ z : G.Assign, (-gibbsLaw enc G z * Real.log (gibbsLaw enc G z) +
          ∑ i : G.Vertex, gibbsLaw enc G z * Real.log (W_weight enc G i z)) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ z : G.Assign, gibbsLaw enc G z * Real.log (Omega_part enc G) :=
        Finset.sum_congr rfl fun z _ => hterm z
    _ = (∑ z : G.Assign, gibbsLaw enc G z) * Real.log (Omega_part enc G) := by
        rw [← Finset.sum_mul]
    _ = Real.log (Omega_part enc G) := by
        rw [sum_gibbsLaw enc G, one_mul]

/-- Adaptive binary generation tree over coordinate set `S : Finset V`, assigning every bit once. -/
inductive AdaptiveGenTree (V : Type*) [DecidableEq V] : Finset V → Type _
  | leaf : AdaptiveGenTree V ∅
  | node {S : Finset V} (i : V) (hi : i ∈ S) (p : ℝ)
      (onFalse onTrue : AdaptiveGenTree V (S.erase i)) : AdaptiveGenTree V S

/-- Every branching probability in `AdaptiveGenTree` lies strictly in `(0, 1)`. -/
def ValidGenTree {V : Type*} [DecidableEq V] : ∀ {S : Finset V}, AdaptiveGenTree V S → Prop
  | _, .leaf => True
  | _, .node _ _ p onFalse onTrue => (0 < p ∧ p < 1) ∧ ValidGenTree onFalse ∧ ValidGenTree onTrue

/-- Joint probability `Q(z)` induced by multiplying conditional probabilities along `t`. -/
noncomputable def genProb {V : Type*} [DecidableEq V] :
    ∀ {S : Finset V}, AdaptiveGenTree V S → (V → Bool) → ℝ
  | _, .leaf => fun _ => 1
  | _, .node i _ p onFalse onTrue => fun z =>
      if z i then p * genProb onTrue z else (1 - p) * genProb onFalse z

lemma genProb_pos {V : Type*} [DecidableEq V] :
    ∀ {S : Finset V} (t : AdaptiveGenTree V S), ValidGenTree t → ∀ z : V → Bool, 0 < genProb t z
  | _, .leaf, _, _ => zero_lt_one
  | _, .node i _ p onFalse onTrue, hvalid, z => by
      rcases hvalid with ⟨⟨hp0, hp1⟩, hf, ht⟩
      dsimp [genProb]
      by_cases hzi : z i = true
      · simp only [hzi, ↓reduceIte]
        exact mul_pos hp0 (genProb_pos onTrue ht z)
      · simp only [hzi, ↓reduceIte]
        exact mul_pos (sub_pos.mpr hp1) (genProb_pos onFalse hf z)

private lemma sum_genProb_fiber {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ {S : Finset V} (t : AdaptiveGenTree V S) (z₀ : V → Bool),
      (∑ z : { z : V → Bool // ∀ k, k ∉ S → z k = z₀ k }, genProb t z.1) = 1
  | _, .leaf, z₀ => by
      have huniq : Unique { z : V → Bool // ∀ k, k ∉ (∅ : Finset V) → z k = z₀ k } :=
        ⟨⟨⟨z₀, fun _ _ => rfl⟩⟩, fun ⟨z, hz⟩ => Subtype.ext (funext fun k => hz k (Finset.notMem_empty k))⟩
      simp [genProb]
  | S, .node i hi p onFalse onTrue, z₀ => by
      classical
      let F := { z : V → Bool // ∀ k, k ∉ S → z k = z₀ k }
      let F_sub (b : Bool) := { z : V → Bool // ∀ k, k ∉ S.erase i → z k = (if k = i then b else z₀ k) }
      let eSplit : F ≃ F_sub false ⊕ F_sub true :=
        { toFun := fun ⟨z, hz⟩ =>
            if hzi : z i then
              Sum.inr ⟨z, fun k hk => by
                by_cases hki : k = i
                · subst hki; simp [hzi]
                · have hkS : k ∉ S := fun h => hk (Finset.mem_erase.mpr ⟨hki, h⟩)
                  simp [hki, hz k hkS]⟩
            else
              Sum.inl ⟨z, fun k hk => by
                by_cases hki : k = i
                · subst hki
                  have hzf : z k = false := Bool.eq_false_iff.mpr hzi
                  simp [hzf]
                · have hkS : k ∉ S := fun h => hk (Finset.mem_erase.mpr ⟨hki, h⟩)
                  simp [hki, hz k hkS]⟩
          invFun := fun s => match s with
            | Sum.inl ⟨z, hz⟩ => ⟨z, fun k hk => by
                have hki : k ≠ i := fun h => hk (h ▸ hi)
                have hke : k ∉ S.erase i := fun h => hk (Finset.erase_subset i S h)
                simpa [hki] using hz k hke⟩
            | Sum.inr ⟨z, hz⟩ => ⟨z, fun k hk => by
                have hki : k ≠ i := fun h => hk (h ▸ hi)
                have hke : k ∉ S.erase i := fun h => hk (Finset.erase_subset i S h)
                simpa [hki] using hz k hke⟩
          left_inv := fun ⟨z, hz⟩ => by by_cases hzi : z i <;> simp [hzi]
          right_inv := fun s => by
            rcases s with ⟨z, hz⟩ | ⟨z, hz⟩
            · have hzi : z i = false := by simpa using hz i (Finset.notMem_erase i S)
              simp [hzi]
            · have hzi : z i = true := by simpa using hz i (Finset.notMem_erase i S)
              simp [hzi] }
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_sum_type]
      have hL : (∑ z : F_sub false, genProb (.node i hi p onFalse onTrue) (eSplit.symm (Sum.inl z)).1) =
          (1 - p) * ∑ z : F_sub false, genProb onFalse z.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨z, hz⟩ _ => ?_
        have hzi : z i = false := by simpa using hz i (Finset.notMem_erase i S)
        simp [eSplit, genProb, hzi]
      have hR : (∑ z : F_sub true, genProb (.node i hi p onFalse onTrue) (eSplit.symm (Sum.inr z)).1) =
          p * ∑ z : F_sub true, genProb onTrue z.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ⟨z, hz⟩ _ => ?_
        have hzi : z i = true := by simpa using hz i (Finset.notMem_erase i S)
        simp [eSplit, genProb, hzi]
      rw [hL, hR, sum_genProb_fiber onFalse _, sum_genProb_fiber onTrue _]
      ring

lemma sum_genProb_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (t : AdaptiveGenTree V Finset.univ) :
    ∑ z : V → Bool, genProb t z = 1 := by
  let e : (V → Bool) ≃ { z : V → Bool // ∀ k, k ∉ (Finset.univ : Finset V) → z k = false } :=
    { toFun := fun z => ⟨z, fun _ h => (h (Finset.mem_univ _)).elim⟩
      invFun := fun z => z.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  exact sum_genProb_fiber t (fun _ => false)

/-- **Adaptive order entropy ≤ expected log-loss** (`entropy.md` §1):
For any probability distribution `μ` on `V → Bool` and any valid `AdaptiveGenTree`,
`H_μ(Z) ≤ 𝔼_μ[-ln Q(Z)]`. -/
theorem adaptive_order_entropy_le_logloss {V : Type*} [Fintype V] [DecidableEq V]
    (μ : (V → Bool) → ℝ) (hμ_nonneg : ∀ z, 0 ≤ μ z) (hμ_sum : ∑ z, μ z = 1)
    (t : AdaptiveGenTree V Finset.univ) (ht : ValidGenTree t) :
    (∑ z : V → Bool, -μ z * Real.log (μ z)) ≤
      ∑ z : V → Bool, -μ z * Real.log (genProb t z) := by
  have hpoint : ∀ z : V → Bool,
      μ z * Real.log (genProb t z) - μ z * Real.log (μ z) ≤ genProb t z - μ z := by
    intro z
    rcases (hμ_nonneg z).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, sub_zero]
      exact (genProb_pos t ht z).le
    · have hQ_pos : 0 < genProb t z := genProb_pos t ht z
      have hdiv_pos : 0 < genProb t z / μ z := div_pos hQ_pos hpos
      have hlog := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hQ_pos.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have h_lhs : μ z * (Real.log (genProb t z) - Real.log (μ z)) =
          μ z * Real.log (genProb t z) - μ z * Real.log (μ z) := by ring
      have h_rhs : μ z * (genProb t z / μ z - 1) = genProb t z - μ z := by
        field_simp [hpos.ne']
      linarith
  have hsum : (∑ z : V → Bool, μ z * Real.log (genProb t z)) -
      (∑ z : V → Bool, μ z * Real.log (μ z)) ≤ 0 := by
    calc (∑ z : V → Bool, μ z * Real.log (genProb t z)) -
          (∑ z : V → Bool, μ z * Real.log (μ z))
        = ∑ z : V → Bool, (μ z * Real.log (genProb t z) - μ z * Real.log (μ z)) := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ z : V → Bool, (genProb t z - μ z) := Finset.sum_le_sum fun z _ => hpoint z
      _ = (∑ z : V → Bool, genProb t z) - (∑ z : V → Bool, μ z) := Finset.sum_sub_distrib _ _
      _ = 1 - 1 := by rw [sum_genProb_eq_one t, hμ_sum]
      _ = 0 := sub_self 1
  have hneg1 : (∑ z : V → Bool, -μ z * Real.log (μ z)) =
      -(∑ z : V → Bool, μ z * Real.log (μ z)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hneg2 : (∑ z : V → Bool, -μ z * Real.log (genProb t z)) =
      -(∑ z : V → Bool, μ z * Real.log (genProb t z)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

end GibbsAndAdaptiveLogLoss

section ReportingChannel

/-- **3-round reporting channel cross-entropy identity** (`entropy.md` §3.1, `SPEC.md` §4.2):
Under `0 ≤ a' < a` (`λ = a' / a`) and `0 < p < 1`, both reporting probabilities `P_flag` and `P_silent`
are strictly positive, and reporting cross-entropy minus known-truth reporting noise equals
`a * ℓ₀` (for target bit `0`) and `ℓ₁` (for target bit `1`). -/
theorem reporting_channel_loss_identity (a a' p : ℝ)
    (ha' : 0 ≤ a') (ha'_lt : a' < a) (hp0 : 0 < p) (hp1 : p < 1) :
    let lam := a' / a
    let P_flag := (1 - p) * (1 - lam)
    let P_silent := lam * (1 - p) + p
    let ell0 := -Real.log (1 - p) + lam * Real.log (lam * (1 - p) / P_silent)
    let ell1 := -Real.log P_silent
    0 < P_flag ∧ 0 < P_silent ∧
      a * ((-(1 - lam) * Real.log P_flag - lam * Real.log P_silent) -
           (-(1 - lam) * Real.log (1 - lam) - lam * Real.log lam)) = a * ell0 ∧
      (-Real.log P_silent - 0) = ell1 := by
  intro lam P_flag P_silent ell0 ell1
  have ha_pos : 0 < a := lt_of_le_of_lt ha' ha'_lt
  have hlam_nonneg : 0 ≤ lam := div_nonneg ha' ha_pos.le
  have hlam_lt_one : lam < 1 := (div_lt_one ha_pos).mpr ha'_lt
  have hP_flag_pos : 0 < P_flag := mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hlam_lt_one)
  have hP_silent_pos : 0 < P_silent := by
    have : 0 ≤ lam * (1 - p) := mul_nonneg hlam_nonneg (sub_pos.mpr hp1).le
    linarith
  refine ⟨hP_flag_pos, hP_silent_pos, ?_, by ring⟩
  by_cases ha'0 : a' = 0
  · have hlam0 : lam = 0 := by simp [lam, ha'0]
    dsimp [P_flag, ell0]
    rw [hlam0]
    simp
  · have hlam_pos : 0 < lam := div_pos (lt_of_le_of_ne ha' (Ne.symm ha'0)) ha_pos
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
    have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt_one
    have hlog_flag : Real.log P_flag = Real.log (1 - p) + Real.log (1 - lam) := by
      dsimp [P_flag]
      exact Real.log_mul h1p_pos.ne' h1lam_pos.ne'
    have hlog_ratio : Real.log (lam * (1 - p) / P_silent) =
        Real.log lam + Real.log (1 - p) - Real.log P_silent := by
      rw [Real.log_div (mul_pos hlam_pos h1p_pos).ne' hP_silent_pos.ne',
        Real.log_mul hlam_pos.ne' h1p_pos.ne']
    dsimp [ell0]
    rw [hlog_flag, hlog_ratio]
    ring

end ReportingChannel

section RankProbabilitiesAndBounds

/-- Rank probability `P_k = 1 / (1 + k)`. -/
noncomputable def rankP (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1)

/-- Early rank probability `E_k = 2^(-(1+k)) / (1 + k)`. -/
noncomputable def rankE (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (1 + k) / ((k : ℝ) + 1)

/-- Binomial subset rank probability `P(n, j) = 1 / ((n + 1) * C(n, j))`. -/
noncomputable def binomP (n j : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) * (Nat.choose n j : ℝ))

/-- Exact algebraic early binomial rank probability (`entropy.md` §5.1, avoiding `IntervalIntegral`). -/
noncomputable def binomE (n j : ℕ) : ℝ :=
  binomP n j * (1 / 2 : ℝ) ^ (n + 1) *
    ∑ i ∈ Finset.Icc (j + 1) (n + 1), (Nat.choose (n + 1) i : ℝ)

/-- Two-branch Y-root cumulative success probability lower bound `w(n, b)`. -/
noncomputable def yUnionWeight (n b : ℕ) : ℝ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).image
    (fun p : ℕ × ℕ => (rankP p.1 + rankP p.2) / ((2 + 2 * n + b - p.1 - p.2 : ℕ) : ℝ))).min'
    (Finset.image_nonempty.mpr
      (Finset.Nonempty.product ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩))

lemma rankP_pos (k : ℕ) : 0 < rankP k := by
  unfold rankP
  positivity

lemma yUnionWeight_le (n b i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    yUnionWeight n b ≤ (rankP i + rankP j) / ((2 + 2 * n + b - i - j : ℕ) : ℝ) := by
  unfold yUnionWeight
  refine Finset.min'_le _ _ ?_
  refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, rfl⟩

lemma yUnionWeight_mono_left {m n : ℕ} (hmn : m ≤ n) (b : ℕ) :
    yUnionWeight n b ≤ yUnionWeight m b := by
  unfold yUnionWeight
  refine Finset.le_min' _ _ _ ?_
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨⟨i, j⟩, hij, rfl⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
  have him : i ≤ m := Nat.le_of_lt_succ hij.1
  have hjm : j ≤ m := Nat.le_of_lt_succ hij.2
  have hin : i ≤ n := him.trans hmn
  have hjn : j ≤ n := hjm.trans hmn
  have hle_den : 2 + 2 * m + b - i - j ≤ 2 + 2 * n + b - i - j := by omega
  have hpos_den : (0 : ℝ) < ((2 + 2 * m + b - i - j : ℕ) : ℝ) := by
    norm_cast
    omega
  have hnum_nonneg : 0 ≤ rankP i + rankP j := add_nonneg (rankP_pos i).le (rankP_pos j).le
  have hdiv : (rankP i + rankP j) / ((2 + 2 * n + b - i - j : ℕ) : ℝ) ≤
      (rankP i + rankP j) / ((2 + 2 * m + b - i - j : ℕ) : ℝ) := by
    refine div_le_div_of_nonneg_left hnum_nonneg hpos_den ?_
    exact_mod_cast hle_den
  exact (yUnionWeight_le n b i j hin hjn).trans hdiv

private lemma perm_fiber_card_eq {α : Type*} [Fintype α] [DecidableEq α] (x₀ y₁ y₂ : α) :
    #{σ : Equiv.Perm α | σ x₀ = y₁} = #{σ : Equiv.Perm α | σ x₀ = y₂} := by
  refine Finset.card_bij (fun σ _ => Equiv.swap y₁ y₂ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simp [Equiv.Perm.mul_apply, hσ]
  · intro σ₁ _ σ₂ _ heq
    exact mul_left_cancel heq
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨Equiv.swap y₁ y₂ * τ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Equiv.Perm.mul_apply, hτ]
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

private lemma perm_fiber_prob {α : Type*} [Fintype α] [DecidableEq α] (x₀ y₀ : α) :
    (#{σ : Equiv.Perm α | σ x₀ = y₀} : ℝ) / (Fintype.card (Equiv.Perm α) : ℝ) =
      1 / (Fintype.card α : ℝ) := by
  have hsum : Fintype.card (Equiv.Perm α) =
      ∑ y : α, #{σ : Equiv.Perm α | σ x₀ = y} := by
    rw [Fintype.card, ← Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm α => σ x₀)
      (fun _ _ => Finset.mem_univ _)]
  have hconst : ∀ y : α, #{σ : Equiv.Perm α | σ x₀ = y} = #{σ : Equiv.Perm α | σ x₀ = y₀} :=
    fun y => perm_fiber_card_eq x₀ y y₀
  rw [hsum]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card α := by
    have : Nonempty α := ⟨x₀⟩
    exact_mod_cast Fintype.card_pos (α := α)
  have hfib_pos : (0 : ℝ) < #{σ : Equiv.Perm α | σ x₀ = y₀} := by
    exact_mod_cast Finset.card_pos.mpr ⟨Equiv.swap x₀ y₀, by simp⟩
  push_cast
  field_simp [hcard_pos.ne', hfib_pos.ne']

/-- **Y-root union bound** (`entropy.md` §4.2, `SPEC.md` §4.2):
Given distinct root arrival ranks `a ≠ d`, disjoint extra check set `extra` of size `≤ b`,
and `m ≤ n` needed Y-bits each contributing ≤ 2 X-ranks (with `i` sharing `a` and `j` sharing `d`),
the union size is `≤ 2 + 2*m + b - i - j` and the disjoint two-branch event probability
is at least `w(m, b) ≥ w(n, b)`. -/
theorem y_root_union_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a d : α) (had : a ≠ d) (extra : Finset α) (hextra_disj : a ∉ extra ∧ d ∉ extra)
    (b m n : ℕ) (hb : extra.card ≤ b) (hmn : m ≤ n)
    (M : Finset β) (hm : M.card = m) (P : β → Finset α)
    (hP_card : ∀ u ∈ M, (P u).card ≤ 2) :
    let U : Finset α := {a, d} ∪ extra ∪ M.biUnion P
    let i := #{u ∈ M | a ∈ P u}
    let j := #{u ∈ M | d ∈ P u}
    U.card ≤ 2 + 2 * m + b - i - j ∧
      (∀ (eU : U ≃ Fin U.card) (hU : 0 < U.card),
        let lastU : Fin U.card := ⟨U.card - 1, Nat.sub_lt hU Nat.zero_lt_one⟩
        let Ω := Equiv.Perm U × Equiv.Perm (Fin (i + 1)) × Equiv.Perm (Fin (j + 1))
        let haU : a ∈ U := by simp [U]
        let hdU : d ∈ U := by simp [U]
        let evA := Finset.univ.filter (fun ω : Ω =>
          eU (ω.1 ⟨a, haU⟩) = lastU ∧ ω.2.1 0 = Fin.last i)
        let evD := Finset.univ.filter (fun ω : Ω =>
          eU (ω.1 ⟨d, hdU⟩) = lastU ∧ ω.2.2 0 = Fin.last j)
        Disjoint evA evD ∧
          yUnionWeight n b ≤ ((evA ∪ evD).card : ℝ) / (Fintype.card Ω : ℝ)) := by
  intro U i j
  have hi_le_m : i ≤ m := by rw [← hm]; exact Finset.card_filter_le M _
  have hj_le_m : j ≤ m := by rw [← hm]; exact Finset.card_filter_le M _
  have hP_diff : ∀ u ∈ M, (P u \ {a, d}).card +
      (if a ∈ P u then 1 else 0) + (if d ∈ P u then 1 else 0) ≤ 2 := by
    intro u hu
    have hsub : P u ∩ {a, d} ⊆ {a, d} := Finset.inter_subset_right
    have hinter : (P u ∩ {a, d}).card =
        (if a ∈ P u then 1 else 0) + (if d ∈ P u then 1 else 0) := by
      by_cases ha : a ∈ P u <;> by_cases hd : d ∈ P u
      · have : P u ∩ {a, d} = {a, d} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor <;> intro h
          · exact h.2
          · rcases h with rfl | rfl <;> simp [ha, hd]
        rw [this, Finset.card_pair had]
        simp [ha, hd]
      · have : P u ∩ {a, d} = {a} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor <;> intro h
          · rcases h.2 with rfl | rfl <;> [rfl; exact (hd h.1).elim]
          · subst h; exact ⟨ha, Or.inl rfl⟩
        rw [this, Finset.card_singleton]; simp [ha, hd]
      · have : P u ∩ {a, d} = {d} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor <;> intro h
          · rcases h.2 with rfl | rfl <;> [exact (ha h.1).elim; rfl]
          · subst h; exact ⟨hd, Or.inr rfl⟩
        rw [this, Finset.card_singleton]; simp [ha, hd]
      · have : P u ∩ {a, d} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨hx, rfl | rfl⟩ <;> [exact ha hx; exact hd hx]
        rw [this, Finset.card_empty]; simp [ha, hd]
    have hsplit := Finset.card_sdiff_add_card_inter (P u) {a, d}
    rw [hinter] at hsplit
    have hle := hP_card u hu
    omega
  have hbiUnion_diff : ((M.biUnion P) \ {a, d}).card + i + j ≤ 2 * m := by
    have hsub : (M.biUnion P) \ {a, d} = M.biUnion (fun u => P u \ {a, d}) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨u, huM, hxu⟩, hnot⟩
        exact ⟨u, huM, hxu, hnot⟩
      · rintro ⟨u, huM, hxu, hnot⟩
        exact ⟨⟨u, huM, hxu⟩, hnot⟩
    have hcard_bi : (M.biUnion (fun u => P u \ {a, d})).card ≤
        ∑ u ∈ M, (P u \ {a, d}).card := Finset.card_biUnion_le
    have hi_sum : i = ∑ u ∈ M, (if a ∈ P u then 1 else 0) :=
      Finset.card_filter _ _
    have hj_sum : j = ∑ u ∈ M, (if d ∈ P u then 1 else 0) :=
      Finset.card_filter _ _
    have hsum_le : (∑ u ∈ M, ((P u \ {a, d}).card +
        (if a ∈ P u then 1 else 0) + (if d ∈ P u then 1 else 0))) ≤ ∑ _u ∈ M, 2 :=
      Finset.sum_le_sum hP_diff
    simp only [Finset.sum_add_distrib, Finset.sum_const, hm, smul_eq_mul] at hsum_le
    rw [hsub]
    omega
  have hU_card : U.card ≤ 2 + 2 * m + b - i - j := by
    have hU_eq : U = ({a, d} ∪ extra) ∪ ((M.biUnion P) \ {a, d}) := by
      ext x
      simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_sdiff, Finset.mem_biUnion]
      tauto
    have h1 : ({a, d} ∪ extra).card ≤ 2 + b := by
      have := Finset.card_union_le ({a, d} : Finset α) extra
      have hpair := Finset.card_pair had
      omega
    have h2 : U.card ≤ ({a, d} ∪ extra).card + ((M.biUnion P) \ {a, d}).card := by
      rw [hU_eq]
      exact Finset.card_union_le _ _
    omega
  refine ⟨hU_card, ?_⟩
  intro eU hU lastU Ω haU hdU evA evD
  have hdisj : Disjoint evA evD := by
    rw [Finset.disjoint_left]
    intro ω hωA hωD
    simp only [evA, evD, Finset.mem_filter, Finset.mem_univ, true_and] at hωA hωD
    have heq : ω.1 ⟨a, haU⟩ = ω.1 ⟨d, hdU⟩ := eU.injective (hωA.1.trans hωD.1.symm)
    have had_eq : (⟨a, haU⟩ : U) = ⟨d, hdU⟩ := ω.1.injective heq
    exact had (congrArg Subtype.val had_eq)
  refine ⟨hdisj, ?_⟩
  have hevA_card : (evA.card : ℝ) / (Fintype.card Ω : ℝ) = rankP i / (U.card : ℝ) := by
    have hfilt : evA.card =
        #{σ : Equiv.Perm U | σ ⟨a, haU⟩ = eU.symm lastU} *
        #{τ : Equiv.Perm (Fin (i + 1)) | τ 0 = Fin.last i} *
        Fintype.card (Equiv.Perm (Fin (j + 1))) := by
      let fA := Finset.univ.filter (fun σ : Equiv.Perm U => σ ⟨a, haU⟩ = eU.symm lastU)
      let fI := Finset.univ.filter (fun τ : Equiv.Perm (Fin (i + 1)) => τ 0 = Fin.last i)
      let fJ := (Finset.univ : Finset (Equiv.Perm (Fin (j + 1))))
      have hevA_eq : evA = fA ×ˢ (fI ×ˢ fJ) := by
        ext ⟨σ, τ, ρ⟩
        dsimp only [evA, fA, fI, fJ, Ω]
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, and_true]
        rw [← Equiv.eq_symm_apply]
      rw [hevA_eq, Finset.card_product, Finset.card_product, Finset.card_univ, mul_assoc]
    rw [hfilt, Fintype.card_prod, Fintype.card_prod]
    push_cast
    have hJ_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (j + 1))) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin (j + 1)))
    have h1 := perm_fiber_prob (⟨a, haU⟩ : U) (eU.symm lastU)
    have h2 := perm_fiber_prob (0 : Fin (i + 1)) (Fin.last i)
    have hcardU : (Fintype.card U : ℝ) = (U.card : ℝ) := by norm_cast; exact Fintype.card_coe U
    have hcardI : (Fintype.card (Fin (i + 1)) : ℝ) = (i : ℝ) + 1 := by simp
    rw [hcardU] at h1
    rw [hcardI] at h2
    calc ((#{σ : Equiv.Perm U | σ ⟨a, haU⟩ = eU.symm lastU} : ℝ) *
            (#{τ : Equiv.Perm (Fin (i + 1)) | τ 0 = Fin.last i} : ℝ) *
            (Fintype.card (Equiv.Perm (Fin (j + 1))) : ℝ)) /
          ((Fintype.card (Equiv.Perm U) : ℝ) *
            ((Fintype.card (Equiv.Perm (Fin (i + 1))) : ℝ) *
              (Fintype.card (Equiv.Perm (Fin (j + 1))) : ℝ)))
        = ((#{σ : Equiv.Perm U | σ ⟨a, haU⟩ = eU.symm lastU} : ℝ) / (Fintype.card (Equiv.Perm U) : ℝ)) *
            ((#{τ : Equiv.Perm (Fin (i + 1)) | τ 0 = Fin.last i} : ℝ) /
              (Fintype.card (Equiv.Perm (Fin (i + 1))) : ℝ)) := by
          field_simp [hJ_pos.ne']
      _ = (1 / (U.card : ℝ)) * (1 / ((i : ℝ) + 1)) := by rw [h1, h2]
      _ = rankP i / (U.card : ℝ) := by simp [rankP]; ring
  have hevD_card : (evD.card : ℝ) / (Fintype.card Ω : ℝ) = rankP j / (U.card : ℝ) := by
    have hfilt : evD.card =
        #{σ : Equiv.Perm U | σ ⟨d, hdU⟩ = eU.symm lastU} *
        Fintype.card (Equiv.Perm (Fin (i + 1))) *
        #{τ : Equiv.Perm (Fin (j + 1)) | τ 0 = Fin.last j} := by
      let fD := Finset.univ.filter (fun σ : Equiv.Perm U => σ ⟨d, hdU⟩ = eU.symm lastU)
      let fI := (Finset.univ : Finset (Equiv.Perm (Fin (i + 1))))
      let fJ := Finset.univ.filter (fun τ : Equiv.Perm (Fin (j + 1)) => τ 0 = Fin.last j)
      have hevD_eq : evD = fD ×ˢ (fI ×ˢ fJ) := by
        ext ⟨σ, τ, ρ⟩
        dsimp only [evD, fD, fI, fJ, Ω]
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        rw [← Equiv.eq_symm_apply]
      rw [hevD_eq, Finset.card_product, Finset.card_product, Finset.card_univ, mul_assoc]
    rw [hfilt, Fintype.card_prod, Fintype.card_prod]
    push_cast
    have hI_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (i + 1))) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin (i + 1)))
    have h1 := perm_fiber_prob (⟨d, hdU⟩ : U) (eU.symm lastU)
    have h2 := perm_fiber_prob (0 : Fin (j + 1)) (Fin.last j)
    have hcardU : (Fintype.card U : ℝ) = (U.card : ℝ) := by norm_cast; exact Fintype.card_coe U
    have hcardJ : (Fintype.card (Fin (j + 1)) : ℝ) = (j : ℝ) + 1 := by simp
    rw [hcardU] at h1
    rw [hcardJ] at h2
    calc ((#{σ : Equiv.Perm U | σ ⟨d, hdU⟩ = eU.symm lastU} : ℝ) *
            (Fintype.card (Equiv.Perm (Fin (i + 1))) : ℝ) *
            (#{τ : Equiv.Perm (Fin (j + 1)) | τ 0 = Fin.last j} : ℝ)) /
          ((Fintype.card (Equiv.Perm U) : ℝ) *
            ((Fintype.card (Equiv.Perm (Fin (i + 1))) : ℝ) *
              (Fintype.card (Equiv.Perm (Fin (j + 1))) : ℝ)))
        = ((#{σ : Equiv.Perm U | σ ⟨d, hdU⟩ = eU.symm lastU} : ℝ) / (Fintype.card (Equiv.Perm U) : ℝ)) *
            ((#{τ : Equiv.Perm (Fin (j + 1)) | τ 0 = Fin.last j} : ℝ) /
              (Fintype.card (Equiv.Perm (Fin (j + 1))) : ℝ)) := by
          field_simp [hI_pos.ne']
      _ = (1 / (U.card : ℝ)) * (1 / ((j : ℝ) + 1)) := by rw [h1, h2]
      _ = rankP j / (U.card : ℝ) := by simp [rankP]; ring
  rw [Finset.card_union_of_disjoint hdisj]
  push_cast
  rw [add_div, hevA_card, hevD_card, ← add_div]
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU
  have hden_le : (U.card : ℝ) ≤ ((2 + 2 * m + b - i - j : ℕ) : ℝ) := by exact_mod_cast hU_card
  have hnum_nonneg : 0 ≤ rankP i + rankP j := add_nonneg (rankP_pos i).le (rankP_pos j).le
  calc yUnionWeight n b
      ≤ yUnionWeight m b := yUnionWeight_mono_left hmn b
    _ ≤ (rankP i + rankP j) / ((2 + 2 * m + b - i - j : ℕ) : ℝ) :=
        yUnionWeight_le m b i j hi_le_m hj_le_m
    _ ≤ (rankP i + rankP j) / (U.card : ℝ) :=
        div_le_div_of_nonneg_left hnum_nonneg hU_pos hden_le

/-- **X-root extra hint 1/6 probability** (`entropy.md` §4.1, `SPEC.md` §4.2):
For any 3-element rank ordering `Equiv.Perm (Fin 3)` (representing `(v, R, a)` when `v ≠ a` or `(a, R, d)` when `v = a`),
the strict order event `σ 0 < σ 1 ∧ σ 1 < σ 2` has exact probability `1 / 6`, and is disjoint from `E₁`
(which requires `σ 2 < σ 1`). -/
theorem x_root_extra_hint_prob :
    let evExtra := Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 1 ∧ σ 1 < σ 2)
    let evE1 := Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 2 < σ 1)
    Disjoint evExtra evE1 ∧
      (evExtra.card : ℝ) / (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 1 / 6 := by
  intro evExtra evE1
  have hdisj : Disjoint evExtra evE1 := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [evExtra, evE1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1.2 h2
  have huniq : evExtra = {1} := by
    ext σ
    simp only [evExtra, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨h01, h12⟩
      have h0 : σ 0 = 0 := by
        have hlt2 : (σ 0 : ℕ) + 2 ≤ (σ 2 : ℕ) := by
          have : (σ 0 : ℕ) < (σ 1 : ℕ) := h01
          have : (σ 1 : ℕ) < (σ 2 : ℕ) := h12
          omega
        have h2lt : (σ 2 : ℕ) < 3 := (σ 2).isLt
        exact Fin.ext (by omega)
      have h1 : σ 1 = 1 := by
        have : (σ 0 : ℕ) < (σ 1 : ℕ) := h01
        have : (σ 1 : ℕ) < (σ 2 : ℕ) := h12
        have : (σ 2 : ℕ) < 3 := (σ 2).isLt
        rw [h0] at h01
        exact Fin.ext (by omega)
      have h2 : σ 2 = 2 := by
        have : (σ 1 : ℕ) < (σ 2 : ℕ) := h12
        have : (σ 2 : ℕ) < 3 := (σ 2).isLt
        rw [h1] at h12
        exact Fin.ext (by omega)
      ext i
      rcases i with ⟨_ | _ | _ | k, hi⟩
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
      · exact congrArg Fin.val h2
      · omega
    · intro h
      subst h
      simp
  refine ⟨hdisj, ?_⟩
  rw [huniq, Finset.card_singleton, Fintype.card_perm, Fintype.card_fin]
  norm_num

end RankProbabilitiesAndBounds

section ThinningRegularity

/-- Probability of selecting layer `j` given survival in `E_j \ {chosen ≥ j + 1}`. -/
noncomputable def thinningChooseProb (a w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if a j = w (j + 1) then 0 else (w j - w (j + 1)) / (a j - w (j + 1))

/-- Cumulative mass assigned to layers `≥ j` by backward randomized thinning (`entropy.md` §4.4). -/
noncomputable def thinningMassGe {Ω : Type*} [DecidableEq Ω] (E : ℕ → Finset Ω)
    (a w : ℕ → ℝ) (s : ℕ) : ℕ → Ω → ℝ
  | j, ω =>
      if _h : j ≤ s then
        let mg := thinningMassGe E a w s (j + 1) ω
        mg + (if ω ∈ E j then thinningChooseProb a w j * (1 - mg) else 0)
      else 0
termination_by j _ => s + 1 - j

/-- Mass assigned specifically to layer `j` (`entropy.md` §4.4). -/
noncomputable def thinningMassAt {Ω : Type*} [DecidableEq Ω] (E : ℕ → Finset Ω)
    (a w : ℕ → ℝ) (s : ℕ) (j : ℕ) (ω : Ω) : ℝ :=
  if j ≤ s then
    let mg := thinningMassGe E a w s (j + 1) ω
    if ω ∈ E j then thinningChooseProb a w j * (1 - mg) else 0
  else 0

/-- **Thinning layer regularity** (`entropy.md` §4.4, `SPEC.md` §4.2):
For nested events `E_0 ⊇ E_1 ⊇ ... ⊇ E_s` with `a_j = Pr(E_j) ≥ w_j` and `1 = w_0 ≥ w_1 ≥ ... ≥ w_{s+1} = 0`,
backward thinning preserves `{chosen ≥ j} ⊆ E_j`, achieves `Pr(chosen ≥ j) = w_j` and
`Pr(chosen = j) = w_j - w_{j+1}`, and handles the zero-denominator branch `a_j = w_{j+1} → w_j = w_{j+1}`. -/
theorem thinning_layer_regularity {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → ℝ) (hP_nonneg : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω, P ω = 1)
    (s : ℕ) (E : ℕ → Finset Ω)
    (hE_nest : ∀ j ≤ s, E (j + 1) ⊆ E j)
    (w : ℕ → ℝ) (hw_end : w (s + 1) = 0)
    (hw_mono : ∀ j ≤ s, w (j + 1) ≤ w j)
    (hw_le : ∀ j ≤ s, w j ≤ ∑ ω ∈ E j, P ω) :
    let a : ℕ → ℝ := fun j => ∑ ω ∈ E j, P ω
    (∀ j ≤ s, 0 ≤ thinningChooseProb a w j ∧ thinningChooseProb a w j ≤ 1) ∧
    (∀ j ≤ s + 1,
      (∀ ω, 0 ≤ thinningMassGe E a w s j ω ∧ thinningMassGe E a w s j ω ≤ 1) ∧
      (∀ ω, ω ∉ E j → thinningMassGe E a w s j ω = 0) ∧
      (∑ ω : Ω, P ω * thinningMassGe E a w s j ω = w j)) ∧
    (∀ j ≤ s,
      (a j = w (j + 1) → w j = w (j + 1)) ∧
      (∑ ω : Ω, P ω * thinningMassAt E a w s j ω = w j - w (j + 1))) := by
  intro a
  have hzero_denom : ∀ j ≤ s, a j = w (j + 1) → w j = w (j + 1) := fun j hj heq => by
    have h1 := hw_mono j hj
    have h2 := hw_le j hj
    change w j ≤ a j at h2
    linarith
  have hp_bounds : ∀ j ≤ s, 0 ≤ thinningChooseProb a w j ∧ thinningChooseProb a w j ≤ 1 := by
    intro j hj
    unfold thinningChooseProb
    split_ifs with heq
    · exact ⟨le_rfl, zero_le_one⟩
    · have h1 := hw_mono j hj
      have h2 := hw_le j hj
      change w j ≤ a j at h2
      have hden_pos : 0 < a j - w (j + 1) := lt_of_le_of_ne (sub_nonneg.mpr (h1.trans h2)) (Ne.symm (sub_ne_zero.mpr heq))
      constructor
      · exact div_nonneg (sub_nonneg.mpr h1) hden_pos.le
      · rw [div_le_one hden_pos]
        linarith
  have hge_inv : ∀ k ≤ s + 1,
      let j := s + 1 - k
      (∀ ω, 0 ≤ thinningMassGe E a w s j ω ∧ thinningMassGe E a w s j ω ≤ 1) ∧
      (∀ ω, ω ∉ E j → thinningMassGe E a w s j ω = 0) ∧
      (∑ ω : Ω, P ω * thinningMassGe E a w s j ω = w j) := by
    intro k
    induction k with
    | zero =>
        intro _
        have hj_eq : s + 1 - 0 = s + 1 := rfl
        have hnot : ¬ (s + 1 ≤ s) := by omega
        have hzero : ∀ ω, thinningMassGe E a w s (s + 1) ω = 0 := fun ω => by
          rw [thinningMassGe]
          simp only [hnot, ↓reduceDIte]
        simp only [hj_eq, hw_end]
        refine ⟨fun ω => by rw [hzero]; exact ⟨le_rfl, zero_le_one⟩,
                fun ω _ => hzero ω, ?_⟩
        simp [hzero]
    | succ k ih =>
        intro hk
        have hk_le : k ≤ s + 1 := Nat.le_of_succ_le hk
        have hih := ih hk_le
        let j := s + 1 - (k + 1)
        have hj_le : j ≤ s := by omega
        have hj_succ : j + 1 = s + 1 - k := by omega
        rcases hih with ⟨hmg_b, hmg_supp, hmg_sum⟩
        rw [← hj_succ] at hmg_b hmg_supp hmg_sum
        have hp_j := hp_bounds j hj_le
        have hstep : ∀ ω, thinningMassGe E a w s j ω =
            thinningMassGe E a w s (j + 1) ω + thinningMassAt E a w s j ω := fun ω => by
          conv_lhs => rw [thinningMassGe]
          simp only [hj_le, ↓reduceDIte, thinningMassAt, ↓reduceIte]
        have hat_eq : ∀ ω, thinningMassAt E a w s j ω =
            if ω ∈ E j then thinningChooseProb a w j * (1 - thinningMassGe E a w s (j + 1) ω) else 0 := fun ω => by
          simp [thinningMassAt, hj_le]
        have hb_j : ∀ ω, 0 ≤ thinningMassGe E a w s j ω ∧ thinningMassGe E a w s j ω ≤ 1 := by
          intro ω
          rw [hstep ω, hat_eq ω]
          have h01 := hmg_b ω
          by_cases hmem : ω ∈ E j
          · simp only [hmem, ↓reduceIte]
            constructor
            · have : 0 ≤ thinningChooseProb a w j * (1 - thinningMassGe E a w s (j + 1) ω) :=
                mul_nonneg hp_j.1 (sub_nonneg.mpr h01.2)
              linarith
            · have hmul : thinningChooseProb a w j * (1 - thinningMassGe E a w s (j + 1) ω) ≤
                  1 * (1 - thinningMassGe E a w s (j + 1) ω) :=
                mul_le_mul_of_nonneg_right hp_j.2 (sub_nonneg.mpr h01.2)
              linarith
          · simp [hmem, h01]
        have hsupp_j : ∀ ω, ω ∉ E j → thinningMassGe E a w s j ω = 0 := by
          intro ω hnot
          rw [hstep ω, hat_eq ω]
          have hnot1 : ω ∉ E (j + 1) := fun h => hnot (hE_nest j hj_le h)
          simp [hnot, hmg_supp ω hnot1]
        have hsum_at : ∑ ω : Ω, P ω * thinningMassAt E a w s j ω = w j - w (j + 1) := by
          simp_rw [hat_eq]
          have hfilter : (∑ ω : Ω, P ω * if ω ∈ E j then thinningChooseProb a w j * (1 - thinningMassGe E a w s (j + 1) ω) else 0) =
              thinningChooseProb a w j * ∑ ω ∈ E j, P ω * (1 - thinningMassGe E a w s (j + 1) ω) := by
            calc (∑ ω : Ω, P ω * if ω ∈ E j then thinningChooseProb a w j * (1 - thinningMassGe E a w s (j + 1) ω) else 0)
                = ∑ ω : Ω, if ω ∈ E j then thinningChooseProb a w j * (P ω * (1 - thinningMassGe E a w s (j + 1) ω)) else 0 := by
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  split_ifs <;> ring
              _ = ∑ ω ∈ E j, thinningChooseProb a w j * (P ω * (1 - thinningMassGe E a w s (j + 1) ω)) := by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              _ = thinningChooseProb a w j * ∑ ω ∈ E j, P ω * (1 - thinningMassGe E a w s (j + 1) ω) := by
                  rw [← Finset.mul_sum]
          rw [hfilter]
          have hEj_mg : ∑ ω ∈ E j, P ω * thinningMassGe E a w s (j + 1) ω = w (j + 1) := by
            calc ∑ ω ∈ E j, P ω * thinningMassGe E a w s (j + 1) ω
                = ∑ ω : Ω, P ω * thinningMassGe E a w s (j + 1) ω := by
                  refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hnot => ?_
                  have hnot1 : ω ∉ E (j + 1) := fun h => hnot (hE_nest j hj_le h)
                  simp [hmg_supp ω hnot1]
              _ = w (j + 1) := hmg_sum
          have hEj_diff : ∑ ω ∈ E j, P ω * (1 - thinningMassGe E a w s (j + 1) ω) = a j - w (j + 1) := by
            calc ∑ ω ∈ E j, P ω * (1 - thinningMassGe E a w s (j + 1) ω)
                = (∑ ω ∈ E j, P ω) - ∑ ω ∈ E j, P ω * thinningMassGe E a w s (j + 1) ω := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun ω _ => by ring
              _ = a j - w (j + 1) := by rw [hEj_mg]
          rw [hEj_diff]
          unfold thinningChooseProb
          split_ifs with heq
          · have hw_eq := hzero_denom j hj_le heq
            rw [hw_eq]
            ring
          · have hden_ne : a j - w (j + 1) ≠ 0 := sub_ne_zero.mpr heq
            field_simp [hden_ne]
        have hsum_j : ∑ ω : Ω, P ω * thinningMassGe E a w s j ω = w j := by
          calc ∑ ω : Ω, P ω * thinningMassGe E a w s j ω
              = ∑ ω : Ω, (P ω * thinningMassGe E a w s (j + 1) ω + P ω * thinningMassAt E a w s j ω) := by
                refine Finset.sum_congr rfl fun ω _ => by rw [hstep ω]; ring
            _ = (∑ ω : Ω, P ω * thinningMassGe E a w s (j + 1) ω) + ∑ ω : Ω, P ω * thinningMassAt E a w s j ω :=
                Finset.sum_add_distrib
            _ = w (j + 1) + (w j - w (j + 1)) := by rw [hmg_sum, hsum_at]
            _ = w j := by ring
        exact ⟨hb_j, hsupp_j, hsum_j⟩
  have hge_all : ∀ j ≤ s + 1,
      (∀ ω, 0 ≤ thinningMassGe E a w s j ω ∧ thinningMassGe E a w s j ω ≤ 1) ∧
      (∀ ω, ω ∉ E j → thinningMassGe E a w s j ω = 0) ∧
      (∑ ω : Ω, P ω * thinningMassGe E a w s j ω = w j) := by
    intro j hj
    have hk : s + 1 - j ≤ s + 1 := Nat.sub_le (s + 1) j
    have hj_eq : s + 1 - (s + 1 - j) = j := by omega
    simpa [hj_eq] using hge_inv (s + 1 - j) hk
  refine ⟨hp_bounds, hge_all, ?_⟩
  intro j hj
  refine ⟨hzero_denom j hj, ?_⟩
  have hstep : ∀ ω, thinningMassGe E a w s j ω =
      thinningMassGe E a w s (j + 1) ω + thinningMassAt E a w s j ω := fun ω => by
    conv_lhs => rw [thinningMassGe]
    simp only [hj, ↓reduceDIte, thinningMassAt, ↓reduceIte]
  have hsum_j := (hge_all j (Nat.le_succ_of_le hj)).2.2
  have hsum_j1 := (hge_all (j + 1) (Nat.succ_le_succ hj)).2.2
  have hsplit : ∑ ω : Ω, P ω * thinningMassGe E a w s j ω =
      (∑ ω : Ω, P ω * thinningMassGe E a w s (j + 1) ω) +
      ∑ ω : Ω, P ω * thinningMassAt E a w s j ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => by rw [hstep ω]; ring
  linarith

end ThinningRegularity

end R304S79.Entropy
