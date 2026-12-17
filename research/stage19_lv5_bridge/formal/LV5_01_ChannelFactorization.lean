import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# EM-FloatFormer Stage 19 LV5 Bridge — Channel Factorization & Bargmann Holonomy

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e5`) formalization for Stage 19 LV5 Bridge:

## Part A — General Adaptive Multi-Channel Factorization (`R_n(B, r) = ρ_r D_n(B)`)
1. `allMissTrace_length_le`: every depth-`≤ r` adaptive channel tree has all-miss trace length `≤ r`.
2. `allMissFinset_card_le`: every depth-`≤ r` adaptive channel tree probes at most `r` distinct channels
   along its all-miss path.
3. `adaptive_all_miss_collapse`: if no channel in `allMissTrace t` belongs to `S_θ`, execution of the
   adaptive strategy on world `θ` collapses identically to the blind output `allMissGuess t`.
4. `finset_minimax_pushforward`: any minimax miss lower bound `ρ` over distributions on `≤ r`-element
   subsets of a finite channel universe `C` pushes forward to every randomized adaptive strategy.
5. `conditional_miss_factorization_lower`: conditioning on the blind-error event yields a world `θ`
   whose actual error probability is at least `ρ * p_bot` (handling both `p_bot > 0` and `p_bot = 0`).
6. `independent_mix_upper`: combining an independent channel-list lottery (worst-case miss `≤ ρ`) with
   an independent blind fallback decoder (worst-case error `≤ D`) achieves error `≤ ρ * D` uniformly on
   every `(x, i, θ)`.
7. `det_sealing_pigeonhole_half`: any deterministic encoder `E : (Fin n → Bool) → Fin M` with `M < 2^n`
   has a colliding pair `x ≠ y` differing at some coordinate `i`, forcing error on at least one of
   `(x, i)` or `(y, i)` for every deterministic decoder and worst-case error `≥ 1/2` for every
   randomized blind decoder.
8. `factorization_breaks_with_prior_cue`: concrete 2-world, 2-channel, `n = 2`, `B = 1` bit witness
   where `ρ_1 = 1/2` and `D_2(1) ≥ 1/2` (benchmark `ρ_1 D_2(1) ≥ 1/4`), yet leaking 1 bit of world cue
   `θ` enables a 1-probe strategy with exact `0` error on every `(x, i, θ)`.

## Part B — EM-FloatFormer `B0` Complex `U(1)` Operator & `k = 2` vs `k = 3` Bargmann Holonomy
9.  `b0_local_u1_gauge_transform`: rotating `u` by `φ_u` and `v` by `φ_v` transforms `gram2 u v` by
    `exp(I * (φ_v - φ_u))`.
10. `b0_global_u1_invariance`: common global `U(1)` phase rotation leaves every `gram2 u v` invariant.
11. `b0_pair_modulus_local_invariant`: independent local `U(1)` phase rotations preserve both
    `Complex.normSq (gram2 u v)` and `‖gram2 u v‖`.
12. `bargmann_triangle_holonomy_local_u1_invariant`: the `k = 3` Bargmann triple product
    `bargmann3 u v w = gram2 u v * gram2 v w * gram2 w u` is strictly invariant under independent
    local per-burst `U(1)` gauge rotations `(φ_u, φ_v, φ_w)`.
13. `power_only_erases_phase_and_holonomy`: exact quarter-turn `C4` rotation `z ↦ I * z` preserves
    pointwise power `Complex.normSq` while rotating `Im(gram2 u (rotQ4 v)) = Re(gram2 u v)` and
    flipping `Im(gram2 u (rotQ4 (rotQ4 v))) = -Im(gram2 u v)`; complex conjugation preserves pointwise
    power while flipping `Im(bargmann3)` sign.
14. `k2_vs_k3_algebraic_separation`: explicit 3-burst complex witnesses agreeing on all `k = 1`
    pointwise powers and all `k = 2` pairwise moduli (and real parts), yet exhibiting opposite
    `k = 3` Bargmann chirality `Im(bargmann3) = +1` vs `-1` and residing in distinct `U(1)^3` orbits.

All public theorems are audited strictly against `{propext, Classical.choice, Quot.sound}`
with `-DwarningAsError=true`.
-/

namespace Stage19LV5.ChannelFactorization

open scoped BigOperators

/-! ## Part A: Adaptive Multi-Channel Query Trees & Factorization Definitions -/

/-- Adaptive multi-channel query tree over channel universe `C` with query budget at most `r`.
At each internal node, channel `c` is probed: on a valid-channel hit, the oracle reveals the true
target bit and the tree outputs `onHit target`; on a miss (`⊥`), execution continues adaptively to
`onMiss` with budget decremented by `1`. -/
inductive AdaptiveChannelTree (C : Type*) : ℕ → Type _
  | guess {r : ℕ} (b : Bool) : AdaptiveChannelTree C r
  | probe {r : ℕ} (c : C) (onHit : Bool → Bool) (onMiss : AdaptiveChannelTree C r) :
      AdaptiveChannelTree C (r + 1)

/-- Deterministic sequence of channels probed along the all-miss (`⊥`) path. -/
def allMissTrace {C : Type*} : ∀ {r : ℕ}, AdaptiveChannelTree C r → List C
  | _, .guess _ => []
  | _, .probe c _ onMiss => c :: allMissTrace onMiss

/-- Deterministic blind fallback guess produced along the all-miss (`⊥`) path. -/
def allMissGuess {C : Type*} : ∀ {r : ℕ}, AdaptiveChannelTree C r → Bool
  | _, .guess b => b
  | _, .probe _ _ onMiss => allMissGuess onMiss

/-- Finset of distinct channels probed along the all-miss (`⊥`) path. -/
def allMissFinset {C : Type*} [DecidableEq C] {r : ℕ} (t : AdaptiveChannelTree C r) : Finset C :=
  (allMissTrace t).toFinset

/-- Execution semantics of an adaptive channel tree under world validity predicate `valid : C → Prop`
and true target bit `target : Bool`. -/
noncomputable def evalTree {C : Type*} (valid : C → Prop) (target : Bool) :
    ∀ {r : ℕ}, AdaptiveChannelTree C r → Bool
  | _, .guess b => b
  | _, .probe c onHit onMiss =>
      @ite Bool (valid c) (Classical.propDecidable (valid c))
        (onHit target)
        (evalTree valid target onMiss)

/-- The event that every channel on the all-miss trace of `t` is invalid under `valid`. -/
def allMissEvent {C : Type*} {r : ℕ} (t : AdaptiveChannelTree C r) (valid : C → Prop) : Prop :=
  ∀ c ∈ allMissTrace t, ¬ valid c

/-- Real-valued `{0, 1}` indicator of a proposition `P`. -/
noncomputable def ind (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) 1 0

/-- Finite probability distribution weights `w : U → ℝ` (nonnegative and summing to `1`). -/
def IsProbWeight {U : Type*} [Fintype U] (w : U → ℝ) : Prop :=
  (∀ u : U, 0 ≤ w u) ∧ (∑ u : U, w u) = 1

/-- Blind error probability `p_⊥` along the all-miss fallback path of a randomized adaptive strategy. -/
noncomputable def blindErrProb {C U : Type*} [Fintype U] {r : ℕ}
    (w : U → ℝ) (strat : U → AdaptiveChannelTree C r) (target : Bool) : ℝ :=
  ∑ u : U, w u * ind (allMissGuess (strat u) ≠ target)

/-- Actual error probability of a randomized adaptive strategy under world validity `valid`. -/
noncomputable def actualErrProb {C U : Type*} [Fintype U] {r : ℕ}
    (w : U → ℝ) (strat : U → AdaptiveChannelTree C r) (valid : C → Prop) (target : Bool) : ℝ :=
  ∑ u : U, w u * ind (evalTree valid target (strat u) ≠ target)

/-- Miss probability of a randomized probe-list distribution `μ` under world validity `valid`. -/
noncomputable def missProb {C U : Type*} [Fintype U]
    (μ : U → ℝ) (probes : U → List C) (valid : C → Prop) : ℝ :=
  ∑ u : U, μ u * ind (∀ c ∈ probes u, ¬ valid c)

/-- Construct a non-adaptive channel-probing tree from a channel list `cs` of length `≤ r`
(outputting the revealed bit verbatim on any hit, and falling back to `b` on all-miss). -/
def buildListTree {C : Type*} :
    ∀ (r : ℕ) (cs : List C), cs.length ≤ r → Bool → AdaptiveChannelTree C r
  | _, [], _, b => .guess b
  | 0, _ :: _, h, _ => False.elim (Nat.not_succ_le_zero _ h)
  | r + 1, c :: rest, h, b =>
      .probe c id (buildListTree r rest (Nat.le_of_succ_le_succ h) b)

/-- Concrete 2-world, 2-channel instance where world `θ : Bool` opens only channel `c = θ`. -/
def cueWorldValid (θ c : Bool) : Prop :=
  c = θ

/-- Deterministic 1-probe tree driven by a 1-bit world cue `m : Bool`. -/
def cueOneProbeTree (m : Bool) : AdaptiveChannelTree Bool 1 :=
  .probe m id (.guess false)

/-! ## Private Helpers for Part A -/

private lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by
  unfold ind
  split_ifs <;> norm_num

private lemma ind_pos_of_true {P : Prop} (h : P) : ind P = 1 := by
  unfold ind
  exact ite_eq_left h

private lemma ind_zero_of_false {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind
  exact ite_eq_right h

private lemma ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  by_cases hp : P
  · rw [ind_pos_of_true hp, ind_pos_of_true (h.mp hp)]
  · rw [ind_zero_of_false hp, ind_zero_of_false (fun hq => hp (h.mpr hq))]

private lemma ind_bool_pair_sum {x y : Bool} (hxy : x ≠ y) (b : Bool) :
    ind (b ≠ x) + ind (b ≠ y) = 1 := by
  cases x <;> cases y <;> cases b
  · exact absurd rfl hxy
  · exact absurd rfl hxy
  · rw [ind_zero_of_false (by decide), ind_pos_of_true (by decide)]; norm_num
  · rw [ind_pos_of_true (by decide), ind_zero_of_false (by decide)]; norm_num
  · rw [ind_pos_of_true (by decide), ind_zero_of_false (by decide)]; norm_num
  · rw [ind_zero_of_false (by decide), ind_pos_of_true (by decide)]; norm_num
  · exact absurd rfl hxy
  · exact absurd rfl hxy

private lemma allMissTrace_buildListTree {C : Type*} :
    ∀ (r : ℕ) (cs : List C) (h : cs.length ≤ r) (b : Bool),
      allMissTrace (buildListTree r cs h b) = cs
  | r, [], _, _ => by cases r <;> rfl
  | 0, _ :: _, h, _ => False.elim (Nat.not_succ_le_zero _ h)
  | r + 1, c :: rest, h, b => by
      simp only [buildListTree, allMissTrace]
      rw [allMissTrace_buildListTree r rest (Nat.le_of_succ_le_succ h) b]

private lemma allMissGuess_buildListTree {C : Type*} :
    ∀ (r : ℕ) (cs : List C) (h : cs.length ≤ r) (b : Bool),
      allMissGuess (buildListTree r cs h b) = b
  | r, [], _, _ => by cases r <;> rfl
  | 0, _ :: _, h, _ => False.elim (Nat.not_succ_le_zero _ h)
  | r + 1, _ :: rest, h, b => by
      simp only [buildListTree, allMissGuess]
      exact allMissGuess_buildListTree r rest (Nat.le_of_succ_le_succ h) b

private lemma evalTree_buildListTree_hit {C : Type*} (valid : C → Prop) (target : Bool) :
    ∀ (r : ℕ) (cs : List C) (h : cs.length ≤ r) (b : Bool),
      (∃ c ∈ cs, valid c) → evalTree valid target (buildListTree r cs h b) = target
  | _, [], _, _, ⟨_, hc, _⟩ => by cases hc
  | 0, _ :: _, h, _, _ => False.elim (Nat.not_succ_le_zero _ h)
  | r + 1, c :: rest, h, b, ⟨c', hc', hval⟩ => by
      simp only [buildListTree, evalTree]
      by_cases hc : valid c
      · rw [ite_eq_left hc]
        rfl
      · rw [ite_eq_right hc]
        rcases List.mem_cons.mp hc' with rfl | hmem
        · exact absurd hval hc
        · exact evalTree_buildListTree_hit valid target r rest (Nat.le_of_succ_le_succ h) b
            ⟨c', hmem, hval⟩

private lemma ind_evalTree_buildListTree {C : Type*} (valid : C → Prop) (target : Bool)
    (r : ℕ) (cs : List C) (h : cs.length ≤ r) (b : Bool) :
    ind (evalTree valid target (buildListTree r cs h b) ≠ target) =
      ind (∀ c ∈ cs, ¬ valid c) * ind (b ≠ target) := by
  by_cases hall : ∀ c ∈ cs, ¬ valid c
  · have heval : evalTree valid target (buildListTree r cs h b) = b := by
      have hcol : evalTree valid target (buildListTree r cs h b) =
          allMissGuess (buildListTree r cs h b) := by
        induction r generalizing cs with
        | zero =>
          cases cs with
          | nil => rfl
          | cons c rest => exact False.elim (Nat.not_succ_le_zero _ h)
        | succ r ih =>
          cases cs with
          | nil => rfl
          | cons c rest =>
            simp only [buildListTree, evalTree, allMissGuess]
            have hc : ¬ valid c := hall c List.mem_cons_self
            rw [ite_eq_right hc]
            exact ih rest (Nat.le_of_succ_le_succ h)
              (fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
      rw [hcol, allMissGuess_buildListTree]
    rw [heval, ind_pos_of_true hall, one_mul]
  · have hex : ∃ c ∈ cs, valid c := by
      by_contra hno
      apply hall
      intro c hc hval
      exact hno ⟨c, hc, hval⟩
    have heval : evalTree valid target (buildListTree r cs h b) = target :=
      evalTree_buildListTree_hit valid target r cs h b hex
    rw [heval, ind_zero_of_false (not_not.mpr rfl), ind_zero_of_false hall, zero_mul]

private lemma cue_list_miss_sum_ge_one (cs : List Bool) (hlen : cs.length ≤ 1) :
    (1 : ℝ) ≤ ind (∀ c ∈ cs, ¬ cueWorldValid false c) + ind (∀ c ∈ cs, ¬ cueWorldValid true c) := by
  cases cs with
  | nil =>
    rw [ind_pos_of_true (by simp), ind_pos_of_true (by simp)]
    norm_num
  | cons c rest =>
    cases rest with
    | nil =>
      cases c
      · rw [ind_zero_of_false (by intro h; exact h false List.mem_cons_self rfl),
            ind_pos_of_true (by
              intro x hx
              rcases List.mem_singleton.mp hx with rfl
              unfold cueWorldValid
              decide)]
        norm_num
      · rw [ind_pos_of_true (by
              intro x hx
              rcases List.mem_singleton.mp hx with rfl
              unfold cueWorldValid
              decide),
            ind_zero_of_false (by intro h; exact h true List.mem_cons_self rfl)]
        norm_num
    | cons _ _ =>
      simp only [List.length_cons] at hlen
      omega

/-! ## Part A: Public Theorems -/

/-- **Theorem 1 (`allMissTrace_length_le`)**:
Every adaptive channel tree of budget `r` probes at most `r` channels along its all-miss path. -/
theorem allMissTrace_length_le {C : Type*} :
    ∀ {r : ℕ} (t : AdaptiveChannelTree C r), (allMissTrace t).length ≤ r
  | r, .guess _ => Nat.zero_le r
  | _, .probe _ _ onMiss => Nat.succ_le_succ (allMissTrace_length_le onMiss)

/-- **Theorem 2 (`allMissFinset_card_le`)**:
Every adaptive channel tree of budget `r` touches at most `r` distinct channels along its
all-miss path. -/
theorem allMissFinset_card_le {C : Type*} [DecidableEq C] {r : ℕ}
    (t : AdaptiveChannelTree C r) :
    (allMissFinset t).card ≤ r :=
  le_trans (List.toFinset_card_le (allMissTrace t)) (allMissTrace_length_le t)

/-- **Theorem 3 (`adaptive_all_miss_collapse`)**:
If none of the channels in `allMissTrace t` belongs to the valid set `valid`, then executing
the adaptive strategy `t` produces the exact same output as the blind fallback `allMissGuess t`,
regardless of the adaptivity of `t` or the true target bit `target`. -/
theorem adaptive_all_miss_collapse {C : Type*} {r : ℕ}
    (t : AdaptiveChannelTree C r) (valid : C → Prop) (target : Bool)
    (hMiss : allMissEvent t valid) :
    evalTree valid target t = allMissGuess t := by
  induction t with
  | guess b => rfl
  | probe c onHit onMiss ih =>
    simp only [evalTree, allMissGuess]
    have hc : ¬ valid c := hMiss c List.mem_cons_self
    rw [ite_eq_right hc]
    exact ih (fun c' hc' => hMiss c' (List.mem_cons_of_mem c hc'))

/-- **Theorem 4 (`finset_minimax_pushforward`)**:
If `ρ` lower-bounds the worst-case miss probability over every probability distribution on
`≤ r`-element subsets of a finite channel universe `C`, then `ρ` also lower-bounds the worst-case
all-miss probability of every randomized adaptive channel tree strategy `strat : U → AdaptiveChannelTree C r`. -/
theorem finset_minimax_pushforward {C Theta U : Type*}
    [Fintype C] [DecidableEq C] [Fintype U]
    {r : ℕ} (S : Theta → C → Prop) (ρ : ℝ)
    (hMinimax : ∀ ν : {A : Finset C // A.card ≤ r} → ℝ, IsProbWeight ν →
      ∃ θ : Theta, ρ ≤ ∑ A : {A : Finset C // A.card ≤ r}, ν A * ind (∀ c ∈ A.1, ¬ S θ c))
    (strat : U → AdaptiveChannelTree C r) (μ : U → ℝ) (hμ : IsProbWeight μ) :
    ∃ θ : Theta, ρ ≤ missProb μ (fun u => allMissTrace (strat u)) (S θ) := by
  let f : U → {A : Finset C // A.card ≤ r} :=
    fun u => ⟨allMissFinset (strat u), allMissFinset_card_le (strat u)⟩
  let ν : {A : Finset C // A.card ≤ r} → ℝ :=
    fun A => ∑ u : U, if f u = A then μ u else 0
  have hν : IsProbWeight ν := by
    refine ⟨?_, ?_⟩
    · intro A
      refine Finset.sum_nonneg fun u _ => ?_
      split_ifs
      · exact hμ.1 u
      · exact le_refl 0
    · dsimp only [ν]
      rw [Finset.sum_comm]
      have hinner : ∀ u : U, (∑ A : {A : Finset C // A.card ≤ r}, if f u = A then μ u else 0) = μ u := by
        intro u
        rw [Finset.sum_eq_single (f u)]
        · simp
        · intro A _ hA
          exact ite_eq_right (Ne.symm hA)
        · intro hmem
          exact absurd (Finset.mem_univ (f u)) hmem
      simp_rw [hinner]
      exact hμ.2
  rcases hMinimax ν hν with ⟨θ, hθ⟩
  refine ⟨θ, ?_⟩
  have heq :
      (∑ A : {A : Finset C // A.card ≤ r}, ν A * ind (∀ c ∈ A.1, ¬ S θ c)) =
        missProb μ (fun u => allMissTrace (strat u)) (S θ) := by
    dsimp only [ν]
    unfold missProb
    have hmul : ∀ A : {A : Finset C // A.card ≤ r},
        (∑ u : U, if f u = A then μ u else 0) * ind (∀ c ∈ A.1, ¬ S θ c) =
          ∑ u : U, if f u = A then μ u * ind (∀ c ∈ A.1, ¬ S θ c) else 0 := by
      intro A
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (f u)]
    · rw [ite_eq_left rfl]
      congr 1
      apply ind_congr
      constructor
      · intro h c hc
        exact h c (List.mem_toFinset.mpr hc)
      · intro h c hc
        exact h c (List.mem_toFinset.mp hc)
    · intro A _ hA
      exact ite_eq_right (Ne.symm hA)
    · intro hmem
      exact absurd (Finset.mem_univ (f u)) hmem
  rwa [← heq]

/-- **Theorem 5 (`conditional_miss_factorization_lower`)**:
Adaptive Multi-Channel Factorization Lower Bound (`R_n(B, r) ≥ ρ_r · p_⊥`).
For any finite randomness space `U` with probability weights `w`, nonempty world index `Theta`,
valid channel family `S`, adaptive strategy `strat : U → AdaptiveChannelTree C r`, and target bit
`target`: if every probability distribution `μ` on `U` admits a world `θ` with all-miss probability
at least `ρ`, then there exists a world `θ : Theta` whose actual error probability is at least
`ρ * blindErrProb w strat target` (covering both `p_⊥ > 0` via the conditional distribution on
blind-error outcomes and `p_⊥ = 0` uniformly). -/
theorem conditional_miss_factorization_lower {C Theta U : Type*}
    [Fintype U] [Nonempty Theta] {r : ℕ}
    (S : Theta → C → Prop) (w : U → ℝ) (hw : IsProbWeight w)
    (strat : U → AdaptiveChannelTree C r) (target : Bool) (ρ : ℝ)
    (hRho : ∀ μ : U → ℝ, IsProbWeight μ →
      ∃ θ : Theta, ρ ≤ missProb μ (fun u => allMissTrace (strat u)) (S θ)) :
    ∃ θ : Theta,
      ρ * blindErrProb w strat target ≤ actualErrProb w strat (S θ) target := by
  set pBot : ℝ := blindErrProb w strat target with hpBot_def
  have hpBot_nonneg : 0 ≤ pBot := by
    rw [hpBot_def]
    unfold blindErrProb
    exact Finset.sum_nonneg fun u _ => mul_nonneg (hw.1 u) (ind_nonneg _)
  rcases eq_or_lt_of_le hpBot_nonneg with hpZero | hpPos
  · refine ⟨Classical.arbitrary Theta, ?_⟩
    rw [← hpZero, mul_zero]
    unfold actualErrProb
    exact Finset.sum_nonneg fun u _ => mul_nonneg (hw.1 u) (ind_nonneg _)
  · let μ : U → ℝ := fun u => (w u * ind (allMissGuess (strat u) ≠ target)) / pBot
    have hμ : IsProbWeight μ := by
      refine ⟨?_, ?_⟩
      · intro u
        exact div_nonneg (mul_nonneg (hw.1 u) (ind_nonneg _)) (le_of_lt hpPos)
      · dsimp only [μ]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← div_eq_mul_inv]
        exact div_self (ne_of_gt hpPos)
    rcases hRho μ hμ with ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    have hmul : ρ * pBot ≤ missProb μ (fun u => allMissTrace (strat u)) (S θ) * pBot :=
      mul_le_mul_of_nonneg_right hθ (le_of_lt hpPos)
    have hexpand :
        missProb μ (fun u => allMissTrace (strat u)) (S θ) * pBot =
          ∑ u : U,
            w u * ind (allMissGuess (strat u) ≠ target) *
              ind (∀ c ∈ allMissTrace (strat u), ¬ S θ c) := by
      unfold missProb
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [μ]
      have hpne : pBot ≠ 0 := ne_of_gt hpPos
      field_simp [hpne]
    have hpoint :
        ∑ u : U,
            w u * ind (allMissGuess (strat u) ≠ target) *
              ind (∀ c ∈ allMissTrace (strat u), ¬ S θ c) ≤
          actualErrProb w strat (S θ) target := by
      unfold actualErrProb
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases herr : allMissGuess (strat u) ≠ target
      · by_cases hmiss : ∀ c ∈ allMissTrace (strat u), ¬ S θ c
        · have hcol : evalTree (S θ) target (strat u) = allMissGuess (strat u) :=
            adaptive_all_miss_collapse (strat u) (S θ) target hmiss
          have hact : evalTree (S θ) target (strat u) ≠ target := by
            rwa [hcol]
          rw [ind_pos_of_true herr, ind_pos_of_true hmiss, ind_pos_of_true hact, mul_one, mul_one]
        · rw [ind_zero_of_false hmiss, mul_zero]
          exact mul_nonneg (hw.1 u) (ind_nonneg _)
      · rw [ind_zero_of_false herr, mul_zero, zero_mul]
        exact mul_nonneg (hw.1 u) (ind_nonneg _)
    exact le_trans hmul (by rwa [hexpand])

/-- **Theorem 6 (`independent_mix_upper`)**:
Matching Factorization Upper Bound (`R_n(B, r) ≤ ρ_r · D_n(B)`).
Combining an independent channel-set lottery `(ν, L)` with miss probability `≤ ρ` on every world `θ`
and an independent blind fallback decoder `(q, g)` with blind error `≤ D` on every `(x, i)` yields
a valid randomized adaptive strategy of budget `r` whose error equals `missProb · blindErr ≤ ρ * D`
on every `(x, i, θ)`. -/
theorem independent_mix_upper {C Theta X I V W : Type*}
    [Fintype V] [Fintype W] {r : ℕ}
    (S : Theta → C → Prop) (target : X → I → Bool)
    (ν : V → ℝ) (hν : IsProbWeight ν)
    (L : V → List C) (hLen : ∀ v : V, (L v).length ≤ r)
    (ρ : ℝ) (hMissBound : ∀ θ : Theta, missProb ν L (S θ) ≤ ρ)
    (q : W → ℝ) (hq : IsProbWeight q)
    (g : X → I → W → Bool) (D : ℝ)
    (hBlindBound : ∀ (x : X) (i : I), (∑ w : W, q w * ind (g x i w ≠ target x i)) ≤ D) :
    let wProd : V × W → ℝ := fun p => ν p.1 * q p.2
    let strat : X → I → (V × W) → AdaptiveChannelTree C r :=
      fun x i p => buildListTree r (L p.1) (hLen p.1) (g x i p.2)
    IsProbWeight wProd ∧
    (∀ (x : X) (i : I) (θ : Theta),
      actualErrProb wProd (strat x i) (S θ) (target x i) =
        missProb ν L (S θ) * (∑ w : W, q w * ind (g x i w ≠ target x i))) ∧
    (∀ (x : X) (i : I) (θ : Theta),
      actualErrProb wProd (strat x i) (S θ) (target x i) ≤ ρ * D) := by
  intro wProd strat
  have hwProd : IsProbWeight wProd := by
    refine ⟨?_, ?_⟩
    · intro p
      exact mul_nonneg (hν.1 p.1) (hq.1 p.2)
    · dsimp only [wProd]
      rw [Fintype.sum_prod_type]
      have hfactor :
          (∑ v : V, ∑ w : W, ν v * q w) = (∑ v : V, ν v) * (∑ w : W, q w) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
      rw [hfactor, hν.2, hq.2, mul_one]
  have hprodEq : ∀ (x : X) (i : I) (θ : Theta),
      actualErrProb wProd (strat x i) (S θ) (target x i) =
        missProb ν L (S θ) * (∑ w : W, q w * ind (g x i w ≠ target x i)) := by
    intro x i θ
    unfold actualErrProb missProb
    dsimp only [wProd, strat]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ind_evalTree_buildListTree (S θ) (target x i) r (L v) (hLen v) (g x i w)]
    ring
  have hprodLe : ∀ (x : X) (i : I) (θ : Theta),
      actualErrProb wProd (strat x i) (S θ) (target x i) ≤ ρ * D := by
    intro x i θ
    rw [hprodEq x i θ]
    have hmiss_nonneg : 0 ≤ missProb ν L (S θ) := by
      unfold missProb
      exact Finset.sum_nonneg fun v _ => mul_nonneg (hν.1 v) (ind_nonneg _)
    have hblind_nonneg : 0 ≤ ∑ w : W, q w * ind (g x i w ≠ target x i) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (hq.1 w) (ind_nonneg _)
    exact mul_le_mul (hMissBound θ) (hBlindBound x i) hblind_nonneg
      (le_trans hmiss_nonneg (hMissBound θ))
  exact ⟨hwProd, hprodEq, hprodLe⟩

/-- **Theorem 7 (`det_sealing_pigeonhole_half`)**:
Deterministic Pigeonhole Sealing Lower Bound.
For any deterministic encoder `E : (Fin n → Bool) → Fin M` with `M < 2^n`, there exist two
distinct histories `x ≠ y` colliding under `E` (`E x = E y`) that differ at some coordinate `i`,
forcing every deterministic blind decoder to err on at least one of `(x, i)` or `(y, i)`, and
forcing every randomized blind decoder to incur worst-case error at least `1/2` over `{x, y}`. -/
theorem det_sealing_pigeonhole_half {n M : ℕ} (hM : M < 2 ^ n)
    (E : (Fin n → Bool) → Fin M) :
    ∃ (x y : Fin n → Bool) (i : Fin n),
      x ≠ y ∧ E x = E y ∧ x i ≠ y i ∧
      (∀ dec : Fin M → Fin n → Bool, dec (E x) i ≠ x i ∨ dec (E y) i ≠ y i) ∧
      (∀ (W : Type) [Fintype W] (q : W → ℝ) (dec : W → Fin M → Fin n → Bool),
        IsProbWeight q →
        (1 / 2 : ℝ) ≤ (∑ w : W, q w * ind (dec w (E x) i ≠ x i)) ∨
        (1 / 2 : ℝ) ≤ (∑ w : W, q w * ind (dec w (E y) i ≠ y i))) := by
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin n → Bool) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hM
  rcases Fintype.exists_ne_map_eq_of_card_lt E hcard with ⟨x, y, hxy, hExy⟩
  have hdiff : ∃ i : Fin n, x i ≠ y i := by
    by_contra hall
    apply hxy
    funext i
    by_contra hne
    exact hall ⟨i, hne⟩
  rcases hdiff with ⟨i, hi⟩
  refine ⟨x, y, i, hxy, hExy, hi, ?_, ?_⟩
  · intro dec
    by_cases hx : dec (E x) i = x i
    · right
      rw [← hExy, hx]
      exact hi
    · left
      exact hx
  · intro W _ q dec hq
    set errX : ℝ := ∑ w : W, q w * ind (dec w (E x) i ≠ x i)
    set errY : ℝ := ∑ w : W, q w * ind (dec w (E y) i ≠ y i)
    have hsum : errX + errY = 1 := by
      dsimp only [errX, errY]
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ w : W,
          q w * ind (dec w (E x) i ≠ x i) + q w * ind (dec w (E y) i ≠ y i) = q w := by
        intro w
        rw [← hExy, ← mul_add, ind_bool_pair_sum hi (dec w (E x) i), mul_one]
      simp_rw [hterm]
      exact hq.2
    by_contra hlt
    push Not at hlt
    linarith

/-- **Theorem 8 (`factorization_breaks_with_prior_cue`)**:
Concrete Factorization Breakdown Theorem.
On the 2-world, 2-channel instance `cueWorldValid` (`θ, c : Bool`) with history length `n = 2`
and `B = 1` bit (`M = 2`):
1. Every randomized 1-probe strategy suffers worst-case miss probability `≥ 1/2`.
2. The uniform 1-probe lottery achieves exact miss probability `1/2` on both worlds (`ρ_1 = 1/2`).
3. Every deterministic 1-bit history-only encoder `E : (Fin 2 → Bool) → Fin 2` and randomized blind
   decoder suffers worst-case blind error `≥ 1/2` (`D_2(1) ≥ 1/2`, benchmark `ρ_1 D_2(1) ≥ 1/4`).
4. Yet when the 1-bit sealed state carries the world cue `m = θ`, the deterministic 1-probe tree
   `cueOneProbeTree θ` achieves exact `0` error on EVERY `(x, i, θ)`, strictly beating
   `(1/2) * (1/2) = 1/4`. -/
theorem factorization_breaks_with_prior_cue :
    (∀ (V : Type) [Fintype V] (μ : V → ℝ) (probes : V → List Bool),
      IsProbWeight μ → (∀ v : V, (probes v).length ≤ 1) →
      ∃ θ : Bool, (1 / 2 : ℝ) ≤ missProb μ probes (cueWorldValid θ)) ∧
    (IsProbWeight (fun _ : Bool => (1 / 2 : ℝ)) ∧
      ∀ θ : Bool, missProb (fun _ : Bool => (1 / 2 : ℝ)) (fun c => [c]) (cueWorldValid θ) = 1 / 2) ∧
    (∀ (E : (Fin 2 → Bool) → Fin 2) (W : Type) [Fintype W] (q : W → ℝ)
      (dec : W → Fin 2 → Fin 2 → Bool), IsProbWeight q →
      ∃ (x : Fin 2 → Bool) (i : Fin 2),
        (1 / 2 : ℝ) ≤ ∑ w : W, q w * ind (dec w (E x) i ≠ x i)) ∧
    (∀ (x : Fin 2 → Bool) (i : Fin 2) (θ : Bool),
      evalTree (cueWorldValid θ) (x i) (cueOneProbeTree θ) = x i ∧
      actualErrProb (fun _ : Unit => (1 : ℝ)) (fun _ => cueOneProbeTree θ)
        (cueWorldValid θ) (x i) = 0 ∧
      actualErrProb (fun _ : Unit => (1 : ℝ)) (fun _ => cueOneProbeTree θ)
        (cueWorldValid θ) (x i) < (1 / 2 : ℝ) * (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ μ probes hμ hlen
    have hsum :
        (1 : ℝ) ≤
          missProb μ probes (cueWorldValid false) + missProb μ probes (cueWorldValid true) := by
      unfold missProb
      rw [← Finset.sum_add_distrib]
      calc (1 : ℝ) = ∑ v : V, μ v := hμ.2.symm
        _ = ∑ v : V, μ v * 1 := by simp
        _ ≤ ∑ v : V,
              (μ v * ind (∀ c ∈ probes v, ¬ cueWorldValid false c) +
                μ v * ind (∀ c ∈ probes v, ¬ cueWorldValid true c)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (cue_list_miss_sum_ge_one (probes v) (hlen v)) (hμ.1 v)
    by_contra hno
    push Not at hno
    have hf := hno false
    have ht := hno true
    linarith
  · refine ⟨⟨fun _ => by norm_num, ?_⟩, ?_⟩
    · simp only [Fintype.sum_bool]
      norm_num
    · intro θ
      unfold missProb
      simp only [Fintype.sum_bool]
      cases θ
      · rw [ind_pos_of_true (by
              intro x hx
              rcases List.mem_singleton.mp hx with rfl
              unfold cueWorldValid
              decide),
            ind_zero_of_false (by intro h; exact h false List.mem_cons_self rfl)]
        norm_num
      · rw [ind_zero_of_false (by intro h; exact h true List.mem_cons_self rfl),
            ind_pos_of_true (by
              intro x hx
              rcases List.mem_singleton.mp hx with rfl
              unfold cueWorldValid
              decide)]
        norm_num
  · intro E W _ q dec hq
    rcases det_sealing_pigeonhole_half (n := 2) (M := 2) (by decide) E with
      ⟨x, y, i, _, _, _, _, hrand⟩
    rcases hrand W q dec hq with hx | hy
    · exact ⟨x, i, hx⟩
    · exact ⟨y, i, hy⟩
  · intro x i θ
    have heval : evalTree (cueWorldValid θ) (x i) (cueOneProbeTree θ) = x i := by
      unfold cueOneProbeTree evalTree cueWorldValid
      rw [ite_eq_left rfl]
      rfl
    have herr :
        actualErrProb (fun _ : Unit => (1 : ℝ)) (fun _ => cueOneProbeTree θ)
          (cueWorldValid θ) (x i) = 0 := by
      unfold actualErrProb
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      rw [heval]
      exact ind_zero_of_false (not_not.mpr rfl)
    refine ⟨heval, herr, ?_⟩
    rw [herr]
    norm_num

/-! ## Part B: EM-FloatFormer `B0` Continuous `U(1)` Operator & Bargmann Holonomy Invariants -/

/-- Pairwise complex coherence / Hermitian inner product `gram2 u v = ∑ k, conj(u k) * v k`. -/
noncomputable def gram2 {L : ℕ} (u v : Fin L → ℂ) : ℂ :=
  ∑ k : Fin L, star (u k) * v k

/-- Continuous `U(1)` phase rotation `(rotPhase φ u) k = exp(I * φ) * u k`. -/
noncomputable def rotPhase {L : ℕ} (φ : ℝ) (u : Fin L → ℂ) : Fin L → ℂ :=
  fun k => Complex.exp (Complex.I * (φ : ℂ)) * u k

/-- The `k = 3` Bargmann triangle holonomy invariant `gram2 u v * gram2 v w * gram2 w u`. -/
noncomputable def bargmann3 {L : ℕ} (u v w : Fin L → ℂ) : ℂ :=
  gram2 u v * gram2 v w * gram2 w u

/-- Exact quarter-turn `C4` phase operator `(rotQ4 v) k = I * v k`. -/
def rotQ4 {L : ℕ} (v : Fin L → ℂ) : Fin L → ℂ :=
  fun k => Complex.I * v k

/-- Pointwise complex conjugation of a complex burst `(conjBurst v) k = conj(v k)`. -/
def conjBurst {L : ℕ} (v : Fin L → ℂ) : Fin L → ℂ :=
  fun k => star (v k)

/-- Explicit 3-burst positive-chirality witness triple in `ℂ^2`:
`(1, 0)`, `(1, 1)`, `(1, I)`. -/
def chiralTriplePos : Fin 3 → (Fin 2 → ℂ)
  | ⟨0, _⟩ => fun k => if k = 0 then 1 else 0
  | ⟨1, _⟩ => fun _ => 1
  | ⟨2, _⟩ => fun k => if k = 0 then 1 else Complex.I

/-- Explicit 3-burst negative-chirality twin witness triple `conjBurst ∘ chiralTriplePos`. -/
def chiralTripleNeg : Fin 3 → (Fin 2 → ℂ) :=
  fun a => conjBurst (chiralTriplePos a)

/-! ## Private Helpers for Part B -/

private lemma star_exp_I_mul_ofReal (φ : ℝ) :
    star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-(Complex.I * (φ : ℂ))) := by
  have h1 : Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-(Complex.I * (φ : ℂ))) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    have harg : -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h1, h2]
  apply Complex.ext
  · simp
  · simp

private lemma normSq_exp_I_mul_ofReal (φ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
  have h1 : Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h1]
  have hre : ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I).re = Real.cos φ := by
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I).im = Real.sin φ := by
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [Complex.normSq_apply, hre, him]
  simpa [sq] using Real.cos_sq_add_sin_sq φ

private lemma norm_exp_I_mul_ofReal (φ : ℝ) :
    ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have h1 : Complex.exp (Complex.I * (φ : ℂ)) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h1]
  have hre : ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I).re = Real.cos φ := by
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I).im = Real.sin φ := by
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre, him, Real.cos_sq_add_sin_sq φ, Real.sqrt_one]

private lemma gram2_conjBurst {L : ℕ} (u v : Fin L → ℂ) :
    gram2 (conjBurst u) (conjBurst v) = star (gram2 u v) := by
  unfold gram2 conjBurst
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, star_star, mul_comm]

private lemma bargmann3_conjBurst {L : ℕ} (u v w : Fin L → ℂ) :
    bargmann3 (conjBurst u) (conjBurst v) (conjBurst w) = star (bargmann3 u v w) := by
  unfold bargmann3
  rw [gram2_conjBurst, gram2_conjBurst, gram2_conjBurst]
  rw [star_mul, star_mul]
  ring

private lemma normSq_star (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
  simp [Complex.normSq_conj]

private lemma gram2_pos_01 :
    gram2 (chiralTriplePos 0) (chiralTriplePos 1) = 1 := by
  unfold gram2 chiralTriplePos
  rw [Fin.sum_univ_two]
  simp

private lemma gram2_pos_12 :
    gram2 (chiralTriplePos 1) (chiralTriplePos 2) = 1 + Complex.I := by
  unfold gram2 chiralTriplePos
  rw [Fin.sum_univ_two]
  simp

private lemma gram2_pos_20 :
    gram2 (chiralTriplePos 2) (chiralTriplePos 0) = 1 := by
  unfold gram2 chiralTriplePos
  rw [Fin.sum_univ_two]
  simp

/-! ## Part B: Public Theorems -/

/-- **Theorem 9 (`b0_local_u1_gauge_transform`)**:
Independent local `U(1)` gauge rotations `φu, φv` on bursts `u, v` transform pairwise coherence
by the exact relative phase factor `exp(I * (φv - φu))`. -/
theorem b0_local_u1_gauge_transform {L : ℕ} (φu φv : ℝ) (u v : Fin L → ℂ) :
    gram2 (rotPhase φu u) (rotPhase φv v) =
      Complex.exp (Complex.I * ((φv - φu : ℝ) : ℂ)) * gram2 u v := by
  unfold gram2 rotPhase
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, star_exp_I_mul_ofReal]
  have hexp :
      Complex.exp (-(Complex.I * (φu : ℂ))) * Complex.exp (Complex.I * (φv : ℂ)) =
        Complex.exp (Complex.I * ((φv - φu : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc star (u k) * Complex.exp (-(Complex.I * (φu : ℂ))) *
          (Complex.exp (Complex.I * (φv : ℂ)) * v k)
      = (Complex.exp (-(Complex.I * (φu : ℂ))) * Complex.exp (Complex.I * (φv : ℂ))) *
          (star (u k) * v k) := by ring
    _ = Complex.exp (Complex.I * ((φv - φu : ℝ) : ℂ)) * (star (u k) * v k) := by rw [hexp]

/-- **Theorem 10 (`b0_global_u1_invariance`)**:
Rotating all bursts by the same global `U(1)` phase `φ` leaves every pairwise coherence
`gram2 u v` strictly invariant. -/
theorem b0_global_u1_invariance {L : ℕ} (φ : ℝ) (u v : Fin L → ℂ) :
    gram2 (rotPhase φ u) (rotPhase φ v) = gram2 u v := by
  rw [b0_local_u1_gauge_transform φ φ u v]
  simp

/-- **Theorem 11 (`b0_pair_modulus_local_invariant`)**:
Independent local `U(1)` phase rotations `(φu, φv)` leave the modulus (both `Complex.normSq` and
`‖·‖`) of `gram2 u v` strictly invariant while rotating its complex phase. -/
theorem b0_pair_modulus_local_invariant {L : ℕ} (φu φv : ℝ) (u v : Fin L → ℂ) :
    Complex.normSq (gram2 (rotPhase φu u) (rotPhase φv v)) = Complex.normSq (gram2 u v) ∧
    ‖gram2 (rotPhase φu u) (rotPhase φv v)‖ = ‖gram2 u v‖ := by
  rw [b0_local_u1_gauge_transform φu φv u v]
  refine ⟨?_, ?_⟩
  · rw [map_mul, normSq_exp_I_mul_ofReal, one_mul]
  · rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]

/-- **Theorem 12 (`bargmann_triangle_holonomy_local_u1_invariant`)**:
For any three complex bursts `u, v, w : Fin L → ℂ` and any independent local `U(1)` gauge phases
`φu, φv, φw : ℝ`, the `k = 3` Bargmann triangle holonomy `bargmann3 u v w` is strictly invariant. -/
theorem bargmann_triangle_holonomy_local_u1_invariant {L : ℕ}
    (φu φv φw : ℝ) (u v w : Fin L → ℂ) :
    bargmann3 (rotPhase φu u) (rotPhase φv v) (rotPhase φw w) = bargmann3 u v w := by
  unfold bargmann3
  rw [b0_local_u1_gauge_transform φu φv u v,
      b0_local_u1_gauge_transform φv φw v w,
      b0_local_u1_gauge_transform φw φu w u]
  have hphase :
      Complex.exp (Complex.I * ((φv - φu : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((φw - φv : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((φu - φw : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hzero :
        Complex.I * ((φv - φu : ℝ) : ℂ) + Complex.I * ((φw - φv : ℝ) : ℂ) +
          Complex.I * ((φu - φw : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero]
  calc Complex.exp (Complex.I * ((φv - φu : ℝ) : ℂ)) * gram2 u v *
          (Complex.exp (Complex.I * ((φw - φv : ℝ) : ℂ)) * gram2 v w) *
          (Complex.exp (Complex.I * ((φu - φw : ℝ) : ℂ)) * gram2 w u)
      = (Complex.exp (Complex.I * ((φv - φu : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((φw - φv : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((φu - φw : ℝ) : ℂ))) *
          (gram2 u v * gram2 v w * gram2 w u) := by ring
    _ = gram2 u v * gram2 v w * gram2 w u := by rw [hphase, one_mul]

/-- **Theorem 13 (`power_only_erases_phase_and_holonomy`)**:
Exact power-only blindness (`POWER_68`):
1. Quarter-turn `C4` rotation `z ↦ I * z` preserves pointwise squared power identically.
2. `rotQ4` preserves every sample power `Complex.normSq (rotQ4 v k) = Complex.normSq (v k)` while
   mapping `Im(gram2 u (rotQ4 v)) = Re(gram2 u v)` and `Im(gram2 u (rotQ4 (rotQ4 v))) = -Im(gram2 u v)`.
3. Pointwise complex conjugation preserves every sample power identically while negating the
   `k = 3` Bargmann holonomy imaginary part `Im(bargmann3)`. -/
theorem power_only_erases_phase_and_holonomy :
    (∀ z : ℂ, Complex.normSq (Complex.I * z) = Complex.normSq z) ∧
    (∀ {L : ℕ} (v : Fin L → ℂ) (k : Fin L), Complex.normSq (rotQ4 v k) = Complex.normSq (v k)) ∧
    (∀ {L : ℕ} (u v : Fin L → ℂ),
      (gram2 u (rotQ4 v)).im = (gram2 u v).re ∧
      (gram2 u (rotQ4 (rotQ4 v))).im = -(gram2 u v).im) ∧
    (∀ {L : ℕ} (u v w : Fin L → ℂ),
      (∀ k : Fin L, Complex.normSq (conjBurst u k) = Complex.normSq (u k)) ∧
      (bargmann3 (conjBurst u) (conjBurst v) (conjBurst w)).im = -(bargmann3 u v w).im) := by
  have hI : ∀ z : ℂ, Complex.normSq (Complex.I * z) = Complex.normSq z := by
    intro z
    rw [map_mul, Complex.normSq_I, one_mul]
  refine ⟨hI, ?_, ?_, ?_⟩
  · intro L v k
    exact hI (v k)
  · intro L u v
    have hq1 : ∀ w : Fin L → ℂ, gram2 u (rotQ4 w) = Complex.I * gram2 u w := by
      intro w
      unfold gram2 rotQ4
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hq2 : gram2 u (rotQ4 (rotQ4 v)) = -(gram2 u v) := by
      rw [hq1 (rotQ4 v), hq1 v, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    refine ⟨?_, ?_⟩
    · rw [hq1 v, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    · rw [hq2, Complex.neg_im]
  · intro L u v w
    refine ⟨fun k => normSq_star (u k), ?_⟩
    rw [bargmann3_conjBurst, Complex.star_def, Complex.conj_im]

/-- **Theorem 14 (`k2_vs_k3_algebraic_separation`)**:
Explicit `k = 2` vs `k = 3` algebraic separation witness (`chiralTriplePos` vs `chiralTripleNeg`).
The two 3-burst complex triples agree identically on:
- every `k = 1` per-burst sample power `Complex.normSq`,
- every `k = 2` pairwise modulus (`Complex.normSq` and `‖·‖`) and real part `Re(gram2)` across all
  pairs `(a, b) ∈ Fin 3 × Fin 3`,
yet have strictly opposite `k = 3` Bargmann chirality (`Im(bargmann3) = +1` vs `-1`) and cannot
be mapped into each other by any local `U(1)^3` gauge transformation `(φ0, φ1, φ2)`. -/
theorem k2_vs_k3_algebraic_separation :
    (∀ (a : Fin 3) (k : Fin 2),
      Complex.normSq (chiralTripleNeg a k) = Complex.normSq (chiralTriplePos a k)) ∧
    (∀ a b : Fin 3,
      Complex.normSq (gram2 (chiralTripleNeg a) (chiralTripleNeg b)) =
        Complex.normSq (gram2 (chiralTriplePos a) (chiralTriplePos b)) ∧
      ‖gram2 (chiralTripleNeg a) (chiralTripleNeg b)‖ =
        ‖gram2 (chiralTriplePos a) (chiralTriplePos b)‖ ∧
      (gram2 (chiralTripleNeg a) (chiralTripleNeg b)).re =
        (gram2 (chiralTriplePos a) (chiralTriplePos b)).re) ∧
    ((bargmann3 (chiralTriplePos 0) (chiralTriplePos 1) (chiralTriplePos 2)).im = 1 ∧
      (bargmann3 (chiralTripleNeg 0) (chiralTripleNeg 1) (chiralTripleNeg 2)).im = -1) ∧
    (∀ φ0 φ1 φ2 : ℝ,
      ¬ (rotPhase φ0 (chiralTriplePos 0) = chiralTripleNeg 0 ∧
         rotPhase φ1 (chiralTriplePos 1) = chiralTripleNeg 1 ∧
         rotPhase φ2 (chiralTriplePos 2) = chiralTripleNeg 2)) := by
  have hpos : bargmann3 (chiralTriplePos 0) (chiralTriplePos 1) (chiralTriplePos 2) =
      1 + Complex.I := by
    unfold bargmann3
    rw [gram2_pos_01, gram2_pos_12, gram2_pos_20]
    ring
  have hpos_im :
      (bargmann3 (chiralTriplePos 0) (chiralTriplePos 1) (chiralTriplePos 2)).im = 1 := by
    rw [hpos]
    simp
  have hneg_im :
      (bargmann3 (chiralTripleNeg 0) (chiralTripleNeg 1) (chiralTripleNeg 2)).im = -1 := by
    unfold chiralTripleNeg
    rw [bargmann3_conjBurst, Complex.star_def, Complex.conj_im, hpos_im]
  refine ⟨?_, ?_, ⟨hpos_im, hneg_im⟩, ?_⟩
  · intro a k
    unfold chiralTripleNeg conjBurst
    exact normSq_star (chiralTriplePos a k)
  · intro a b
    unfold chiralTripleNeg
    rw [gram2_conjBurst]
    refine ⟨normSq_star _, ?_, ?_⟩
    · simp
    · simp
  · intro φ0 φ1 φ2 ⟨h0, h1, h2⟩
    have hinv := bargmann_triangle_holonomy_local_u1_invariant φ0 φ1 φ2
      (chiralTriplePos 0) (chiralTriplePos 1) (chiralTriplePos 2)
    rw [h0, h1, h2] at hinv
    have him := congrArg Complex.im hinv
    rw [hneg_im, hpos_im] at him
    norm_num at him

/-! ## Strict 1:1 Kernel Axiom Audit -/

#print axioms allMissTrace_length_le
#print axioms allMissFinset_card_le
#print axioms adaptive_all_miss_collapse
#print axioms finset_minimax_pushforward
#print axioms conditional_miss_factorization_lower
#print axioms independent_mix_upper
#print axioms det_sealing_pigeonhole_half
#print axioms factorization_breaks_with_prior_cue
#print axioms b0_local_u1_gauge_transform
#print axioms b0_global_u1_invariance
#print axioms b0_pair_modulus_local_invariant
#print axioms bargmann_triangle_holonomy_local_u1_invariant
#print axioms power_only_erases_phase_and_holonomy
#print axioms k2_vs_k3_algebraic_separation

end Stage19LV5.ChannelFactorization
