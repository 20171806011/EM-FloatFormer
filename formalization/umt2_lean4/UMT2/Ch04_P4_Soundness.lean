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
public import UMT2.Ch04_P3_Combinatorics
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
# UMT-2 Chapter 4 Part 4: PermTest Soundness & Gap Transfer
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Section 5: PermTest Soundness & Gap Transfer -/

section SoundnessCore

private lemma prod_pi_isProbDist {α : Type*} [Fintype α] [DecidableEq α]
    (β : α → Type*) [∀ a, Fintype (β a)]
    (p : ∀ a, β a → ℝ) (hp : ∀ a, IsProbDist (p a)) :
    IsProbDist (fun f : ∀ a, β a => ∏ a : α, p a (f a)) := by
  refine ⟨fun f => Finset.prod_nonneg (fun a _ => (hp a).1 (f a)), ?_⟩
  have hsum := (Fintype.prod_sum p).symm
  have h1 : (∏ a : α, ∑ x : β a, p a x) = 1 :=
    Finset.prod_eq_one (fun a _ => (hp a).2)
  linarith [hsum, h1]

private lemma prod_pi_eval_marginal {α : Type*} [Fintype α] [DecidableEq α]
    (β : α → Type*) [∀ a, Fintype (β a)]
    (p : ∀ a, β a → ℝ) (hp : ∀ a, IsProbDist (p a)) (a0 : α) (b0 : β a0) :
    (∑ f : ∀ a, β a, if f a0 = b0 then ∏ a : α, p a (f a) else 0) = p a0 b0 := by
  let S_rest := { a : α // a ≠ a0 }
  let e : (β a0 × (∀ s : S_rest, β s.1)) ≃ (∀ a, β a) :=
    { toFun := fun ⟨y, g⟩ a => if h : a = a0 then h ▸ y else g ⟨a, h⟩
      invFun := fun f => (f a0, fun s => f s.1)
      left_inv := fun ⟨y, g⟩ => by
        ext
        · simp
        · ext s
          simp [s.2]
      right_inv := fun f => by
        ext a
        by_cases h : a = a0
        · subst h; simp
        · simp [h] }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hsplit_a0 : ∀ (y : β a0) (g : ∀ s : S_rest, β s.1),
      (if e (y, g) a0 = b0 then ∏ a : α, p a (e (y, g) a) else 0) =
      (if y = b0 then p a0 y else 0) * ∏ s : S_rest, p s.1 (g s) := by
    intro y g
    have ha0 : e (y, g) a0 = y := by simp [e]
    rw [ha0]
    by_cases hy : y = b0
    · simp only [hy, ↓reduceIte]
      have hprod : (∏ a : α, p a (e (b0, g) a)) =
          p a0 b0 * ∏ s : S_rest, p s.1 (g s) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun a => p a (e (b0, g) a)) (Finset.mem_univ a0)]
        rw [show e (b0, g) a0 = b0 from by simp [e]]
        congr 1
        refine (Finset.prod_bij (fun (s : S_rest) _ => s.1)
          (fun s _ => Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
          (fun s _ => by simp [e, s.2])).symm
      exact hprod
    · simp [hy]
  have hsum_step : (∑ x : β a0, ∑ y : ∀ s : S_rest, β s.1,
      if e (x, y) a0 = b0 then ∏ a : α, p a (e (x, y) a) else 0) =
      ∑ x : β a0, (if x = b0 then p a0 x else 0) *
        ∑ y : ∀ s : S_rest, β s.1, ∏ s : S_rest, p s.1 (y s) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp_rw [hsplit_a0 x, ← Finset.mul_sum]
  rw [hsum_step]
  have hrest_one : (∑ y : ∀ s : S_rest, β s.1, ∏ s : S_rest, p s.1 (y s)) = 1 :=
    (prod_pi_isProbDist (fun s => β s.1) (fun s => p s.1) (fun s => hp s.1)).2
  simp_rw [hrest_one, mul_one]
  rw [Finset.sum_eq_single b0]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma maxStepOp_prop {N : ℕ} (α : Fin N → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (i : Fin N) (p0 q0 : α i → ℝ) (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) :
    ∃ κ : α i × α i → ℝ, IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
      (∑ ab : α i × α i, (if ab.1 ≠ ab.2 then κ ab else 0)) = tvDist p0 q0 ∧
      (∀ f g : α i → ℝ, |probCov κ f g| ≤ 1 * Real.sqrt (probVar p0 f * probVar q0 g)) := by
  obtain ⟨κ, hκ, hml, hmr, hdis⟩ := maximal_coupling hp0 hq0
  refine ⟨κ, hκ, hml, hmr, hdis, fun f g => ?_⟩
  rw [one_mul, ← hml, ← hmr]
  exact abs_probCov_le_sqrt hκ f g

noncomputable def maxStepOp {N : ℕ} (α : Fin N → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (i : Fin N) (p0 q0 : α i → ℝ) : α i × α i → ℝ := by
  classical
  exact if h : IsProbDist p0 ∧ IsProbDist q0 then
    Classical.choose (maxStepOp_prop α i p0 q0 h.1 h.2)
  else fun _ => 0

private lemma maxStepOp_spec {N : ℕ} (α : Fin N → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (i : Fin N) (p0 q0 : α i → ℝ) (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) :
    let κ := maxStepOp α i p0 q0
    IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
    (∀ f g : α i → ℝ, |probCov κ f g| ≤ 1 * Real.sqrt (probVar p0 f * probVar q0 g)) ∧
    (∑ ab : α i × α i, (if ab.1 ≠ ab.2 then κ ab else 0)) = tvDist p0 q0 := by
  classical
  have hcond : IsProbDist p0 ∧ IsProbDist q0 := ⟨hp0, hq0⟩
  have hκ : maxStepOp α i p0 q0 = Classical.choose (maxStepOp_prop α i p0 q0 hp0 hq0) := by
    unfold maxStepOp; simp [hcond]
  have hs := Classical.choose_spec (maxStepOp_prop α i p0 q0 hp0 hq0)
  rw [hκ]
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2, hs.2.2.2.1⟩

private lemma maxStepOp_valid {N : ℕ} (α : Fin N → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (i : Fin N) (p0 q0 : α i → ℝ) (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) :
    let κ := maxStepOp α i p0 q0
    IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
    (∀ f g : α i → ℝ, |probCov κ f g| ≤ 1 * Real.sqrt (probVar p0 f * probVar q0 g)) :=
  let h := maxStepOp_spec α i p0 q0 hp0 hq0
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private lemma expectedStepSum_left_only :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q₁ q₂ : (∀ i, α i) → ℝ)
      (hp : IsProbDist p) (hq₁ : IsProbDist q₁) (hq₂ : IsProbDist q₂)
      {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
      (op₁ op₂ : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (hop₁ : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := op₁ i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ₁ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (hop₂ : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := op₂ i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ₂ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (f : ∀ i : Fin N, (α i → ℝ) → ℝ),
      expectedStepSum N α inhab p q₁ op₁ (fun i p0 _ _ => f i p0) =
        expectedStepSum N α inhab p q₂ op₂ (fun i p0 _ _ => f i p0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, α, _, _, inhab, p, q₁, q₂, hp, hq₁, hq₂, ρ₁, ρ₂, hρ₁, hρ₂, op₁, op₂, hop₁, hop₂, f => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x => ∑ a : α (Fin.last n), p (e (a, x))
      let q1_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q₁ (e (b, x'))
      let q2_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q₂ (e (b, x'))
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq1_init : IsProbDist q1_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq₁.1 _), by
        dsimp [q1_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq₁.2⟩
      have hq2_init : IsProbDist q2_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq₂.1 _), by
        dsimp [q2_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq₂.2⟩
      let γ1 := buildStepCoupling n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q1_init (fun i => op₁ i.castSucc)
      let γ2 := buildStepCoupling n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q2_init (fun i => op₂ i.castSucc)
      have hγ1 := buildStepCoupling_prop n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q1_init hp_init hq1_init hρ₁ (fun i => op₁ i.castSucc)
        (fun i p0 q0 hp0 hq0 => hop₁ i.castSucc p0 q0 hp0 hq0)
      have hγ2 := buildStepCoupling_prop n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q2_init hp_init hq2_init hρ₂ (fun i => op₂ i.castSucc)
        (fun i p0 q0 hp0 hq0 => hop₂ i.castSucc p0 q0 hp0 hq0)
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0) else p (e (a, x)) / p_init x
      have hlast1 : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ1 xy * f (Fin.last n) (p_step xy.1) =
          ∑ x : ∀ i : Fin n, α i.castSucc, p_init x * f (Fin.last n) (p_step x) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hm : ∑ y, γ1 (x, y) = p_init x := by rw [← hγ1.2.1]; rfl
        rw [← Finset.sum_mul, hm]
      have hlast2 : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ2 xy * f (Fin.last n) (p_step xy.1) =
          ∑ x : ∀ i : Fin n, α i.castSucc, p_init x * f (Fin.last n) (p_step x) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hm : ∑ y, γ2 (x, y) = p_init x := by rw [← hγ2.2.1]; rfl
        rw [← Finset.sum_mul, hm]
      dsimp only [expectedStepSum]
      rw [expectedStepSum_left_only n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q1_init q2_init hp_init hq1_init hq2_init hρ₁ hρ₂
        (fun i => op₁ i.castSucc) (fun i => op₂ i.castSucc)
        (fun i => hop₁ i.castSucc) (fun i => hop₂ i.castSucc) (fun i => f i.castSucc),
        hlast1, hlast2]

private lemma expectedStepSum_right_const_prod :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p : (∀ i, α i) → ℝ) (q_marg : ∀ i, α i → ℝ)
      (hp : IsProbDist p) (hq : ∀ i, IsProbDist (q_marg i))
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (op : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (hop : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := op i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (f : ∀ i : Fin N, (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ) → ℝ),
      let q_prod : (∀ i, α i) → ℝ := fun y => ∏ i : Fin N, q_marg i (y i)
      expectedStepSum N α inhab p q_prod op f =
        expectedStepSum N α inhab p q_prod op (fun i p0 _ κ => f i p0 (q_marg i) κ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, f => rfl
  | n + 1, α, _, _, inhab, p, q_marg, hp, hq, ρ, hρ, op, hop, f => by
      intro q_prod
      let e := Fin.snocEquiv α
      let q_marg_init : ∀ i : Fin n, α i.castSucc → ℝ := fun i => q_marg i.castSucc
      let q_prod_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun y =>
        ∏ i : Fin n, q_marg_init i (y i)
      have hq_prod_init_prob : IsProbDist q_prod_init :=
        prod_pi_isProbDist (fun i => α i.castSucc) q_marg_init (fun i => hq i.castSucc)
      have hq_init_eq : (fun x' : ∀ i : Fin n, α i.castSucc =>
          ∑ b : α (Fin.last n), q_prod (e (b, x'))) = q_prod_init := by
        ext x'
        have hfac : ∀ b : α (Fin.last n), q_prod (e (b, x')) =
            q_marg (Fin.last n) b * q_prod_init x' := by
          intro b
          dsimp [q_prod, q_prod_init, q_marg_init]
          rw [Fin.prod_univ_castSucc]
          have hlast : e (b, x') (Fin.last n) = b := by simp [e]
          have hhead : ∀ i : Fin n, e (b, x') i.castSucc = x' i := fun i => by simp [e]
          simp_rw [hlast, hhead]; ring
        simp_rw [hfac, ← Finset.sum_mul, (hq (Fin.last n)).2, one_mul]
      have hq_step_eq : ∀ x' : ∀ i : Fin n, α i.castSucc,
          q_prod_init x' ≠ 0 →
          (fun b => q_prod (e (b, x')) / q_prod_init x') = q_marg (Fin.last n) := by
        intro x' hx'
        ext b
        have hfac : q_prod (e (b, x')) = q_marg (Fin.last n) b * q_prod_init x' := by
          dsimp [q_prod, q_prod_init, q_marg_init]
          rw [Fin.prod_univ_castSucc]
          have hlast : e (b, x') (Fin.last n) = b := by simp [e]
          have hhead : ∀ i : Fin n, e (b, x') i.castSucc = x' i := fun i => by simp [e]
          simp_rw [hlast, hhead]; ring
        rw [hfac, mul_div_cancel_right₀ _ hx']
      dsimp only [expectedStepSum]
      have hrec := expectedStepSum_right_const_prod n (fun i => α i.castSucc)
        (fun i => inhab i.castSucc) (fun x => ∑ a : α (Fin.last n), p (e (a, x)))
        q_marg_init
        ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
          rw [Finset.sum_comm, ← Fintype.sum_prod_type]
          exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
        (fun i => hq i.castSucc) hρ (fun i => op i.castSucc)
        (fun i => hop i.castSucc) (fun i => f i.castSucc)
      dsimp only at hrec
      rw [hq_init_eq, hrec]
      congr 1
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x => ∑ a : α (Fin.last n), p (e (a, x))
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      let γ_init := buildStepCoupling n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_prod_init (fun i => op i.castSucc)
      have hγ_init := buildStepCoupling_prop n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_prod_init hp_init hq_prod_init_prob hρ (fun i => op i.castSucc)
        (fun i => hop i.castSucc)
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      by_cases hx' : q_prod_init x' = 0
      · have hzero : ∀ x, γ_init (x, x') = 0 := fun x => by
          have hsum : ∑ x0, γ_init (x0, x') = q_prod_init x' := by rw [← hγ_init.2.2.1]; rfl
          rw [hx'] at hsum
          exact le_antisymm (le_trans (Finset.single_le_sum (fun x0 _ => hγ_init.1.1 (x0, x'))
            (Finset.mem_univ x)) hsum.le) (hγ_init.1.1 (x, x'))
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp [hzero x]
      · refine Finset.sum_congr rfl (fun x _ => ?_)
        simp [hx', hq_step_eq x' hx']

private lemma expectedStepSum_kl_unif {N : ℕ} (α : Fin N → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (inhab : ∀ i, α i)
    (p : (∀ i, α i) → ℝ) (hp : IsProbDist p)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (op : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
    (hop : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
      let κ := op i p0 q0
      IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
      (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g))) :
    let u_marg : ∀ i, α i → ℝ := fun i _ => 1 / (Fintype.card (α i) : ℝ)
    let u_prod : (∀ i, α i) → ℝ := fun y => ∏ i : Fin N, u_marg i (y i)
    expectedStepSum N α inhab p u_prod op (fun i p0 _ _ => klDiv p0 (u_marg i)) =
      klDiv p u_prod := by
  intro u_marg u_prod
  have hcard_pos : ∀ i, (0 : ℝ) < (Fintype.card (α i) : ℝ) := fun i =>
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨inhab i⟩)
  have hu_prob : ∀ i, IsProbDist (u_marg i) := fun i => ⟨fun _ => by positivity, by
    simp [u_marg, (hcard_pos i).ne']⟩
  have hu_prod_prob : IsProbDist u_prod := prod_pi_isProbDist α u_marg hu_prob
  have hkl_sum : ∀ (i : Fin N) (p0 : α i → ℝ), IsProbDist p0 →
      klDiv p0 (u_marg i) = log2 (Fintype.card (α i) : ℝ) - shannonEntropy p0 := by
    intro i p0 hp0
    unfold klDiv shannonEntropy u_marg
    have hpt : ∀ x : α i,
        (if p0 x = 0 then (0 : ℝ) else p0 x * log2 (p0 x / (1 / (Fintype.card (α i) : ℝ)))) =
        (if p0 x = 0 then 0 else p0 x * log2 (p0 x)) +
          p0 x * log2 (Fintype.card (α i) : ℝ) := by
      intro x
      by_cases hx : p0 x = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        have hx_pos : 0 < p0 x := lt_of_le_of_ne (hp0.1 x) (Ne.symm hx)
        rw [div_div_eq_mul_div, div_one, log2_mul_pos hx_pos (hcard_pos i)]
        ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.sum_mul, hp0.2,
      one_mul]
    ring
  have hlog2_prod : ∀ (M : ℕ) (f : Fin M → ℝ), (∀ i, 0 < f i) →
      log2 (∏ i : Fin M, f i) = ∑ i : Fin M, log2 (f i) := by
    intro M f hf
    induction M with
    | zero => simp [log2_one]
    | succ m ih =>
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      have hp1 : 0 < ∏ i : Fin m, f i.castSucc := Finset.prod_pos (fun i _ => hf i.castSucc)
      rw [log2_mul_pos hp1 (hf (Fin.last m)), ih (fun i => f i.castSucc) (fun i => hf i.castSucc)]
  have hkl_full : klDiv p u_prod =
      (∑ i : Fin N, log2 (Fintype.card (α i) : ℝ)) - shannonEntropy p := by
    have hcard_eq : (Fintype.card (∀ i, α i) : ℝ) = ∏ i : Fin N, (Fintype.card (α i) : ℝ) := by
      exact_mod_cast Fintype.card_pi
    have hcard_prod_pos : (0 : ℝ) < (Fintype.card (∀ i, α i) : ℝ) := by
      rw [hcard_eq]; exact Finset.prod_pos (fun i _ => hcard_pos i)
    have hu_const : ∀ y : ∀ i, α i, u_prod y = 1 / (Fintype.card (∀ i, α i) : ℝ) := fun y => by
      dsimp [u_prod, u_marg]
      rw [hcard_eq, Finset.prod_div_distrib, Finset.prod_const_one]
    have hlog_card : log2 (Fintype.card (∀ i, α i) : ℝ) =
        ∑ i : Fin N, log2 (Fintype.card (α i) : ℝ) := by
      rw [hcard_eq]
      exact hlog2_prod N (fun i => (Fintype.card (α i) : ℝ)) hcard_pos
    rw [← hlog_card]
    unfold klDiv shannonEntropy
    have hpt : ∀ y : ∀ i, α i,
        (if p y = 0 then (0 : ℝ) else p y * log2 (p y / u_prod y)) =
        (if p y = 0 then 0 else p y * log2 (p y)) +
          p y * log2 (Fintype.card (∀ i, α i) : ℝ) := by
      intro y
      rw [hu_const y]
      by_cases hy : p y = 0
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        have hy_pos : 0 < p y := lt_of_le_of_ne (hp.1 y) (Ne.symm hy)
        rw [div_div_eq_mul_div, div_one, log2_mul_pos hy_pos hcard_prod_pos]
        ring
    rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib, ← Finset.sum_mul, hp.2,
      one_mul]
    ring
  rw [hkl_full]
  have hstep_sum_eq :
      expectedStepSum N α inhab p u_prod op (fun i p0 _ _ => klDiv p0 (u_marg i)) =
      expectedStepSum N α inhab p u_prod op
        (fun i p0 _ _ => log2 (Fintype.card (α i) : ℝ) - shannonEntropy p0) := by
    refine expectedStepSum_mono N α inhab p u_prod hp hu_prod_prob hρ op hop _ _ ?_
    intro i p0 _ hp0 _
    exact le_of_eq (hkl_sum i p0 hp0)
  rw [hstep_sum_eq]
  have hsub := expectedStepSum_sub N α inhab p u_prod hp hu_prod_prob hρ op hop
    (fun i _ _ _ => log2 (Fintype.card (α i) : ℝ)) (fun _ p0 _ _ => shannonEntropy p0)
  dsimp only at hsub
  rw [hsub, expectedStepSum_const N α inhab p u_prod hp hu_prod_prob hρ op hop
    (fun i => log2 (Fintype.card (α i) : ℝ)),
    expectedStepSum_entropy_left N α inhab p u_prod hp hu_prod_prob hρ op hop]

noncomputable def stepCondAt :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p : (∀ i, α i) → ℝ) (k : Fin N) (y : ∀ i, α i), α k → ℝ
  | 0, _, _, _, _, _, k, _, _ => Fin.elim0 k
  | n + 1, α, _, _, inhab, p, k, y, a =>
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x => ∑ b : α (Fin.last n), p (e (b, x))
      let y_init : ∀ i : Fin n, α i.castSucc := fun i => y i.castSucc
      Fin.lastCases
        (if p_init y_init = 0 then (if a = inhab (Fin.last n) then 1 else 0)
         else p (e (a, y_init)) / p_init y_init)
        (fun j => stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
          p_init j y_init)
        k a

private lemma stepCondAt_isProbDist :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p : (∀ i, α i) → ℝ) (hp : IsProbDist p)
      (k : Fin N) (y : ∀ i, α i),
      IsProbDist (stepCondAt N α inhab p k y)
  | 0, _, _, _, _, _, _, k, _ => Fin.elim0 k
  | n + 1, α, _, _, inhab, p, hp, k, y => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x => ∑ b : α (Fin.last n), p (e (b, x))
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      refine Fin.lastCases ?_ ?_ k
      · dsimp [stepCondAt]
        simp only [Fin.lastCases_last]
        let y_init : ∀ i : Fin n, α i.castSucc := fun i => y i.castSucc
        by_cases hy : p_init y_init = 0
        · simp only [hy, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => by simp only [hy, ↓reduceIte]; exact div_nonneg (hp.1 _)
              (hp_init.1 y_init), ?_⟩
          simp only [hy, ↓reduceIte, ← finset_sum_div]
          exact div_self hy
      · intro j
        dsimp [stepCondAt]
        simp only [Fin.lastCases_castSucc]
        exact stepCondAt_isProbDist n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
          p_init hp_init j (fun i => y i.castSucc)

private lemma expectedStepSum_stepCondAt :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (op : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (hop : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := op i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (f : ∀ k : Fin N, (α k → ℝ) → ℝ),
      let γ := buildStepCoupling N α inhab p q op
      (∑ xy : (∀ i, α i) × (∀ i, α i), γ xy * ∑ k : Fin N, f k (stepCondAt N α inhab p k xy.1)) =
        expectedStepSum N α inhab p q op (fun k p0 _ _ => f k p0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, f => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, op, hop, f => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x => ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0) else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0) else q (e (b, x')) /
            q_init x'
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      have hp_s : ∀ x, IsProbDist (p_step x) := fun x => by
        by_cases hx : p_init x = 0
        · simp only [p_step, hx, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => by dsimp [p_step]; simp only [hx, ↓reduceIte]; exact div_nonneg
              (hp.1 _) (hp_init.1 x), ?_⟩
          dsimp [p_step]; simp only [hx, ↓reduceIte, ← finset_sum_div]; exact div_self hx
      have hq_s : ∀ x', IsProbDist (q_step x') := fun x' => by
        by_cases hx' : q_init x' = 0
        · simp only [q_step, hx', ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun b => by dsimp [q_step]; simp only [hx', ↓reduceIte]; exact div_nonneg
              (hq.1 _) (hq_init.1 x'), ?_⟩
          dsimp [q_step]; simp only [hx', ↓reduceIte, ← finset_sum_div]; exact div_self hx'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init (fun i => op i.castSucc)
      let γ := buildStepCoupling (n + 1) α inhab p q op
      let eProd : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
          (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
          ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
      have hcond_eq_cast : ∀ (a : α (Fin.last n)) (x : ∀ i : Fin n, α i.castSucc) (j : Fin n),
          stepCondAt (n + 1) α inhab p j.castSucc (e (a, x)) =
          stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x := by
        intro a x j
        dsimp [stepCondAt]
        simp only [Fin.lastCases_castSucc]
        congr 1; ext i; simp [e]
      have hcond_eq_last : ∀ (a : α (Fin.last n)) (x : ∀ i : Fin n, α i.castSucc),
          stepCondAt (n + 1) α inhab p (Fin.last n) (e (a, x)) = p_step x := by
        intro a x
        ext a'
        dsimp [stepCondAt, p_step]
        simp only [Fin.lastCases_last]
        have hinit_eq : (fun i : Fin n => e (a, x) i.castSucc) = x := by ext i; simp [e]
        rw [hinit_eq]
      rw [← Fintype.sum_equiv eProd _ _ (fun _ => rfl)]
      have hpt : ∀ abxy : (α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
            (α (Fin.last n) × (∀ i : Fin n, α i.castSucc)),
          γ (eProd abxy) * ∑ k : Fin (n + 1), f k (stepCondAt (n + 1) α inhab p k (eProd abxy).1) =
          γ_init (abxy.1.2, abxy.2.2) *
            op (Fin.last n) (p_step abxy.1.2) (q_step abxy.2.2) (abxy.1.1, abxy.2.1) *
            ((∑ j : Fin n, f j.castSucc
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j abxy.1.2))
                  +
             f (Fin.last n) (p_step abxy.1.2)) := by
        intro ⟨⟨a, x⟩, ⟨b, x'⟩⟩
        have hγ_val : γ (eProd ((a, x), (b, x'))) =
            γ_init (x, x') * op (Fin.last n) (p_step x) (q_step x') (a, b) := by
          dsimp [γ, eProd, buildStepCoupling]
          rw [Equiv.symm_apply_apply]; rfl
        rw [hγ_val, Fin.sum_univ_castSucc]
        have he1 : (eProd ((a, x), (b, x'))).1 = e (a, x) := rfl
        rw [he1, hcond_eq_last a x]
        congr 2
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hcond_eq_cast a x j]
      simp_rw [hpt]
      rw [Fintype.sum_prod_type]
      have hsum_ab : ∀ x x' : ∀ i : Fin n, α i.castSucc,
          (∑ b : α (Fin.last n), ∑ a : α (Fin.last n),
            γ_init (x, x') * op (Fin.last n) (p_step x) (q_step x') (a, b) *
            ((∑ j : Fin n, f j.castSucc
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)) +
             f (Fin.last n) (p_step x))) =
          γ_init (x, x') *
            ((∑ j : Fin n, f j.castSucc
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)) +
             f (Fin.last n) (p_step x)) := by
        intro x x'
        have hk := (hop (Fin.last n) (p_step x) (q_step x') (hp_s x) (hq_s x')).1.2
        have htot : (∑ b : α (Fin.last n), ∑ a : α (Fin.last n),
            op (Fin.last n) (p_step x) (q_step x') (a, b)) = 1 := by
          rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hk
        have hfactor : ∀ (a : α (Fin.last n)) (b : α (Fin.last n)),
            γ_init (x, x') * op (Fin.last n) (p_step x) (q_step x') (a, b) *
              ((∑ j : Fin n, f j.castSucc
                (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)) +
               f (Fin.last n) (p_step x)) =
            op (Fin.last n) (p_step x) (q_step x') (a, b) * (γ_init (x, x') *
              ((∑ j : Fin n, f j.castSucc
                (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)) +
               f (Fin.last n) (p_step x))) := fun _ _ => by ring
        simp_rw [hfactor, ← Finset.sum_mul, htot, one_mul]
      have hreorder : (∑ p1 : α (Fin.last n) × (∀ i : Fin n, α i.castSucc),
          ∑ p2 : α (Fin.last n) × (∀ i : Fin n, α i.castSucc),
            γ_init (p1.2, p2.2) *
              op (Fin.last n) (p_step p1.2) (q_step p2.2) (p1.1, p2.1) *
              ((∑ j : Fin n, f j.castSucc (stepCondAt n (fun i => α i.castSucc)
                (fun i => inhab i.castSucc) p_init j p1.2)) + f (Fin.last n) (p_step p1.2))) =
          ∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
            ∑ b : α (Fin.last n), ∑ a : α (Fin.last n),
              γ_init (x, x') * op (Fin.last n) (p_step x) (q_step x') (a, b) *
              ((∑ j : Fin n, f j.castSucc (stepCondAt n (fun i => α i.castSucc)
                (fun i => inhab i.castSucc) p_init j x)) + f (Fin.last n) (p_step x)) := by
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.sum_comm]
      rw [hreorder]
      simp_rw [hsum_ab, mul_add, Finset.sum_add_distrib, ← Fintype.sum_prod_type]
      dsimp only [expectedStepSum]
      rw [← expectedStepSum_stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => op i.castSucc) (fun i => hop i.castSucc)
        (fun i => f i.castSucc)]
      rfl

private lemma boolean_anova_offdiag_corr {q d : ℕ} (hq : 32 ≤ q) {Ξ : Type*} [Fintype Ξ]
    [Nonempty Ξ] {ξLaw : Ξ → ℝ} (hξ : IsProbDist ξLaw)
    (f : (Fin d → Fin q) → Ξ → ℝ) (hf01 : ∀ x s, f x s = 0 ∨ f x s = 1) :
    let p : ℝ := ∑ x : Fin d → Fin q, ∑ s : Ξ, (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * f x s
    let η_dis : ℝ := ∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s : Ξ, ∑ s' : Ξ,
      (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
        ξLaw s * ξLaw s' * (if f x s ≠ f x' s' then (1 : ℝ) else 0)
    p * (1 - p) ≤ η_dis := by
  intro p η_dis
  have hq_pos : 0 < q := by omega
  have hqR : (32 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hqm1_eq : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
  let q0 : Fin q := ⟨0, hq_pos⟩
  let Y : (Fin d → Fin q) → Ξ → Fin q → ℝ := fun x s y => if y = q0 then f x s else 0
  let Ybar : (Fin d → Fin q) → Fin q → ℝ := fun x y => ∑ s : Ξ, ξLaw s * Y x s y
  let μ : (Fin d → Fin q) → Fin q → ℝ := fun _ y =>
    if y = q0 then p else 0
  have hYbar_val : ∀ x y, Ybar x y = if y = q0 then ∑ s : Ξ, ξLaw s * f x s else 0 := fun x y => by
    dsimp [Ybar, Y]
    by_cases hy : y = q0
    · simp [hy]
    · simp [hy]
  have hμ_const : ∀ x₁ x₂ y,
      anovaComp (q := q) (d := d) ∅ Ybar x₁ y =
      anovaComp (q := q) (d := d) ∅ Ybar x₂ y := by
    have hstep : ∀ (k : ℕ) (hk : k ≤ d) (x₁ x₂ : Fin d → Fin q)
        (hagree : ∀ j : Fin d, k ≤ j.1 → x₁ j = x₂ j) (y : Fin q),
        anovaComp (q := q) (d := d) ∅ Ybar x₁ y =
        anovaComp (q := q) (d := d) ∅ Ybar x₂ y := by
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
        have h1 : anovaComp (q := q) (d := d) ∅ Ybar x₁ y =
            anovaComp (q := q) (d := d) ∅ Ybar x_mid y := by
          unfold anovaComp
          exact (anovaComp_const_outside hq_pos (List.finRange d) ∅ Ybar j0
            (List.mem_finRange j0) (Finset.notMem_empty j0) x₁ (x₂ j0) y).symm
        have h2 : anovaComp (q := q) (d := d) ∅ Ybar x_mid y =
            anovaComp (q := q) (d := d) ∅ Ybar x₂ y := by
          refine ih (by omega) x_mid x₂ (fun j hj => ?_) y
          by_cases hjj : j = j0
          · subst hjj; simp [x_mid]
          · have hgt : k + 1 ≤ j.1 := by
              have hne : j.1 ≠ k := fun h => hjj (Fin.ext h)
              omega
            simp [x_mid, hjj, hagree j hgt]
        exact h1.trans h2
    exact fun x₁ x₂ y => hstep d le_rfl x₁ x₂ (fun j hj => by exfalso; exact (not_lt.mpr hj) j.2) y
  have hμ_eq : anovaComp (q := q) (d := d) ∅ Ybar = μ := by
    let const1 : (Fin d → Fin q) → Fin q → ℝ := fun _ y => if y = q0 then 1 else 0
    have havg_c1 : ∀ l : List (Fin d),
        applyCoordList (q := q) (d := d) avgCoordOp l const1 = const1 := by
      intro l
      induction l with
      | nil => rfl
      | cons j l ih =>
        ext x y
        dsimp only [applyCoordList]
        rw [ih]
        unfold avgCoordOp const1
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hqR : (q : ℝ) ≠ 0 := hq_ne
        field_simp [hqR]
    have hc1_anova : anovaComp (q := q) (d := d) ∅ const1 = const1 := by
      unfold anovaComp
      have hfun : (fun i : Fin d => if i ∈ (∅ : Finset (Fin d)) then diffCoordOp i else avgCoordOp
          i) =
          avgCoordOp := by funext i; simp
      rw [hfun, havg_c1]
    have hsum_c1 : vecInnerQ const1 Ybar =
        vecInnerQ const1 (anovaComp (q := q) (d := d) ∅ Ybar) := by
      have hsumY : Ybar = fun x y => ∑ S : Finset (Fin d), anovaComp S Ybar x y := by
        ext x y; exact (anova_sum_all Ybar x y).symm
      conv_lhs => rw [hsumY]
      rw [vecInnerQ_sum_right Finset.univ const1 (fun S => anovaComp S Ybar)]
      rw [Finset.sum_eq_single ∅]
      · intro S _ hSne
        rw [← hc1_anova]
        exact anovaComp_orthog hq_pos hSne.symm const1 Ybar
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_pow, zpow_neg, zpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero d hq_ne)
    have hlhs_p : vecInnerQ const1 Ybar = p := by
      unfold vecInnerQ const1
      have hpt : ∀ x : Fin d → Fin q,
          (∑ y : Fin q, (if y = q0 then (1 : ℝ) else 0) * Ybar x y) =
          ∑ s : Ξ, ξLaw s * f x s := by
        intro x
        rw [Finset.sum_eq_single q0]
        · simp [hYbar_val]
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hpt]
      dsimp [p]
      refine Finset.sum_congr rfl (fun x _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun s _ => by ring))
    let x0 : Fin d → Fin q := fun _ => q0
    have hrhs_c : vecInnerQ const1 (anovaComp (q := q) (d := d) ∅ Ybar) =
        anovaComp (q := q) (d := d) ∅ Ybar x0 q0 := by
      unfold vecInnerQ const1
      have hpt : ∀ x : Fin d → Fin q,
          (∑ y : Fin q, (if y = q0 then (1 : ℝ) else 0) *
            anovaComp (q := q) (d := d) ∅ Ybar x y) =
          anovaComp (q := q) (d := d) ∅ Ybar x0 q0 := by
        intro x
        rw [Finset.sum_eq_single q0]
        · simp only [↓reduceIte, one_mul]; exact hμ_const x x0 q0
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_const, Finset.card_fun, Finset.card_fin,
        nsmul_eq_mul]
      linarith [show (q : ℝ) ^ (-(d : ℤ)) * (((q ^ d : ℕ) : ℝ) *
        anovaComp (q := q) (d := d) ∅ Ybar x0 q0) =
        ((q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ)) *
          anovaComp (q := q) (d := d) ∅ Ybar x0 q0 from by ring, hq_pow]
    have hval_q0 : anovaComp (q := q) (d := d) ∅ Ybar x0 q0 = p := by
      linarith [hsum_c1, hlhs_p, hrhs_c]
    have hval_ne : ∀ (l : List (Fin d)) (y : Fin q), y ≠ q0 → ∀ x,
        applyCoordList (q := q) (d := d) avgCoordOp l Ybar x y = 0 := by
      intro l y hy
      induction l with
      | nil => intro x; simp [applyCoordList, hYbar_val, hy]
      | cons j l ih =>
        intro x; dsimp only [applyCoordList, avgCoordOp]
        simp [ih _]
    ext x y
    by_cases hy : y = q0
    · subst hy
      dsimp [μ]; simp only [↓reduceIte]
      exact (hμ_const x x0 q0).trans hval_q0
    · dsimp [μ]; simp only [hy, ↓reduceIte]
      unfold anovaComp
      have hfun : (fun i : Fin d => if i ∈ (∅ : Finset (Fin d)) then diffCoordOp i else avgCoordOp
          i) =
          avgCoordOp := by funext i; simp
      rw [hfun]
      exact hval_ne (List.finRange d) y hy x
  have hq2 : 2 ≤ q := by omega
  have hinner_eq : vecInnerQ Ybar (applyCoordList offDiagCoordOp (List.finRange d) Ybar) =
      ∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s : Ξ, ∑ s' : Ξ,
        (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
          ξLaw s * ξLaw s' * (f x s * f x' s') := by
    have hk := vecInnerQ_offDiag_eq hq2 Ybar Ybar
    have hker : ∀ x x' : Fin d → Fin q,
        (∏ j : Fin d, (if x' j = x j then 0 else (1 : ℝ) / ((q : ℝ) - 1))) =
        ∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0 := by
      intro x x'
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases h : x' i = x i
      · simp [h]
      · simp [h, hqm1_eq]
    rw [hk]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
    rw [hker x x']
    have hy_sum : (∑ y : Fin q, Ybar x y * Ybar x' y) =
        ∑ s : Ξ, ∑ s' : Ξ, ξLaw s * ξLaw s' * (f x s * f x' s') := by
      rw [Finset.sum_eq_single q0]
      · simp only [hYbar_val, ↓reduceIte]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun s' _ => by ring))
      · intro y _ hy; simp [hYbar_val, hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hy_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun s' _ => by ring))
  have hnorm_mu : vecNormSqQ (anovaComp (q := q) (d := d) ∅ Ybar) = p ^ 2 := by
    rw [hμ_eq]
    unfold vecNormSqQ vecInnerQ μ
    have hq_pow : (q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_pow, zpow_neg, zpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero d hq_ne)
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fun, Finset.card_fin, nsmul_eq_mul]
    linarith [show (q : ℝ) ^ (-(d : ℤ)) * (((q ^ d : ℕ) : ℝ) * (p * p)) =
      ((q : ℝ) ^ (-(d : ℤ)) * ((q ^ d : ℕ) : ℝ)) * p ^ 2 from by ring, hq_pow]
  have hnorm_Ybar_le : vecNormSqQ Ybar ≤ p := by
    unfold vecNormSqQ vecInnerQ
    have hpt : ∀ x : Fin d → Fin q, ∑ y : Fin q, Ybar x y * Ybar x y ≤
        ∑ s : Ξ, ξLaw s * f x s := by
      intro x
      rw [Finset.sum_eq_single q0]
      · simp only [hYbar_val, ↓reduceIte]
        have h01 : 0 ≤ ∑ s : Ξ, ξLaw s * f x s ∧ ∑ s : Ξ, ξLaw s * f x s ≤ 1 := by
          refine ⟨Finset.sum_nonneg (fun s _ => mul_nonneg (hξ.1 s)
            (by rcases hf01 x s with h | h <;> linarith)), ?_⟩
          calc
            ∑ s : Ξ, ξLaw s * f x s ≤ ∑ s : Ξ, ξLaw s * 1 := Finset.sum_le_sum (fun s _ =>
              mul_le_mul_of_nonneg_left (by rcases hf01 x s with h | h <;> linarith) (hξ.1 s))
            _ = 1 := by simp [hξ.2]
        nlinarith
      · intro y _ hy; simp [hYbar_val, hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    calc
      ∑ x : Fin d → Fin q, (q : ℝ) ^ (-(d : ℤ)) * ∑ y : Fin q, Ybar x y * Ybar x y
          ≤ ∑ x : Fin d → Fin q, (q : ℝ) ^ (-(d : ℤ)) * ∑ s : Ξ, ξLaw s * f x s :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpt x) (by positivity))
      _ = p := by
            dsimp [p]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun s _ => by ring)
  let lam : ℝ := 1 / ((q : ℝ) - 1)
  have hlam_pos : 0 < lam := one_div_pos.mpr (by linarith)
  have hlam_le1 : lam ≤ 1 / 31 := by
    dsimp [lam]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlam_sq : lam ^ 2 ≤ 1 / 961 := by nlinarith
  have hT_sum : applyCoordList offDiagCoordOp (List.finRange d) Ybar =
      fun x y => ∑ S : Finset (Fin d), (-lam) ^ S.card * anovaComp S Ybar x y := by
    have hsumY : Ybar = fun x y => ∑ S : Finset (Fin d), anovaComp S Ybar x y := by
      ext x y; exact (anova_sum_all Ybar x y).symm
    conv_lhs => rw [hsumY]
    rw [applyCoordList_sum offDiagCoordOp (fun _ => offDiagCoordOp_add)
      (fun _ => offDiagCoordOp_zero) Finset.univ (List.finRange d)]
    ext x y
    refine Finset.sum_congr rfl (fun S _ => ?_)
    exact congrFun (congrFun (offDiagCoordOp_anovaComp hq2 S Ybar) x) y
  have hη_anova : vecInnerQ Ybar (applyCoordList offDiagCoordOp (List.finRange d) Ybar) =
      ∑ S : Finset (Fin d), (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) := by
    rw [hT_sum]
    have hsumY : Ybar = fun x y => ∑ S : Finset (Fin d), anovaComp S Ybar x y := by
      ext x y; exact (anova_sum_all Ybar x y).symm
    conv_lhs => rw [hsumY]
    rw [vecInnerQ_sum_left Finset.univ (fun S => anovaComp S Ybar)]
    refine Finset.sum_congr rfl (fun S₁ _ => ?_)
    rw [vecInnerQ_sum_right Finset.univ (anovaComp S₁ Ybar)
      (fun S₂ x y => (-lam) ^ S₂.card * anovaComp S₂ Ybar x y)]
    rw [Finset.sum_eq_single S₁]
    · rw [vecInnerQ_smul_right]; rfl
    · intro S₂ _ hne
      rw [vecInnerQ_smul_right, anovaComp_orthog hq_pos hne.symm Ybar Ybar, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hinner_bound : vecInnerQ Ybar (applyCoordList offDiagCoordOp (List.finRange d) Ybar) ≤
      p ^ 2 + lam ^ 2 * (p - p ^ 2) := by
    rw [hη_anova]
    have hpt : ∀ S : Finset (Fin d), S ≠ ∅ →
        (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) ≤
          lam ^ 2 * vecNormSqQ (anovaComp S Ybar) := by
      intro S hSne
      have hcard_ge1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hcoeff : (-lam) ^ S.card ≤ lam ^ 2 := by
        by_cases h1 : S.card = 1
        · rw [h1, pow_one]; linarith [sq_nonneg lam]
        · have h2 : 2 ≤ S.card := by omega
          have hpow1 : (-lam) ^ S.card ≤ lam ^ S.card := by
            by_cases hev : Even S.card
            · rw [hev.neg_pow]
            · have hodd : Odd S.card := Nat.not_even_iff_odd.mp hev
              rw [hodd.neg_pow]; linarith [pow_nonneg hlam_pos.le S.card]
          have hpow2 : lam ^ S.card ≤ lam ^ 2 :=
            pow_le_pow_of_le_one hlam_pos.le (by linarith) h2
          exact le_trans hpow1 hpow2
      exact mul_le_mul_of_nonneg_right hcoeff (vecNormSqQ_nonneg _)
    have hsplit_sum : (∑ S : Finset (Fin d), (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar)) =
        vecNormSqQ (anovaComp (q := q) (d := d) ∅ Ybar) +
        ∑ S ∈ Finset.univ.erase ∅, (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
      simp
    have hrest_le : (∑ S ∈ Finset.univ.erase ∅, (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar)) ≤
        lam ^ 2 * (vecNormSqQ Ybar - vecNormSqQ (anovaComp (q := q) (d := d) ∅ Ybar)) := by
      calc
        ∑ S ∈ Finset.univ.erase ∅, (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar)
            ≤ ∑ S ∈ Finset.univ.erase ∅, lam ^ 2 * vecNormSqQ (anovaComp S Ybar) :=
              Finset.sum_le_sum (fun S hS => hpt S (Finset.mem_erase.mp hS).1)
        _ = lam ^ 2 * ∑ S ∈ Finset.univ.erase ∅, vecNormSqQ (anovaComp S Ybar) :=
              (Finset.mul_sum _ _ _).symm
        _ = lam ^ 2 * (vecNormSqQ Ybar - vecNormSqQ (anovaComp (q := q) (d := d) ∅ Ybar)) := by
              congr 1
              rw [vecNormSqQ_anova_decomp hq_pos Ybar,
                ← Finset.add_sum_erase Finset.univ (fun S => vecNormSqQ (anovaComp S Ybar))
                  (Finset.mem_univ ∅)]
              ring
    rw [hsplit_sum]
    have hsum_comb : vecNormSqQ (anovaComp (q := q) (d := d) ∅ Ybar) +
        lam ^ 2 * (vecNormSqQ Ybar - vecNormSqQ (anovaComp (q := q) (d := d) ∅ Ybar)) ≤
        p ^ 2 + lam ^ 2 * (p - p ^ 2) := by
      rw [hnorm_mu]
      have hsub_le : vecNormSqQ Ybar - p ^ 2 ≤ p - p ^ 2 := by linarith
      linarith [mul_le_mul_of_nonneg_left hsub_le (sq_nonneg lam)]
    linarith
  have hker_sum1 : ∀ x : Fin d → Fin q,
      ∑ x' : Fin d → Fin q, (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) = 1 := by
    intro x
    have h1 := (Fintype.prod_sum (fun i (a : Fin q) =>
      if a ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0)).symm
    rw [h1]
    refine Finset.prod_eq_one (fun i _ => ?_)
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun a : Fin q => if a ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) (Finset.mem_univ (x i))
    have her : ∑ a ∈ Finset.univ.erase (x i),
        (if a ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) = 1 := by
      have hpt : ∀ a ∈ Finset.univ.erase (x i),
          (if a ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) = 1 / ((q - 1 : ℕ) : ℝ) :=
        fun a ha => by simp [(Finset.mem_erase.mp ha).1]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
        mul_one_div, div_self hqm1_pos.ne']
    have hxi : (if x i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) = 0 := by simp
    linarith
  have hker_symm : ∀ x x' : Fin d → Fin q,
      (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) =
      (∏ i : Fin d, if x i ≠ x' i then 1 / ((q - 1 : ℕ) : ℝ) else 0) := fun x x' =>
    Finset.prod_congr rfl (fun i _ => by
      by_cases h : x' i = x i
      · simp [h]
      · have h2 : x i ≠ x' i := Ne.symm h; simp [h, h2])
  have hη_dis_eq : η_dis = 2 * p -
      2 * vecInnerQ Ybar (applyCoordList offDiagCoordOp (List.finRange d) Ybar) := by
    rw [hinner_eq]
    have hpt : ∀ x x' : Fin d → Fin q, ∀ s s' : Ξ,
        (if f x s ≠ f x' s' then (1 : ℝ) else 0) =
        f x s + f x' s' - 2 * (f x s * f x' s') := fun x x' s s' => by
      rcases hf01 x s with h1 | h1 <;> rcases hf01 x' s' with h2 | h2
      · rw [h1, h2]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; norm_num
      · rw [h1, h2]; simp only [ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte]; norm_num
      · rw [h1, h2]; simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]; norm_num
      · rw [h1, h2]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; norm_num
    have hA : ∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s : Ξ, ∑ s' : Ξ,
        (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
          ξLaw s * ξLaw s' * f x s = p := by
      have hterm : ∀ x : Fin d → Fin q,
          (∑ x' : Fin d → Fin q, ∑ s : Ξ, ∑ s' : Ξ,
            (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
              ξLaw s * ξLaw s' * f x s) =
          ∑ s : Ξ, (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * f x s := by
        intro x
        have hstep : ∀ x' : Fin d → Fin q, (∑ s : Ξ, ∑ s' : Ξ,
            (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
              ξLaw s * ξLaw s' * f x s) =
            (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
              ∑ s : Ξ, (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * f x s := by
          intro x'
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have hs' : (∑ s' : Ξ, (q : ℝ) ^ (-(d : ℤ)) *
              (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
                ξLaw s * ξLaw s' * f x s) =
              (∑ s' : Ξ, ξLaw s') * ((∏ i : Fin d, if x' i ≠ x i then
                1 / ((q - 1 : ℕ) : ℝ) else 0) * ((q : ℝ) ^ (-(d : ℤ)) * ξLaw s * f x s)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun s' _ => by ring)
          rw [hs', hξ.2, one_mul]
        simp_rw [hstep, ← Finset.sum_mul, hker_sum1 x, one_mul]
      simp_rw [hterm]
      rfl
    have hB : ∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s : Ξ, ∑ s' : Ξ,
        (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
          ξLaw s * ξLaw s' * f x' s' = p := by
      rw [Finset.sum_comm]
      have hterm : ∀ x' : Fin d → Fin q,
          (∑ x : Fin d → Fin q, ∑ s : Ξ, ∑ s' : Ξ,
            (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
              ξLaw s * ξLaw s' * f x' s') =
          ∑ s' : Ξ, (q : ℝ) ^ (-(d : ℤ)) * ξLaw s' * f x' s' := by
        intro x'
        have hstep : ∀ x : Fin d → Fin q, (∑ s : Ξ, ∑ s' : Ξ,
            (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
              ξLaw s * ξLaw s' * f x' s') =
            (∏ i : Fin d, if x i ≠ x' i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
              ∑ s' : Ξ, (q : ℝ) ^ (-(d : ℤ)) * ξLaw s' * f x' s' := by
          intro x
          rw [hker_symm x x', Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s' _ => ?_)
          have hs : (∑ s : Ξ, (q : ℝ) ^ (-(d : ℤ)) *
              (∏ i : Fin d, if x i ≠ x' i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
                ξLaw s * ξLaw s' * f x' s') =
              (∑ s : Ξ, ξLaw s) * ((∏ i : Fin d, if x i ≠ x' i then
                1 / ((q - 1 : ℕ) : ℝ) else 0) * ((q : ℝ) ^ (-(d : ℤ)) * ξLaw s' * f x' s')) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun s _ => by ring)
          rw [hs, hξ.2, one_mul]
        simp_rw [hstep, ← Finset.sum_mul, hker_sum1 x', one_mul]
      simp_rw [hterm]
      rfl
    have hsplit_all : η_dis =
        (∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s : Ξ, ∑ s' : Ξ,
          (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
            ξLaw s * ξLaw s' * f x s) +
        (∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s : Ξ, ∑ s' : Ξ,
          (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
            ξLaw s * ξLaw s' * f x' s') -
        2 * (∑ x : Fin d → Fin q, ∑ x' : Fin d → Fin q, ∑ s : Ξ, ∑ s' : Ξ,
          (q : ℝ) ^ (-(d : ℤ)) * (∏ i : Fin d, if x' i ≠ x i then 1 / ((q - 1 : ℕ) : ℝ) else 0) *
            ξLaw s * ξLaw s' * (f x s * f x' s')) := by
      dsimp [η_dis]
      simp_rw [hpt, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))))
    rw [hsplit_all, hA, hB]
    ring
  have hp01 : 0 ≤ p ∧ p ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun s _ => mul_nonneg
      (mul_nonneg (by positivity) (hξ.1 s)) (by rcases hf01 x s with h | h <;> linarith))), ?_⟩
    calc
      p ≤ ∑ x : Fin d → Fin q, ∑ s : Ξ, (q : ℝ) ^ (-(d : ℤ)) * ξLaw s * 1 :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun s _ =>
          mul_le_mul_of_nonneg_left (by rcases hf01 x s with h | h <;> linarith) (by positivity)))
      _ = ∑ x : Fin d → Fin q, (q : ℝ) ^ (-(d : ℤ)) * ∑ s : Ξ, ξLaw s := by
        refine Finset.sum_congr rfl (fun x _ => by rw [← Finset.mul_sum]; simp_rw [mul_one])
      _ = 1 := by
        simp_rw [hξ.2, mul_one, Finset.sum_const, Finset.card_fun, Finset.card_fin, nsmul_eq_mul]
        rw [Nat.cast_pow, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero d hq_ne)]
  have hp_var : 0 ≤ p - p ^ 2 := by nlinarith
  have h1m_lam : 1 ≤ 2 * (1 - lam ^ 2) := by linarith
  have hmul : p * (1 - p) ≤ 2 * (1 - lam ^ 2) * (p * (1 - p)) := by
    nlinarith [hp_var]
  rw [hη_dis_eq]
  nlinarith [hinner_bound, hmul]

def permTestD1 (P : CompilerParams) : ℕ :=
  (4 + P.lSig) * P.kPow + 16 * (P.B + 1) + P.Sa + P.H_buf + 2

def permTestE0 (P : CompilerParams) : ℕ :=
  1 + P.Sa * (P.lSig + 5) + 4 * (2 * P.B + P.s0 / 8) + 2 * P.B * P.q * (P.lSig + 9)

def permTestE2 (P : CompilerParams) : ℕ :=
  permTestE0 P * (1 + 8 * P.B + 4 * P.B * P.q)

noncomputable def permTestDs (P : CompilerParams) : ℝ :=
  ∑ ℓ : Fin P.lSig, ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e

noncomputable def permTestRa (P : CompilerParams) : ℝ :=
  permTestCs P - permTestDs P

private lemma compilerParams_D1_bounds (P : CompilerParams) :
    0 < permTestD1 P ∧
    log2 (P.M0 * P.N_buf : ℝ) ≤ (permTestD1 P : ℝ) ∧
    log2 (P.N_buf : ℝ) ≤ (permTestD1 P : ℝ) ∧
    (P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ) + log2 (P.N_buf : ℝ) ≤
      (permTestD1 P : ℝ) ∧
    0 ≤ permTestDs P ∧ permTestDs P < 1 ∧
    0 ≤ permTestRa P ∧ permTestRa P ≤ (P.B : ℝ) ∧
    (permTestRa P ≤ 2 * (P.B : ℝ)) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hZ := P.Z_num_bounds
  have hH_ge4 : 4 ≤ P.H_buf := by
    unfold CompilerParams.H_buf CompilerParams.s0; have := P.h_bounds.1; omega
  have hN_le : P.N_buf ≤ 2 ^ (P.Sa + P.H_buf + 1) := by
    unfold CompilerParams.N_buf
    calc
      P.Z_num * (2 ^ P.H_buf - 1) ≤ 2 ^ (1 + P.Sa) * 2 ^ P.H_buf :=
        Nat.mul_le_mul hZ.2.le (Nat.sub_le _ _)
      _ = 2 ^ (P.Sa + P.H_buf + 1) := by rw [← pow_add]; congr 1; omega
  have hlogN : log2 (P.N_buf : ℝ) ≤ (P.Sa : ℝ) + (P.H_buf : ℝ) + 1 := by
    have h1 := log2_le_log2 (Nat.cast_pos.mpr hN_pos) (by exact_mod_cast hN_le :
      (P.N_buf : ℝ) ≤ ((2 ^ (P.Sa + P.H_buf + 1) : ℕ) : ℝ))
    rw [log2_two_pow] at h1
    push_cast at h1
    linarith
  have hlogT : log2 (P.T_tag : ℝ) = 16 * ((P.B : ℝ) + 1) := by
    unfold CompilerParams.T_tag
    rw [log2_two_pow]
    push_cast; ring
  have hlogM0 : log2 (P.M0 : ℝ) =
      (4 + (P.lSig : ℝ)) * (P.kPow : ℝ) + 16 * ((P.B : ℝ) + 1) := by
    have h1 : (P.M0 : ℝ) = (2 : ℝ) ^ ((4 + P.lSig) * P.kPow) * (P.T_tag : ℝ) := by
      unfold CompilerParams.M0 CompilerParams.q
      push_cast; rw [← pow_mul]; ring
    rw [h1, log2_mul_pos (by positivity) (Nat.cast_pos.mpr P.T_tag_pos), log2_two_pow, hlogT]
    push_cast; ring
  have hD1_eq : (permTestD1 P : ℝ) =
      (4 + (P.lSig : ℝ)) * (P.kPow : ℝ) + 16 * ((P.B : ℝ) + 1) +
        (P.Sa : ℝ) + (P.H_buf : ℝ) + 2 := by
    unfold permTestD1; push_cast; ring
  have hlogMN : log2 (P.M0 * P.N_buf : ℝ) = log2 (P.M0 : ℝ) + log2 (P.N_buf : ℝ) :=
    log2_mul_pos (Nat.cast_pos.mpr hM0_pos) (Nat.cast_pos.mpr hN_pos)
  have hsig := permTest_gibbs_sig_prop P
  have hds_nn : 0 ≤ permTestDs P := by
    unfold permTestDs
    exact Finset.sum_nonneg (fun ℓ _ => Finset.sum_nonneg (fun e _ =>
      mul_nonneg ((hsig.1 ℓ).1.1 e) (by unfold gibbsSigCost; split_ifs <;> positivity)))
  have hds_lt1 : permTestDs P < 1 := hsig.2.1
  have hlk_le_Sa : P.lSig * P.kPow ≤ P.Sa := by
    unfold CompilerParams.Sa
    calc
      P.lSig * P.kPow = ∑ _ℓ ∈ Finset.range P.lSig, P.kPow := by simp
      _ ≤ ∑ ℓ ∈ Finset.range P.lSig, P.aSig ℓ := Finset.sum_le_sum (fun ℓ _ => by
          unfold CompilerParams.aSig CompilerParams.wSig
          have hw : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
          nlinarith [P.q_ge_32, (Nat.lt_pow_self (by norm_num : 1 < 2) : P.kPow < P.q).le])
  have hSa_le_B : P.Sa ≤ P.B := by unfold CompilerParams.B; omega
  have hZa := log2_Z_num_sub_Sa P
  have hlk_ge5 : 5 ≤ P.lSig * P.kPow := by
    have h1 := P.lSig_pos
    have h2 := P.five_le_kPow
    nlinarith
  have hCs_ge : 1 ≤ permTestCs P := by
    unfold permTestCs
    have hlkR : (5 : ℝ) ≤ (P.lSig : ℝ) * (P.kPow : ℝ) := by exact_mod_cast hlk_ge5
    linarith [hZa.2]
  have hCs_le : permTestCs P ≤ (P.B : ℝ) := by
    unfold permTestCs
    have h1 : (P.lSig : ℝ) * (P.kPow : ℝ) ≤ (P.B : ℝ) := by
      exact_mod_cast (le_trans hlk_le_Sa hSa_le_B)
    linarith [hZa.1]
  have hB_nn : (0 : ℝ) ≤ (P.B : ℝ) := Nat.cast_nonneg _
  have hk_nn : (0 : ℝ) ≤ (P.kPow : ℝ) := Nat.cast_nonneg _
  refine ⟨by unfold permTestD1; omega, ?_, ?_, ?_, hds_nn, hds_lt1, ?_, ?_, ?_⟩
  · linarith
  · have h_nonneg : 0 ≤ (4 + (P.lSig : ℝ)) * (P.kPow : ℝ) + 16 * ((P.B : ℝ) + 1) := by positivity
    linarith
  · have h_nonneg : 0 ≤ 4 * (P.kPow : ℝ) := by positivity
    linarith
  · unfold permTestRa; linarith
  · unfold permTestRa; linarith
  · unfold permTestRa; linarith

private lemma largest_JCover_eq62_channel (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) :
    let L := permTestToLossTable T D r0 rt
    let K := K_J L b D hD0.le
    ∃ (μ l : Word L.X b.1 → ℝ),
      IsProbDist μ ∧ IsUpperVector L b l ∧
      (∑ u : Word L.X b.1, μ u * l u ≤ (b.1 : ℝ) * (D : ℝ)) ∧
      ((b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ ≤ log2 (K : ℝ)) ∧
      0 ≤ (b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ - (b.1 : ℝ) * (rt : ℝ) := by
  classical
  intro L K
  obtain ⟨hK1, cov, hcov, hfeas⟩ := (K_J_spec L b D hD0.le).2
  have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := fin_univ_nonempty hK1
  obtain ⟨k0, _, hk0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin K))
    (fun k => (cov k).card) hK_ne
  have hsub_cov : (Finset.univ : Finset (Word L.X b.1)) ⊆ Finset.univ.biUnion cov := by
    intro u _
    obtain ⟨k, hk⟩ := hcov u
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩
  have hcard_le : L.X ^ b.1 ≤ K * (cov k0).card := by
    have h1 : (Finset.univ : Finset (Word L.X b.1)).card ≤
        (Finset.univ.biUnion cov).card := Finset.card_le_card hsub_cov
    have h2 : (Finset.univ.biUnion cov).card ≤ ∑ k : Fin K, (cov k).card :=
      Finset.card_biUnion_le
    have h3 : ∑ k : Fin K, (cov k).card ≤ ∑ _k : Fin K, (cov k0).card :=
      Finset.sum_le_sum (fun k _ => hk0_max k (Finset.mem_univ k))
    have h4 : ∑ _k : Fin K, (cov k0).card = K * (cov k0).card := by simp
    have h5 : (Finset.univ : Finset (Word L.X b.1)).card = L.X ^ b.1 := by
      simp [Fintype.card_fin]
    omega
  have hX_pow_pos : 0 < L.X ^ b.1 := pow_pos L.hX _
  have hB0_pos : 0 < (cov k0).card := by
    by_contra h0
    have hc0 : (cov k0).card = 0 := by omega
    rw [hc0, mul_zero] at hcard_le
    omega
  let B0 : Finset (Word L.X b.1) := cov k0
  let μ : Word L.X b.1 → ℝ := fun u => if u ∈ B0 then 1 / (B0.card : ℝ) else 0
  have hB0_posR : (0 : ℝ) < (B0.card : ℝ) := Nat.cast_pos.mpr hB0_pos
  have hμ_prob : IsProbDist μ := by
    refine ⟨fun u => by dsimp [μ]; split_ifs <;> positivity, ?_⟩
    dsimp [μ]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hB0_posR.ne']
  obtain ⟨dec, hdec⟩ := hfeas k0
  let q_nonempty : (Finset.univ : Finset (Fin b.1 → Fin L.Q)).Nonempty :=
    ⟨fun _ => ⟨0, L.hQ⟩, Finset.mem_univ _⟩
  let l : Word L.X b.1 → ℝ := fun u =>
    Finset.univ.sup' q_nonempty
      (fun q => ∑ i : Fin b.1, ∑ a : Fin L.A, (dec q i).probs a * (L.c (u i) (q i) a : ℝ))
  have hl_upper : IsUpperVector L b l := by
    rw [upperVector_duality]
    refine ⟨fun u => Finset.le_sup'_of_le _ (Finset.mem_univ (fun _ => ⟨0, L.hQ⟩))
        (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ =>
          mul_nonneg ((dec _ i).nonneg a) (Rat.cast_nonneg.mpr (L.h_bounds _ _ _).1)))),
      fun u => Finset.sup'_le _ _ (fun q _ => by
        calc
          ∑ i : Fin b.1, ∑ a : Fin L.A, (dec q i).probs a * (L.c (u i) (q i) a : ℝ)
              ≤ ∑ i : Fin b.1, ∑ a : Fin L.A, (dec q i).probs a * 1 :=
                Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ =>
                  mul_le_mul_of_nonneg_left (by exact_mod_cast (L.h_bounds _ _ _).2)
                    ((dec q i).nonneg a)))
          _ = ∑ _i : Fin b.1, (1 : ℝ) := Finset.sum_congr rfl (fun i _ => by
                simp only [mul_one, (dec q i).sum_one])
          _ = (b.1 : ℝ) := by simp),
      dec, fun u q => Finset.le_sup' (fun q' => ∑ i : Fin b.1, ∑ a : Fin L.A,
        (dec q' i).probs a * (L.c (u i) (q' i) a : ℝ)) (Finset.mem_univ q)⟩
  have hl_feas : ∀ u ∈ B0, l u ≤ (b.1 : ℝ) * (D : ℝ) := fun u hu =>
    Finset.sup'_le _ _ (fun q _ => hdec u hu q)
  have hcost : ∑ u : Word L.X b.1, μ u * l u ≤ (b.1 : ℝ) * (D : ℝ) := by
    calc
      ∑ u : Word L.X b.1, μ u * l u
          ≤ ∑ u : Word L.X b.1, μ u * ((b.1 : ℝ) * (D : ℝ)) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            by_cases hu : u ∈ B0
            · exact mul_le_mul_of_nonneg_left (hl_feas u hu) (hμ_prob.1 u)
            · simp [μ, hu]
      _ = (b.1 : ℝ) * (D : ℝ) := by rw [← Finset.sum_mul, hμ_prob.2, one_mul]
  have hH_eq : shannonEntropy μ = log2 (B0.card : ℝ) := by
    unfold shannonEntropy
    have hpt : ∀ u : Word L.X b.1,
        (if μ u = 0 then (0 : ℝ) else -(μ u * log2 (μ u))) =
        if u ∈ B0 then (1 / (B0.card : ℝ)) * log2 (B0.card : ℝ) else 0 := by
      intro u
      by_cases hu : u ∈ B0
      · have hmu_ne : μ u ≠ 0 := by dsimp [μ]; simp [hu, hB0_posR.ne']
        simp only [hmu_ne, ↓reduceIte, hu]
        dsimp [μ]; simp only [hu, ↓reduceIte]
        have hlog : log2 (1 / (B0.card : ℝ)) = -log2 (B0.card : ℝ) := by
          unfold log2
          rw [one_div, Real.log_inv]
          ring
        rw [hlog]; ring
      · have hmu0 : μ u = 0 := by dsimp [μ]; simp [hu]
        simp [hmu0, hu]
    rw [Finset.sum_congr rfl (fun u _ => hpt u), ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp [hB0_posR.ne']
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hX_posR : (0 : ℝ) < ((L.X ^ b.1 : ℕ) : ℝ) := Nat.cast_pos.mpr hX_pow_pos
  have hlogX_pow : (b.1 : ℝ) * log2 (L.X : ℝ) = log2 ((L.X ^ b.1 : ℕ) : ℝ) := by
    unfold log2
    rw [Nat.cast_pow, Real.log_pow]
    ring
  have hrate_le : (b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ ≤ log2 (K : ℝ) := by
    rw [hH_eq, hlogX_pow]
    have hlog_div : log2 ((L.X ^ b.1 : ℕ) : ℝ) - log2 (B0.card : ℝ) =
        log2 (((L.X ^ b.1 : ℕ) : ℝ) / (B0.card : ℝ)) := by
      unfold log2
      rw [Real.log_div hX_posR.ne' hB0_posR.ne']
      ring
    rw [hlog_div]
    refine log2_le_log2 (div_pos hX_posR hB0_posR) ?_
    rw [div_le_iff₀ hB0_posR]
    exact_mod_cast hcard_le
  let K_bound : ℝ := ((L.X ^ b.1 : ℕ) : ℝ) / (B0.card : ℝ)
  have hK_bound_pos : 0 < K_bound := div_pos hX_posR hB0_posR
  have hlog_Kb : log2 K_bound = (b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ := by
    rw [hH_eq, hlogX_pow]
    unfold log2 K_bound
    rw [Real.log_div hX_posR.ne' hB0_posR.ne']
    ring
  have heq62 := permTest_eq_6_2 T hD0 hD1 hr0 hrt1 hrt2 b (ι := PUnit) (fun _ => (1 : ℝ))
    ⟨fun _ => zero_le_one, by simp⟩ (fun _ => μ) (fun _ => hμ_prob) (fun _ => l)
    (fun _ => hl_upper) (D_lim := (D : ℝ)) (K_bound := K_bound) hK_bound_pos
    (by simp [hcost]) (by simp [hlog_Kb])
  have hs_tot_nn : 0 ≤ (b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ - (b.1 : ℝ) * (rt : ℝ) := by
    have h1 := heq62.1
    rw [hlog_Kb] at h1
    linarith
  exact ⟨μ, l, hμ_prob, hl_upper, hcost, hrate_le, hs_tot_nn⟩

private lemma eq63_active_mass_bound (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {μ l : Word (permTestToLossTable T D r0 rt).X b.1 → ℝ}
    (hμ : IsProbDist μ) (hl : IsUpperVector (permTestToLossTable T D r0 rt) b l)
    (hcost : ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ u * l u ≤ (b.1 : ℝ) * (D : ℝ))
    {s : ℝ} (hs_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
      (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) - shannonEntropy μ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hsu : s ≤ u ^ 2) :
    let P := compilerParamsOf T D r0 rt
    let eMB := permTestMainEquivBuf P b.1
    let px : Word P.M0 b.1 → ℝ := margLeft (fun xy => μ (eMB.symm xy))
    let pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ (eMB.symm xy)) x v else 0
    let eRF := rawFiberEquiv P b.1
    let pRaw : Word (Fin 4 → Fin P.q) b.1 → ℝ := margLeft (fun Ry => px (eRF.symm Ry))
    let pFib : Word (Fin 4 → Fin P.q) b.1 →
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ := fun R y =>
      if pRaw R = 0 then (if y = stepAlphaInhab P b.1 then 1 else 0)
      else condProb (fun Ry => px (eRF.symm Ry)) R y
    let S_mask : Word (Fin 4 → Fin P.q) b.1 → Fin b.1 → Bool := fun R i =>
      decide (1 / 2 ≤ ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * permTestTheta P (pbuf (eRF.symm (R, y)) i))
    let D1 : ℝ := (permTestD1 P : ℝ)
    0 ≤ s ∧
    (b.1 : ℝ) * ((rt : ℝ) - (5 + 4 * D1) * u) / D1 ≤
      ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
  intro P eMB px pbuf eRF pRaw pFib S_mask D1
  have hP_exact := compilerParamsOf_exact hD0 hD1 hr0 hrt1 hrt2
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  let K_bound : ℝ := (2 : ℝ) ^ ((b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s)
  have hK_pos : 0 < K_bound := Real.rpow_pos_of_pos (by norm_num) _
  have hlogK : log2 K_bound = (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s := by
    unfold log2 K_bound
    rw [Real.log_rpow (by norm_num)]
    field_simp [log_two_pos.ne']
  have heq62 := permTest_eq_6_2 T hD0 hD1 hr0 hrt1 hrt2 b (ι := PUnit) (fun _ => (1 : ℝ))
    ⟨fun _ => zero_le_one, by simp⟩ (fun _ => μ) (fun _ => hμ) (fun _ => l) (fun _ => hl)
    (D_lim := (D : ℝ)) (K_bound := K_bound) hK_pos (by simp [hcost])
    (by simp [hlogK, hs_eq])
  dsimp only at heq62
  have hs_tot_eq : log2 K_bound - (b.1 : ℝ) * (rt : ℝ) +
      (b.1 : ℝ) * (P.denom : ℝ) * ((D : ℝ) - (D : ℝ)) = (b.1 : ℝ) * s := by
    rw [hlogK]; ring
  rw [hs_tot_eq] at heq62
  have hs_nn : 0 ≤ s := by
    have h1 : 0 ≤ (b.1 : ℝ) * s := heq62.1
    exact nonneg_of_mul_nonneg_right h1 hb_pos
  have hsu1 : s ≤ u := le_trans hsu (by nlinarith)
  have hjoint : IsProbDist (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 => μ (eMB.symm xy)) :=
    ⟨fun _ => hμ.1 _, (Fintype.sum_equiv eMB.symm _ _ (fun _ => rfl)).trans hμ.2⟩
  have hpx_prob : IsProbDist px := margLeft_isProbDist hjoint
  have hpx_rf : IsProbDist (fun Ry : Word (Fin 4 → Fin P.q) b.1 ×
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) => px (eRF.symm Ry)) :=
    ⟨fun _ => hpx_prob.1 _, (Fintype.sum_equiv eRF.symm _ _ (fun _ => rfl)).trans hpx_prob.2⟩
  have hpRaw_prob : IsProbDist pRaw := margLeft_isProbDist hpx_rf
  have hpFib_prob : ∀ R, IsProbDist (pFib R) := fun R => by
    by_cases hR : pRaw R = 0
    · simp only [pFib, hR, ↓reduceIte]; exact isProbDist_dirac_step _
    · simp only [pFib, hR, ↓reduceIte]; exact condProb_isProbDist hpx_rf hR
  have hD1_bnd := compilerParams_D1_bounds P
  have hX_eq : (permTestToLossTable T D r0 rt).X = P.M0 * P.N_buf := rfl
  have hH_μ : shannonEntropy μ =
      shannonEntropy px + ∑ x : Word P.M0 b.1,
        px x * shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x) := by
    have h1 : shannonEntropy (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 => μ (eMB.symm xy)) =
        shannonEntropy μ := shannonEntropy_equiv_invariant eMB.symm μ
    rw [← h1]
    exact entropy_chain_rule hjoint
  have hH_px : shannonEntropy px =
      shannonEntropy pRaw + ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * shannonEntropy (pFib R) := by
    have h1 : shannonEntropy (fun Ry => px (eRF.symm Ry)) = shannonEntropy px :=
      shannonEntropy_equiv_invariant eRF.symm px
    rw [← h1, entropy_chain_rule hpx_rf]
    congr 1
    refine Finset.sum_congr rfl (fun R _ => ?_)
    by_cases hR : pRaw R = 0
    · simp [hR]
    · simp [pFib, hR]
  have hlogT : log2 (P.T_tag : ℝ) = 16 * ((P.B : ℝ) + 1) := by
    unfold CompilerParams.T_tag; rw [log2_two_pow]; push_cast; ring
  have hlogM0 : log2 (P.M0 : ℝ) = 4 * (P.kPow : ℝ) +
      ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) := by
    have h1 : (P.M0 : ℝ) = (2 : ℝ) ^ ((4 + P.lSig) * P.kPow) * (P.T_tag : ℝ) := by
      unfold CompilerParams.M0 CompilerParams.q; push_cast; rw [← pow_mul]; ring
    rw [h1, log2_mul_pos (by positivity) (Nat.cast_pos.mpr P.T_tag_pos), log2_two_pow]
    push_cast; ring
  have hfib_deficit : ∀ R : Word (Fin 4 → Fin P.q) b.1,
      (b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) - shannonEntropy (pFib R) ≤
      expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R)) +
      ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
        ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
    intro R
    let γ := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
    have hop : ∀ (k : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 k → ℝ),
        IsProbDist p0 → IsProbDist q0 →
        let κ := permTestStepOp P b.1 (S_mask R) k p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : stepAlpha P b.1 k → ℝ,
          |probCov κ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p0 f * probVar q0 g)) :=
      fun k p0 q0 hp0 hq0 => permTestStepOp_prop P b.1 (S_mask R) k p0 q0 hp0 hq0
    let logAlph : Fin (b.1 * (P.lSig + 1)) → ℝ := fun k =>
      if k.1 % (P.lSig + 1) < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ)
    let activeCap : Fin (b.1 * (P.lSig + 1)) → ℝ := fun k =>
      let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
      if S_mask R i then logAlph k else 0
    have hsum_log : (∑ k : Fin (b.1 * (P.lSig + 1)), logAlph k) =
        (b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) := by
      rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type]
      have hrow : ∀ i : Fin b.1, (∑ s : Fin (P.lSig + 1), logAlph (prodStepEquiv P b.1 (i, s))) =
          (P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ) := by
        intro i
        have hk_mod : ∀ s : Fin (P.lSig + 1), (prodStepEquiv P b.1 (i, s)).1 % (P.lSig + 1) = s.1 :=
          fun s => by
            dsimp [prodStepEquiv]
            rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        rw [Fin.sum_univ_castSucc]
        have hhead : (∑ j : Fin P.lSig, logAlph (prodStepEquiv P b.1 (i, j.castSucc))) =
            (P.lSig : ℝ) * (P.kPow : ℝ) := by
          have h1 : ∀ j : Fin P.lSig, logAlph (prodStepEquiv P b.1 (i, j.castSucc)) =
              (P.kPow : ℝ) := fun j => by
            dsimp [logAlph]; rw [hk_mod j.castSucc]; simp [j.2]
          rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
        have hlast : logAlph (prodStepEquiv P b.1 (i, Fin.last P.lSig)) = log2 (P.T_tag : ℝ) := by
          dsimp [logAlph]; rw [hk_mod (Fin.last P.lSig)]; simp
        rw [hhead, hlast]
      rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
    have hsum_act : (∑ k : Fin (b.1 * (P.lSig + 1)), activeCap k) =
        ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
          ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
      rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type]
      have hrow : ∀ i : Fin b.1,
          (∑ s : Fin (P.lSig + 1), activeCap (prodStepEquiv P b.1 (i, s))) =
          (if S_mask R i then (1 : ℝ) else 0) *
            ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) := by
        intro i
        have hk_div : ∀ s : Fin (P.lSig + 1), (prodStepEquiv P b.1 (i, s)).1 / (P.lSig + 1) = i.1 :=
          fun s => by
            dsimp [prodStepEquiv]
            rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < P.lSig + 1),
              Nat.div_eq_of_lt s.2, zero_add]
        have hk_mod : ∀ s : Fin (P.lSig + 1), (prodStepEquiv P b.1 (i, s)).1 % (P.lSig + 1) = s.1 :=
          fun s => by
            dsimp [prodStepEquiv]
            rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        have hi_eq : ∀ s : Fin (P.lSig + 1),
            (⟨(prodStepEquiv P b.1 (i, s)).1 / (P.lSig + 1), Nat.div_lt_of_lt_mul
              (by rw [mul_comm]; exact (prodStepEquiv P b.1 (i, s)).2)⟩ : Fin b.1) = i :=
          fun s => by ext; exact hk_div s
        by_cases hm : S_mask R i
        · simp only [hm, ↓reduceIte, one_mul]
          rw [Fin.sum_univ_castSucc]
          have hhead : (∑ j : Fin P.lSig, activeCap (prodStepEquiv P b.1 (i, j.castSucc))) =
              (P.lSig : ℝ) * (P.kPow : ℝ) := by
            have h1 : ∀ j : Fin P.lSig, activeCap (prodStepEquiv P b.1 (i, j.castSucc)) =
                (P.kPow : ℝ) := fun j => by
              dsimp [activeCap, logAlph]
              rw [hi_eq j.castSucc, hk_mod j.castSucc]; simp [hm, j.2]
            rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
          have hlast : activeCap (prodStepEquiv P b.1 (i, Fin.last P.lSig)) =
              log2 (P.T_tag : ℝ) := by
            dsimp [activeCap, logAlph]
            rw [hi_eq (Fin.last P.lSig), hk_mod (Fin.last P.lSig)]; simp [hm]
          rw [hhead, hlast]
        · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
          simp only [hmf, Bool.false_eq_true, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero (fun s _ => ?_)
          dsimp [activeCap]
          rw [hi_eq s, hmf]; simp
      rw [Finset.sum_congr rfl (fun i _ => hrow i), ← Finset.sum_mul, mul_comm]
    have hpt : ∀ (k : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 k → ℝ),
        IsProbDist p0 → IsProbDist q0 →
        logAlph k - (shannonEntropy p0 + shannonEntropy q0) / 2 ≤
          permTestStepSlack P b.1 (S_mask R) k p0 q0 (permTestStepOp P b.1 (S_mask R) k p0 q0) +
            activeCap k := by
      intro k p0 q0 hp0 hq0
      have hsl := permTestStepSlack_lower_props P b.1 (S_mask R) k p0 q0 hp0 hq0
      let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
      by_cases hm : S_mask R i = true
      · have hact_eq : activeCap k = logAlph k := by dsimp [activeCap]; simp [hm]
        rw [hact_eq]
        have hH_nn : ∀ p' : stepAlpha P b.1 k → ℝ, IsProbDist p' → 0 ≤ shannonEntropy p' := by
          intro p' hp'
          unfold shannonEntropy
          refine Finset.sum_nonneg (fun x _ => ?_)
          by_cases hx : p' x = 0
          · simp [hx]
          · simp only [hx, ↓reduceIte]
            have hp_pos : 0 < p' x := lt_of_le_of_ne (hp'.1 x) (Ne.symm hx)
            have hp_le1 : p' x ≤ 1 := isProbDist_le_one hp' x
            have hlog_np : log2 (p' x) ≤ 0 := by
              unfold log2
              exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp_pos.le hp_le1)
                log_two_pos.le
            linarith [mul_nonpos_of_nonneg_of_nonpos hp_pos.le hlog_np]
        linarith [hsl.1, hH_nn p0 hp0, hH_nn q0 hq0]
      · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
        have hact0 : activeCap k = 0 := by dsimp [activeCap]; simp [hmf]
        rw [hact0, add_zero]
        unfold permTestStepSlack permTestTargetConst permTestPairCostTerm
        change logAlph k - (shannonEntropy p0 + shannonEntropy q0) / 2 ≤
          (if S_mask R i then _ else if k.1 % (P.lSig + 1) < P.lSig then (P.kPow : ℝ)
            else log2 (P.T_tag : ℝ)) - (shannonEntropy p0 + shannonEntropy q0) / 2 +
            (if S_mask R i then _ else 0)
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, add_zero]
        dsimp [logAlph]
        exact le_rfl
    have hexp_Hl := expectedStepSum_entropy_left (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib_prob R) (hpFib_prob R) (by norm_num)
      (permTestStepOp P b.1 (S_mask R)) hop
    have hexp_Hr := expectedStepSum_entropy_right (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib_prob R) (hpFib_prob R) (by norm_num)
      (permTestStepOp P b.1 (S_mask R)) hop
    have hexp_const := expectedStepSum_const (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib_prob R) (hpFib_prob R) (by norm_num)
      (permTestStepOp P b.1 (S_mask R)) hop logAlph
    have hexp_act := expectedStepSum_const (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib_prob R) (hpFib_prob R) (by norm_num)
      (permTestStepOp P b.1 (S_mask R)) hop activeCap
    have havgH : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (fun _ p0 q0 _ => (shannonEntropy p0 + shannonEntropy q0) / 2) =
        shannonEntropy (pFib R) := by
      have h1 : (fun (k : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 k → ℝ)
            (_ : stepAlpha P b.1 k × stepAlpha P b.1 k → ℝ) =>
            (shannonEntropy p0 + shannonEntropy q0) / 2) =
          fun k p0 q0 κ => ((shannonEntropy p0 / 2) + (shannonEntropy q0 / 2)) := by
        funext k p0 q0 κ; ring
      have haddH := expectedStepSum_add (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib_prob R) (hpFib_prob R) (by norm_num)
        (permTestStepOp P b.1 (S_mask R)) hop
        (fun _ p0 _ _ => shannonEntropy p0) (fun _ _ q0 _ => shannonEntropy q0)
      have h2 := expectedStepSum_add (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib_prob R) (hpFib_prob R) (by norm_num)
        (permTestStepOp P b.1 (S_mask R)) hop
        (fun _ p0 q0 _ => (shannonEntropy p0 + shannonEntropy q0) / 2)
        (fun _ p0 q0 _ => (shannonEntropy p0 + shannonEntropy q0) / 2)
      have hsum_fn : (fun (k : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 k → ℝ)
            (κ : stepAlpha P b.1 k × stepAlpha P b.1 k → ℝ) =>
            (shannonEntropy p0 + shannonEntropy q0) / 2 +
              (shannonEntropy p0 + shannonEntropy q0) / 2) =
          (fun _ p0 q0 _ => shannonEntropy p0 + shannonEntropy q0) := by
        funext k p0 q0 κ; ring
      dsimp only at hexp_Hl hexp_Hr haddH h2
      rw [hsum_fn, haddH, hexp_Hl, hexp_Hr] at h2
      linarith
    have hsub := expectedStepSum_sub (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib_prob R) (hpFib_prob R) (by norm_num)
      (permTestStepOp P b.1 (S_mask R)) hop
      (fun k _ _ _ => logAlph k) (fun _ p0 q0 _ => (shannonEntropy p0 + shannonEntropy q0) / 2)
    have hadd := expectedStepSum_add (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib_prob R) (hpFib_prob R) (by norm_num)
      (permTestStepOp P b.1 (S_mask R)) hop
      (permTestStepSlack P b.1 (S_mask R)) (fun k _ _ _ => activeCap k)
    have hmono := expectedStepSum_mono (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib_prob R) (hpFib_prob R) (by norm_num)
      (permTestStepOp P b.1 (S_mask R)) hop
      (fun k p0 q0 _ => logAlph k - (shannonEntropy p0 + shannonEntropy q0) / 2)
      (fun k p0 q0 κ => permTestStepSlack P b.1 (S_mask R) k p0 q0 κ + activeCap k)
      hpt
    dsimp only at hexp_const hexp_act hsub hadd hmono
    rw [hsum_log] at hexp_const
    rw [hsum_act] at hexp_act
    linarith
  have hmain_def : (b.1 : ℝ) * log2 (P.M0 : ℝ) - shannonEntropy px ≤
      ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) +
      (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
          (permTestStepSlack P b.1 (S_mask R))) +
      ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
        ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
          ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
    rw [hH_px, hlogM0, mul_add]
    have hfib_sum : ∑ R : Word (Fin 4 → Fin P.q) b.1,
        pRaw R * ((b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) -
          shannonEntropy (pFib R)) ≤
        (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
          expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
            (permTestStepSlack P b.1 (S_mask R))) +
        ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
          ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
            ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
      calc
        ∑ R : Word (Fin 4 → Fin P.q) b.1,
            pRaw R * ((b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) -
              shannonEntropy (pFib R))
            ≤ ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
                (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                  (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
                  (permTestStepSlack P b.1 (S_mask R)) +
                ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
                  ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left (hfib_deficit R)
                (hpRaw_prob.1 R))
        _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl (fun R _ => by ring)
    have hconst_R : ∑ R : Word (Fin 4 → Fin P.q) b.1,
        pRaw R * ((b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ))) =
        (b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) := by
      rw [← Finset.sum_mul, hpRaw_prob.2, one_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hconst_R] at hfib_sum
    linarith
  have hbuf_pt : ∀ (x : Word P.M0 b.1) (i : Fin b.1),
      px x ≠ 0 →
      log2 (P.N_buf : ℝ) - shannonEntropy (pbuf x i) ≤
      4 * permTestJp P (pbuf x i) + log2 (P.N_buf : ℝ) * permTestTheta P (pbuf x i) := by
    intro x i hx
    have hpbuf_i : IsProbDist (pbuf x i) :=
      marginal_isProbDist (condProb_isProbDist hjoint hx) i
    have hH_nn : 0 ≤ shannonEntropy (pbuf x i) := by
      unfold shannonEntropy
      refine Finset.sum_nonneg (fun y _ => ?_)
      by_cases hy : pbuf x i y = 0
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        have hy_pos : 0 < pbuf x i y := lt_of_le_of_ne (hpbuf_i.1 y) (Ne.symm hy)
        have hy_le1 : pbuf x i y ≤ 1 := isProbDist_le_one hpbuf_i y
        have hlog_np : log2 (pbuf x i y) ≤ 0 := by
          unfold log2
          exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hy_pos.le hy_le1) log_two_pos.le
        linarith [mul_nonpos_of_nonneg_of_nonpos hy_pos.le hlog_np]
    unfold permTestJp permTestCb permTestLp permTestTheta
    by_cases hth : bufBayesLoss P (pbuf x i) ≤ (P.h : ℝ)
    · simp only [hth, ↓reduceIte, sub_self, mul_zero, zero_mul, zero_add, mul_one]
      linarith
    · simp only [hth, ↓reduceIte, sub_zero, mul_one, mul_zero, add_zero]
      ring_nf; exact le_rfl
  have htheta_tri : ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestTheta P (pbuf x i) ≤
      (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0)) +
      ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
        ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
            (if S_mask R i then (1 : ℝ) else 0)| := by
    have hL : (∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestTheta P (pbuf x i)) =
        ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
          ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
            pFib R y * permTestTheta P (pbuf (eRF.symm (R, y)) i) := by
      rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun R _ => ?_)
      have hterm : ∀ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          px (eRF.symm (R, y)) = pRaw R * pFib R y := fun y => by
        by_cases hR : pRaw R = 0
        · have h0 : px (eRF.symm (R, y)) = 0 := by
            have hsum : ∑ y', px (eRF.symm (R, y')) = pRaw R := rfl
            rw [hR] at hsum
            exact le_antisymm (le_trans (Finset.single_le_sum (fun y' _ => hpx_prob.1 _)
              (Finset.mem_univ y)) hsum.le) (hpx_prob.1 _)
          rw [h0, hR, zero_mul]
        · have hcond : pFib R y = px (eRF.symm (R, y)) / pRaw R := by
            dsimp [pFib]; simp [hR, condProb, pRaw]
          rw [hcond, mul_div_cancel₀ _ hR]
      simp_rw [hterm, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
    rw [hL]
    have hpt : ∀ R : Word (Fin 4 → Fin P.q) b.1, ∀ i : Fin b.1,
        ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * permTestTheta P (pbuf (eRF.symm (R, y)) i) ≤
        (if S_mask R i then (1 : ℝ) else 0) +
        ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
            (if S_mask R i then (1 : ℝ) else 0)| := by
      intro R i
      calc
        ∑ y, pFib R y * permTestTheta P (pbuf (eRF.symm (R, y)) i)
            ≤ ∑ y, pFib R y * ((if S_mask R i then (1 : ℝ) else 0) +
                |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
                  (if S_mask R i then (1 : ℝ) else 0)|) := by
              refine Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
                (by linarith [le_abs_self (permTestTheta P (pbuf (eRF.symm (R, y)) i) -
                  (if S_mask R i then (1 : ℝ) else 0))]) ((hpFib_prob R).1 y))
        _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hpFib_prob R).2, one_mul]
    calc
      ∑ R, pRaw R * ∑ i, ∑ y, pFib R y * permTestTheta P (pbuf (eRF.symm (R, y)) i)
          ≤ ∑ R, pRaw R * ∑ i, ((if S_mask R i then (1 : ℝ) else 0) +
              ∑ y, pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
                (if S_mask R i then (1 : ℝ) else 0)|) :=
            Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun i _ => hpt R i)) (hpRaw_prob.1 R))
      _ = _ := by
            simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  let gammaCorr : ℝ := ∑ x : Word P.M0 b.1, px x *
    ((∑ i : Fin b.1, shannonEntropy (pbuf x i)) -
      shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x))
  let gammaBuf : ℝ := ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestJp P (pbuf x i)
  have hlogN_nn : 0 ≤ log2 (P.N_buf : ℝ) := log2_nonneg (by exact_mod_cast hN_pos)
  have hbuf_def : (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
      ∑ x : Word P.M0 b.1, px x * shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x) ≤
      gammaCorr + 4 * gammaBuf + log2 (P.N_buf : ℝ) *
        (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
          ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0)) +
      log2 (P.N_buf : ℝ) *
        ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
          ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
            pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
              (if S_mask R i then (1 : ℝ) else 0)| := by
    have hconst : (b.1 : ℝ) * log2 (P.N_buf : ℝ) =
        ∑ x : Word P.M0 b.1, px x * ∑ _i : Fin b.1, log2 (P.N_buf : ℝ) := by
      simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hpx_prob.2,
        one_mul]
    have hlhs : (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
        ∑ x : Word P.M0 b.1, px x * shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x) =
        gammaCorr + ∑ x : Word P.M0 b.1, px x *
          ∑ i : Fin b.1, (log2 (P.N_buf : ℝ) - shannonEntropy (pbuf x i)) := by
      dsimp [gammaCorr]
      rw [hconst]
      simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
      ring
    have hsum_buf : ∑ x : Word P.M0 b.1, px x *
        ∑ i : Fin b.1, (log2 (P.N_buf : ℝ) - shannonEntropy (pbuf x i)) ≤
        4 * gammaBuf + log2 (P.N_buf : ℝ) *
          ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestTheta P (pbuf x i) := by
      calc
        ∑ x : Word P.M0 b.1, px x *
            ∑ i : Fin b.1, (log2 (P.N_buf : ℝ) - shannonEntropy (pbuf x i))
            ≤ ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1,
                (4 * permTestJp P (pbuf x i) + log2 (P.N_buf : ℝ) *
                    permTestTheta P (pbuf x i)) := by
              refine Finset.sum_le_sum (fun x _ => ?_)
              by_cases hx : px x = 0
              · simp [hx]
              · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hbuf_pt x i hx))
                  (hpx_prob.1 x)
        _ = 4 * gammaBuf + log2 (P.N_buf : ℝ) *
              ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestTheta P (pbuf x i) := by
              dsimp [gammaBuf]
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
              · rw [Finset.mul_sum]
    have hmul_tri := mul_le_mul_of_nonneg_left htheta_tri hlogN_nn
    linarith
  have heq62_main := heq62.2.2.2.2
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at heq62_main
  have hgc_gb := heq62.2.1 PUnit.unit
  have hgc_nn : 0 ≤ gammaCorr := hgc_gb.1
  have hgb_nn : 0 ≤ gammaBuf := hgc_gb.2
  have hraw_nn : 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw := by
    have h1 := heq62.2.2.1 PUnit.unit; simpa using h1
  have hslack_nn : 0 ≤ ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
      expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R)) :=
    Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R) (heq62.2.2.2.1 PUnit.unit R))
  have hdiff_nn : 0 ≤ ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
      ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
          (if S_mask R i then (1 : ℝ) else 0)| :=
    Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R)
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun y _ =>
        mul_nonneg ((hpFib_prob R).1 y) (abs_nonneg _)))))
  have hdiff_le4 : (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
      ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
          (if S_mask R i then (1 : ℝ) else 0)|) ≤ 4 * ((b.1 : ℝ) * s) := by
    have h1 : (1 / 4 : ℝ) * _ ≤ (b.1 : ℝ) * s := by
      have hterm : (∑ R, pRaw R * expectedStepSum ... ) ≥ 0 := hslack_nn
      dsimp only at heq62_main
      have hsplit_main : ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
          (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
            (permTestStepSlack P b.1 (S_mask R)) +
          (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
            pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
              (if S_mask R i then (1 : ℝ) else 0)|) =
          (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
            (permTestStepSlack P b.1 (S_mask R))) +
          (1 / 4 : ℝ) * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
            ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
              pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
                (if S_mask R i then (1 : ℝ) else 0)| := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      linarith
    linarith
  have hgb_le : gammaBuf ≤ (b.1 : ℝ) * s := by
    have h1 : gammaCorr + gammaBuf + ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) +
        (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
          (permTestStepSlack P b.1 (S_mask R))) ≤ (b.1 : ℝ) * s := by
      have hsplit_main : ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
          (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
            (permTestStepSlack P b.1 (S_mask R)) +
          (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
            pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
              (if S_mask R i then (1 : ℝ) else 0)|) =
          (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
            (permTestStepSlack P b.1 (S_mask R))) +
          (1 / 4 : ℝ) * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
            ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
              pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
                (if S_mask R i then (1 : ℝ) else 0)| := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      dsimp only at heq62_main
      linarith
    linarith
  have hcomb_1 : ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) +
      (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R))) +
      gammaCorr + 4 * gammaBuf ≤ 4 * ((b.1 : ℝ) * s) := by
    have hsplit_main : ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
          (permTestStepSlack P b.1 (S_mask R)) +
        (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
            (if S_mask R i then (1 : ℝ) else 0)|) =
        (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
          (permTestStepSlack P b.1 (S_mask R))) +
        (1 / 4 : ℝ) * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
          ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
            pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
              (if S_mask R i then (1 : ℝ) else 0)| := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    dsimp only at heq62_main
    linarith
  have hS_nn : 0 ≤ ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
      ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) :=
    Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R)
      (Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)))
  have hlogMN : log2 ((permTestToLossTable T D r0 rt).X : ℝ) =
      log2 (P.M0 : ℝ) + log2 (P.N_buf : ℝ) := by
    rw [hX_eq, Nat.cast_mul]
    exact log2_mul_pos (Nat.cast_pos.mpr hM0_pos) (Nat.cast_pos.mpr hN_pos)
  have htot_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
      ((b.1 : ℝ) * log2 (P.M0 : ℝ) - shannonEntropy px) +
      ((b.1 : ℝ) * log2 (P.N_buf : ℝ) -
        ∑ x : Word P.M0 b.1, px x * shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x)) := by
    rw [hs_eq, hlogMN, hH_μ]; ring
  have hdiff_bound_D1 : log2 (P.N_buf : ℝ) * (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
      ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
          (if S_mask R i then (1 : ℝ) else 0)|) ≤
      D1 * (4 * ((b.1 : ℝ) * s)) := by
    calc
      log2 (P.N_buf : ℝ) * _ ≤ log2 (P.N_buf : ℝ) * (4 * ((b.1 : ℝ) * s)) :=
        mul_le_mul_of_nonneg_left hdiff_le4 hlogN_nn
      _ ≤ D1 * (4 * ((b.1 : ℝ) * s)) :=
        mul_le_mul_of_nonneg_right hD1_bnd.2.2.1 (by positivity)
  have hD1_sum_coeff : ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ) + log2 (P.N_buf : ℝ)) *
      (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0)) ≤
      D1 * (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0)) :=
    mul_le_mul_of_nonneg_right hD1_bnd.2.2.2.1 hS_nn
  have hbs_le : (b.1 : ℝ) * s ≤ (b.1 : ℝ) * u :=
    mul_le_mul_of_nonneg_left hsu1 hb_pos.le
  have hD1_posR : 0 < D1 := by exact_mod_cast hD1_bnd.1
  have hfinal_mul : (b.1 : ℝ) * ((rt : ℝ) - (5 + 4 * D1) * u) ≤
      D1 * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
    nlinarith [htot_eq, hmain_def, hbuf_def, hcomb_1, hdiff_bound_D1, hD1_sum_coeff, hbs_le,
      mul_le_mul_of_nonneg_right (show 0 ≤ D1 from hD1_posR.le) (by positivity : 0 ≤ (b.1 : ℝ) * s)]
  refine ⟨hs_nn, ?_⟩
  rw [div_le_iff₀ hD1_posR]
  linarith [mul_comm D1 (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
    ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0))]

noncomputable def rawSlotFlatEquiv (q b : ℕ) :
    Word (Fin 4 → Fin q) b ≃ (Fin (b * 4) → Fin q) where
  toFun R k := R ⟨k.1 / 4, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
    ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
  invFun v i s := v ⟨i.1 * 4 + s.1, by
    calc
      i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
      _ = (i.1 + 1) * 4 := by ring
      _ ≤ b * 4 := Nat.mul_le_mul_right _ i.2⟩
  left_inv R := by
    ext i s
    simp [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
      Nat.add_mul_mod_self_left, Nat.div_eq_of_lt s.2, Nat.mod_eq_of_lt s.2]
  right_inv v := by
    ext k
    have hk : k.1 / 4 * 4 + k.1 % 4 = k.1 := by
      have := Nat.div_add_mod k.1 4; omega
    simp [hk]

private lemma oneRole_raw_coupling_bound (P : CompilerParams) (b : ℕ+)
    (pRaw : Word (Fin 4 → Fin P.q) b.1 → ℝ) (hpRaw : IsProbDist pRaw) :
    let eFlat := rawSlotFlatEquiv P.q b.1
    let pFlat : (Fin (b.1 * 4) → Fin P.q) → ℝ := fun v => pRaw (eFlat.symm v)
    let uFlat : (Fin (b.1 * 4) → Fin P.q) → ℝ := fun _ =>
      1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)
    let γFlat := buildStepCoupling (b.1 * 4) (fun _ => Fin P.q)
      (fun _ => ⟨0, lt_of_lt_of_le (by norm_num) P.q_ge_32⟩) pFlat uFlat
      (maxStepOp (fun _ : Fin (b.1 * 4) => Fin P.q))
    let γRaw : Word (Fin 4 → Fin P.q) b.1 × Word (Fin 4 → Fin P.q) b.1 → ℝ := fun RR' =>
      γFlat (eFlat RR'.1, eFlat RR'.2)
    IsProbDist γRaw ∧
    margLeft γRaw = pRaw ∧
    (∀ R' : Word (Fin 4 → Fin P.q) b.1,
      margRight γRaw R' = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)) ∧
    ∑ RR' : Word (Fin 4 → Fin P.q) b.1 × Word (Fin 4 → Fin P.q) b.1,
      γRaw RR' * ∑ i : Fin b.1, (if RR'.1 i ≠ RR'.2 i then (1 : ℝ) else 0) ≤
      Real.sqrt (2 * (b.1 : ℝ) * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw)) := by
  intro eFlat pFlat uFlat γFlat γRaw
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  let q0 : Fin P.q := ⟨0, hq_pos⟩
  have hpFlat : IsProbDist pFlat := ⟨fun _ => hpRaw.1 _,
    (Fintype.sum_equiv eFlat.symm _ _ (fun _ => rfl)).trans hpRaw.2⟩
  have huFlat_eq : uFlat = fun v : Fin (b.1 * 4) → Fin P.q =>
      ∏ _k : Fin (b.1 * 4), (1 / (P.q : ℝ)) := by
    ext v
    dsimp [uFlat]
    rw [Finset.prod_const, Finset.card_fin, one_div_pow, Nat.cast_pow]
  have huFlat_prob : IsProbDist uFlat := by
    rw [huFlat_eq]
    exact prod_pi_isProbDist (fun _ => Fin P.q) (fun _ _ => 1 / (P.q : ℝ))
      (fun _ => ⟨fun _ => by positivity, by
        simp [(Nat.cast_pos.mpr hq_pos).ne']⟩)
  have hγFlat := buildStepCoupling_prop (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
    pFlat uFlat hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
    (fun k p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) k p0 q0 hp0 hq0)
  have heProd : (Word (Fin 4 → Fin P.q) b.1 × Word (Fin 4 → Fin P.q) b.1) ≃
      ((Fin (b.1 * 4) → Fin P.q) × (Fin (b.1 * 4) → Fin P.q)) := Equiv.prodCongr eFlat eFlat
  have hγRaw_prob : IsProbDist γRaw := ⟨fun _ => hγFlat.1.1 _,
    (Fintype.sum_equiv heProd _ _ (fun _ => rfl)).trans hγFlat.1.2⟩
  have hml : margLeft γRaw = pRaw := by
    ext R
    unfold margLeft
    have hsum : ∑ R', γRaw (R, R') = ∑ v', γFlat (eFlat R, v') :=
      Fintype.sum_equiv eFlat _ _ (fun _ => rfl)
    rw [hsum]
    have h1 := congrFun hγFlat.2.1 (eFlat R)
    dsimp [margLeft, pFlat] at h1
    rw [Equiv.symm_apply_apply] at h1
    exact h1
  have hmr : ∀ R' : Word (Fin 4 → Fin P.q) b.1,
      margRight γRaw R' = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ) := by
    intro R'
    unfold margRight
    have hsum : ∑ R, γRaw (R, R') = ∑ v, γFlat (v, eFlat R') :=
      Fintype.sum_equiv eFlat _ _ (fun _ => rfl)
    rw [hsum]
    have h1 := congrFun hγFlat.2.2.1 (eFlat R')
    exact h1
  refine ⟨hγRaw_prob, hml, hmr, ?_⟩
  have hslot_le : ∀ R R' : Word (Fin 4 → Fin P.q) b.1,
      (∑ i : Fin b.1, (if R i ≠ R' i then (1 : ℝ) else 0)) ≤
      ∑ k : Fin (b.1 * 4), (if eFlat R k ≠ eFlat R' k then (1 : ℝ) else 0) := by
    intro R R'
    have hsub : ∀ i : Fin b.1, (if R i ≠ R' i then (1 : ℝ) else 0) ≤
        ∑ s : Fin 4, (if R i s ≠ R' i s then (1 : ℝ) else 0) := by
      intro i
      by_cases hi : R i = R' i
      · simp [hi]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      · have hex : ∃ s : Fin 4, R i s ≠ R' i s := by
          by_contra hall
          exact hi (funext (fun s => by by_contra hne; exact hall ⟨s, hne⟩))
        obtain ⟨s0, hs0⟩ := hex
        simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]
        have hterm : (1 : ℝ) = if R i s0 ≠ R' i s0 then (1 : ℝ) else 0 := by simp [hs0]
        rw [hterm]
        exact Finset.single_le_sum (fun s _ => by split_ifs <;> norm_num) (Finset.mem_univ s0)
    have hsum4 : (∑ k : Fin (b.1 * 4), (if eFlat R k ≠ eFlat R' k then (1 : ℝ) else 0)) =
        ∑ i : Fin b.1, ∑ s : Fin 4, (if R i s ≠ R' i s then (1 : ℝ) else 0) := by
      let e4 : Fin b.1 × Fin 4 ≃ Fin (b.1 * 4) :=
        { toFun := fun ⟨i, s⟩ => ⟨i.1 * 4 + s.1, by
            calc
              i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
              _ = (i.1 + 1) * 4 := by ring
              _ ≤ b.1 * 4 := Nat.mul_le_mul_right _ i.2⟩
          invFun := fun k => (⟨k.1 / 4, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩,
            ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩)
          left_inv := fun ⟨i, s⟩ => by
            ext
            · simp [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
                Nat.div_eq_of_lt s.2]
            · simp [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
          right_inv := fun k => by ext; simp [Nat.div_add_mod] }
      rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun s _ => ?_))
      have hk1 : eFlat R (e4 (i, s)) = R i s := by
        dsimp [eFlat, rawSlotFlatEquiv, e4]
        have h1 : (⟨(i.1 * 4 + s.1) / 4, by
            exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (e4 (i, s)).2)⟩ : Fin b.1) = i := by
          ext; simp [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
            Nat.div_eq_of_lt s.2]
        have h2 : (⟨(i.1 * 4 + s.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = s := by
          ext; simp [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        rw [h1, h2]
      have hk2 : eFlat R' (e4 (i, s)) = R' i s := by
        dsimp [eFlat, rawSlotFlatEquiv, e4]
        have h1 : (⟨(i.1 * 4 + s.1) / 4, by
            exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (e4 (i, s)).2)⟩ : Fin b.1) = i := by
          ext; simp [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
            Nat.div_eq_of_lt s.2]
        have h2 : (⟨(i.1 * 4 + s.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = s := by
          ext; simp [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        rw [h1, h2]
      rw [hk1, hk2]
    rw [hsum4]
    exact Finset.sum_le_sum (fun i _ => hsub i)
  have hsum_le_flat : (∑ RR' : Word (Fin 4 → Fin P.q) b.1 × Word (Fin 4 → Fin P.q) b.1,
      γRaw RR' * ∑ i : Fin b.1, (if RR'.1 i ≠ RR'.2 i then (1 : ℝ) else 0)) ≤
      ∑ vv' : (Fin (b.1 * 4) → Fin P.q) × (Fin (b.1 * 4) → Fin P.q),
        γFlat vv' * ∑ k : Fin (b.1 * 4), (if vv'.1 k ≠ vv'.2 k then (1 : ℝ) else 0) := by
    calc
      ∑ RR', γRaw RR' * ∑ i : Fin b.1, (if RR'.1 i ≠ RR'.2 i then (1 : ℝ) else 0)
          ≤ ∑ RR', γRaw RR' *
              ∑ k : Fin (b.1 * 4), (if eFlat RR'.1 k ≠ eFlat RR'.2 k then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun RR' _ => mul_le_mul_of_nonneg_left (hslot_le _ _)
              (hγRaw_prob.1 RR'))
      _ = ∑ vv', γFlat vv' * ∑ k : Fin (b.1 * 4), (if vv'.1 k ≠ vv'.2 k then (1 : ℝ) else 0) :=
            Fintype.sum_equiv heProd _ _ (fun _ => rfl)
  have hpair := expectedStepSum_pair_eval (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
    pFlat uFlat hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
    (fun k p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) k p0 q0 hp0 hq0)
    (fun _ ab => if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
  dsimp only at hpair
  have htv_step : expectedStepSum (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
      (maxStepOp (fun _ => Fin P.q)) (fun _ _ _ κ => ∑ ab, κ ab *
        (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)) =
      expectedStepSum (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
        (maxStepOp (fun _ => Fin P.q)) (fun _ p0 q0 _ => tvDist p0 q0) := by
    refine expectedStepSum_mono (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat hpFlat
      huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
      (fun k p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) k p0 q0 hp0 hq0) _ _ ?_
    intro k p0 q0 hp0 hq0
    have hsp := (maxStepOp_spec (fun _ => Fin P.q) k p0 q0 hp0 hq0).2.2.2.2
    have heq : (∑ ab : Fin P.q × Fin P.q, maxStepOp (fun _ => Fin P.q) k p0 q0 ab *
        (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)) =
        ∑ ab : Fin P.q × Fin P.q, if ab.1 ≠ ab.2 then
          maxStepOp (fun _ => Fin P.q) k p0 q0 ab else 0 := by
      refine Finset.sum_congr rfl (fun ab _ => by split_ifs <;> ring)
    rw [heq, hsp]
  let u_marg : Fin (b.1 * 4) → Fin P.q → ℝ := fun _ _ => 1 / (P.q : ℝ)
  have hu_marg_prob : ∀ k, IsProbDist (u_marg k) := fun _ =>
    ⟨fun _ => by positivity, by simp [(Nat.cast_pos.mpr hq_pos).ne']⟩
  have htv_rc := expectedStepSum_right_const_prod (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
    pFlat u_marg hpFlat hu_marg_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
    (fun k p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) k p0 q0 hp0 hq0)
    (fun _ p0 q0 _ => tvDist p0 q0)
  have huFlat_prod : (fun y : Fin (b.1 * 4) → Fin P.q => ∏ k : Fin (b.1 * 4), u_marg k (y k)) =
      uFlat := huFlat_eq.symm
  rw [huFlat_prod] at htv_rc
  let stepTV : Fin (b.1 * 4) → ℝ := fun k =>
    expectedStepSum (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
      (maxStepOp (fun _ => Fin P.q)) (fun j p0 _ _ => if j = k then tvDist p0 (u_marg k) else 0)
  let stepKL : Fin (b.1 * 4) → ℝ := fun k =>
    expectedStepSum (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
      (maxStepOp (fun _ => Fin P.q)) (fun j p0 _ _ => if j = k then klDiv p0 (u_marg k) else 0)
  have htv_split : expectedStepSum (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
      (maxStepOp (fun _ => Fin P.q)) (fun k p0 _ _ => tvDist p0 (u_marg k)) ≤
      ∑ k : Fin (b.1 * 4), Real.sqrt ((1 / 2 : ℝ) * stepKL k) := by
    have hpt_step : ∀ k : Fin (b.1 * 4), ∀ (j : Fin (b.1 * 4)) (p0 q0 : Fin P.q → ℝ),
        IsProbDist p0 → IsProbDist q0 →
        (if j = k then tvDist p0 (u_marg j) else 0) ≤
        if j = k then Real.sqrt ((1 / 2 : ℝ) * klDiv p0 (u_marg j)) else 0 := by
      intro k j p0 q0 hp0 _
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte]
        have hpk := klDiv_ge_two_sq_tv hp0 (hu_marg_prob k)
          (fun _ _ => one_div_pos.mpr (Nat.cast_pos.mpr hq_pos))
        have hsq : (tvDist p0 (u_marg k)) ^ 2 ≤ (1 / 2 : ℝ) * klDiv p0 (u_marg k) := by linarith
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (tvDist_nonneg _ _)] at hrt
      · simp [hj]
    -- Use `expectedStepSum_left_only` / `buildStepCoupling` expectation to apply Jensen on stepKL
    have h_step_sq : ∀ k : Fin (b.1 * 4),
        (expectedStepSum (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
          (maxStepOp (fun _ => Fin P.q)) (fun j p0 _ _ => if j =
              k then tvDist p0 (u_marg k) else 0)) ^ 2 ≤
        (1 / 2 : ℝ) * stepKL k := by
      intro k
      let f_tv : Fin (b.1 * 4) → (Fin P.q → ℝ) → ℝ := fun j p0 =>
        if j = k then tvDist p0 (u_marg k) else 0
      let f_kl : Fin (b.1 * 4) → (Fin P.q → ℝ) → ℝ := fun j p0 =>
        if j = k then klDiv p0 (u_marg k) else 0
      have hL1 := expectedStepSum_stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
        hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0) f_tv
      have hL2 := expectedStepSum_stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
        hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0) f_kl
      dsimp only [f_tv, f_kl] at hL1 hL2
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hL1 hL2
      rw [← hL1]
      have hcs := finset_cauchy_schwarz
        (fun xy : (Fin (b.1 * 4) → Fin P.q) × (Fin (b.1 * 4) → Fin P.q) =>
          Real.sqrt (γFlat xy))
        (fun xy : (Fin (b.1 * 4) → Fin P.q) × (Fin (b.1 * 4) → Fin P.q) =>
          Real.sqrt (γFlat xy) * tvDist (stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
            pFlat k xy.1) (u_marg k))
      have hrew_l : (∑ xy : (Fin (b.1 * 4) → Fin P.q) × (Fin (b.1 * 4) → Fin P.q),
          Real.sqrt (γFlat xy) * (Real.sqrt (γFlat xy) *
            tvDist (stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat k xy.1)
              (u_marg k))) =
          ∑ xy, γFlat xy * tvDist (stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
            pFlat k xy.1) (u_marg k) := by
        refine Finset.sum_congr rfl (fun xy _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hγFlat.1.1 xy)])
      have hrew_1 : (∑ xy : (Fin (b.1 * 4) → Fin P.q) × (Fin (b.1 * 4) → Fin P.q),
          (Real.sqrt (γFlat xy)) ^ 2) = 1 := by
        simp_rw [Real.sq_sqrt (hγFlat.1.1 _)]
        exact hγFlat.1.2
      have hrew_2 : (∑ xy : (Fin (b.1 * 4) → Fin P.q) × (Fin (b.1 * 4) → Fin P.q),
          (Real.sqrt (γFlat xy) * tvDist (stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
            pFlat k xy.1) (u_marg k)) ^ 2) ≤ (1 / 2 : ℝ) * stepKL k := by
        calc
          ∑ xy, (Real.sqrt (γFlat xy) * tvDist (stepCondAt (b.1 * 4) (fun _ => Fin P.q)
              (fun _ => q0) pFlat k xy.1) (u_marg k)) ^ 2
              = ∑ xy, γFlat xy * (tvDist (stepCondAt (b.1 * 4) (fun _ => Fin P.q)
                  (fun _ => q0) pFlat k xy.1) (u_marg k)) ^ 2 := by
                refine Finset.sum_congr rfl (fun xy _ => by
                  rw [mul_pow, Real.sq_sqrt (hγFlat.1.1 xy)])
          _ ≤ ∑ xy, γFlat xy * ((1 / 2 : ℝ) * klDiv (stepCondAt (b.1 * 4) (fun _ => Fin P.q)
                (fun _ => q0) pFlat k xy.1) (u_marg k)) := by
              refine Finset.sum_le_sum (fun xy _ => mul_le_mul_of_nonneg_left ?_ (hγFlat.1.1 xy))
              have hp0 := stepCondAt_isProbDist (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
                pFlat hpFlat k xy.1
              have hpk := klDiv_ge_two_sq_tv hp0 (hu_marg_prob k)
                (fun _ _ => one_div_pos.mpr (Nat.cast_pos.mpr hq_pos))
              linarith
          _ = (1 / 2 : ℝ) * stepKL k := by
              rw [← Finset.mul_sum, ← hL2]
      rw [hrew_l, hrew_1, one_mul] at hcs
      exact le_trans hcs hrew_2
    have hsum_tv_eq : expectedStepSum (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
        (maxStepOp (fun _ => Fin P.q)) (fun k p0 _ _ => tvDist p0 (u_marg k)) =
        ∑ k : Fin (b.1 * 4), stepTV k := by
      have hL1 := expectedStepSum_stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
        hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        (fun k p0 => tvDist p0 (u_marg k))
      rw [← hL1]
      have hsum_swap : (∑ xy, γFlat xy * ∑ k : Fin (b.1 * 4),
          tvDist (stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat k xy.1)
            (u_marg k)) =
          ∑ k : Fin (b.1 * 4), ∑ xy, γFlat xy *
            tvDist (stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat k xy.1)
              (u_marg k) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hsum_swap]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hLk := expectedStepSum_stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
        hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        (fun j p0 => if j = k then tvDist p0 (u_marg k) else 0)
      dsimp only at hLk
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hLk
      exact hLk
    rw [hsum_tv_eq]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hsqrt := Real.sqrt_le_sqrt (h_step_sq k)
    have hTV_nn : 0 ≤ stepTV k := by
      have hLk := expectedStepSum_stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
        hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        (fun j p0 => if j = k then tvDist p0 (u_marg k) else 0)
      dsimp only at hLk
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hLk
      rw [← hLk]
      exact Finset.sum_nonneg (fun xy _ => mul_nonneg (hγFlat.1.1 xy) (tvDist_nonneg _ _))
    rwa [Real.sqrt_sq hTV_nn] at hsqrt
  have hsum_kl : ∑ k : Fin (b.1 * 4), stepKL k =
      (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw := by
    have hkl_unif := expectedStepSum_kl_unif (fun _ : Fin (b.1 * 4) => Fin P.q) (fun _ => q0)
      pFlat hpFlat zero_le_one (maxStepOp (fun _ => Fin P.q))
      (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
    dsimp only at hkl_unif
    have hcard_q : (Fintype.card (Fin P.q) : ℝ) = (P.q : ℝ) := by simp
    have hu_eq2 : (fun y : Fin (b.1 * 4) → Fin P.q => ∏ k : Fin (b.1 * 4),
        (fun _ _ => 1 / (Fintype.card (Fin P.q) : ℝ)) k (y k)) = uFlat := by
      simp_rw [hcard_q]; exact huFlat_eq.symm
    rw [hu_eq2] at hkl_unif
    have hsum_kl_eq : ∑ k : Fin (b.1 * 4), stepKL k =
        expectedStepSum (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
          (maxStepOp (fun _ => Fin P.q)) (fun k p0 _ _ => klDiv p0 (u_marg k)) := by
      have hL := expectedStepSum_stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
        hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        (fun k p0 => klDiv p0 (u_marg k))
      rw [← hL]
      have hswap : (∑ xy, γFlat xy * ∑ k : Fin (b.1 * 4),
          klDiv (stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat k xy.1)
            (u_marg k)) =
          ∑ k : Fin (b.1 * 4), ∑ xy, γFlat xy *
            klDiv (stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat k xy.1)
              (u_marg k) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [← hswap]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hLk := expectedStepSum_stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
        hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        (fun j p0 => if j = k then klDiv p0 (u_marg k) else 0)
      dsimp only at hLk
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hLk
      exact hLk
    have hkl_val : klDiv pFlat uFlat = (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw := by
      have hH_inv : shannonEntropy pFlat = shannonEntropy pRaw :=
        shannonEntropy_equiv_invariant eFlat.symm pRaw
      unfold klDiv shannonEntropy uFlat
      have hqpow_pos : (0 : ℝ) < ((P.q ^ (b.1 * 4) : ℕ) : ℝ) := by positivity
      have hlog_pow : log2 ((P.q ^ (b.1 * 4) : ℕ) : ℝ) = (b.1 : ℝ) * 4 * (P.kPow : ℝ) := by
        unfold CompilerParams.q
        rw [← pow_mul, log2_two_pow]
        push_cast; ring
      have hpt : ∀ v : Fin (b.1 * 4) → Fin P.q,
          (if pFlat v = 0 then (0 : ℝ) else pFlat v * log2 (pFlat v / (1 / ((P.q ^ (b.1 *
              4) : ℕ) : ℝ)))) =
          (if pFlat v = 0 then 0 else pFlat v * log2 (pFlat v)) +
            pFlat v * ((b.1 : ℝ) * 4 * (P.kPow : ℝ)) := by
        intro v
        by_cases hv : pFlat v = 0
        · simp [hv]
        · simp only [hv, ↓reduceIte]
          have hv_pos : 0 < pFlat v := lt_of_le_of_ne (hpFlat.1 v) (Ne.symm hv)
          rw [div_div_eq_mul_div, div_one, log2_mul_pos hv_pos hqpow_pos, hlog_pow]
          ring
      rw [Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_add_distrib, ← Finset.sum_mul,
        hpFlat.2, one_mul]
      have hneg : (∑ v : Fin (b.1 * 4) → Fin P.q,
          if pFlat v = 0 then (0 : ℝ) else pFlat v * log2 (pFlat v)) = -shannonEntropy pFlat := by
        unfold shannonEntropy
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
      rw [hneg, hH_inv]; ring
    rw [hsum_kl_eq]
    have hmu_eq : (fun k p0 (_q0 : Fin P.q → ℝ) (_κ : Fin P.q × Fin P.q →
        ℝ) => klDiv p0 (u_marg k)) =
        (fun k p0 _ _ => klDiv p0 ((fun _ _ => 1 / (Fintype.card (Fin P.q) : ℝ)) k)) := by
      funext k p0 _ _
      simp [u_marg]
    rw [hmu_eq, hkl_unif, hkl_val]
  have hcs_sum : (∑ k : Fin (b.1 * 4), Real.sqrt ((1 / 2 : ℝ) * stepKL k)) ^ 2 ≤
      2 * (b.1 : ℝ) * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) := by
    have hkl_nn : ∀ k : Fin (b.1 * 4), 0 ≤ stepKL k := by
      intro k
      have hLk := expectedStepSum_stepCondAt (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat
        hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        (fun j p0 => if j = k then klDiv p0 (u_marg k) else 0)
      dsimp only at hLk
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hLk
      rw [← hLk]
      exact Finset.sum_nonneg (fun xy _ => mul_nonneg (hγFlat.1.1 xy) (klDiv_nonneg
        (stepCondAt_isProbDist (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat hpFlat k xy.1)
        (hu_marg_prob k) (fun _ _ => one_div_pos.mpr (Nat.cast_pos.mpr hq_pos))))
    have hcs := finset_cauchy_schwarz (fun _ : Fin (b.1 * 4) => (1 : ℝ))
      (fun k : Fin (b.1 * 4) => Real.sqrt ((1 / 2 : ℝ) * stepKL k))
    have h1 : (∑ _k : Fin (b.1 * 4), (1 : ℝ) ^ 2) = 4 * (b.1 : ℝ) := by
      simp [Nat.cast_mul]; ring
    have h2 : (∑ k : Fin (b.1 * 4), (Real.sqrt ((1 / 2 : ℝ) * stepKL k)) ^ 2) =
        (1 / 2 : ℝ) * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) := by
      have hsq : ∀ k, (Real.sqrt ((1 / 2 : ℝ) * stepKL k)) ^ 2 = (1 / 2 : ℝ) * stepKL k :=
        fun k => Real.sq_sqrt (mul_nonneg (by norm_num) (hkl_nn k))
      rw [Finset.sum_congr rfl (fun k _ => hsq k), ← Finset.mul_sum, hsum_kl]
    simp_rw [one_mul] at hcs
    rw [h1, h2] at hcs
    linarith
  have hsqrt_le := Real.sqrt_le_sqrt hcs_sum
  have hsum_nn : 0 ≤ ∑ k : Fin (b.1 * 4), Real.sqrt ((1 / 2 : ℝ) * stepKL k) :=
    Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  rw [Real.sqrt_sq hsum_nn] at hsqrt_le
  exact le_trans hsum_le_flat (le_trans (by rw [hpair, htv_step, htv_rc]; exact htv_split) hsqrt_le)

private lemma low_corr_binary_var_bound {Ω : Type*} [Fintype Ω]
    {γ : Ω × Ω → ℝ} (hγ : IsProbDist γ) {p : Ω → ℝ}
    (hml : margLeft γ = p) (hmr : margRight γ = p)
    (θ : Ω → ℝ) (hθ01 : ∀ x, θ x = 0 ∨ θ x = 1)
    (hcorr : |probCov γ θ θ| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p θ * probVar p θ)) :
    let eθ := probExp p θ
    (1 / 2 : ℝ) * (eθ * (1 - eθ)) ≤ ∑ xy : Ω × Ω, γ xy * |θ xy.1 - θ xy.2| := by
  intro eθ
  have hp : IsProbDist p := hml ▸ margLeft_isProbDist hγ
  have hvar_eq : probVar p θ = eθ * (1 - eθ) := by
    have hsq : ∀ x : Ω, θ x ^ 2 = θ x := fun x => by
      rcases hθ01 x with h | h <;> simp [h]
    have hvar := probVar_eq_exp_sq_sub_sq hp.2 θ 0
    have he0 : probExp p (fun x => θ x - 0) = eθ := by unfold probExp eθ; simp
    have hsq_sum : ∑ x : Ω, p x * (θ x - 0) ^ 2 = eθ := by simp_rw [sub_zero, hsq]; rfl
    rw [hvar, he0, hsq_sum]; ring
  have hsqrt_var : Real.sqrt (probVar p θ * probVar p θ) = probVar p θ :=
    Real.sqrt_mul_self (probVar_nonneg hp.1 θ)
  rw [hsqrt_var] at hcorr
  have hdiff_sq : ∑ xy : Ω × Ω, γ xy * |θ xy.1 - θ xy.2| =
      2 * probVar p θ - 2 * probCov γ θ θ := by
    have hpt1 : ∀ xy : Ω × Ω, γ xy * |θ xy.1 - θ xy.2| =
        γ xy * (θ xy.1 - θ xy.2) ^ 2 := fun xy => by
      rcases hθ01 xy.1 with h1 | h1 <;> rcases hθ01 xy.2 with h2 | h2 <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun xy _ => hpt1 xy)]
    have hcov_eq := probCov_eq_exp_prod_sub hγ.2 θ θ eθ eθ
    have hvf_eq : probVar p θ = ∑ xy : Ω × Ω, γ xy * (θ xy.1 - eθ) ^ 2 := by
      rw [Fintype.sum_prod_type]
      unfold probVar
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hmx : ∑ y : Ω, γ (x, y) = p x := by rw [← hml]; rfl
      rw [← Finset.sum_mul, hmx]; rfl
    have hvg_eq : probVar p θ = ∑ xy : Ω × Ω, γ xy * (θ xy.2 - eθ) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      unfold probVar
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hmy : ∑ x : Ω, γ (x, y) = p y := by rw [← hmr]; rfl
      rw [← Finset.sum_mul, hmy]; rfl
    have he1 : probExp (margLeft γ) (fun x => θ x - eθ) = 0 := by
      rw [hml]; unfold probExp
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, mul_one]
      change eθ - eθ = 0; ring
    have he2 : probExp (margRight γ) (fun y => θ y - eθ) = 0 := by
      rw [hmr]; unfold probExp
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, mul_one]
      change eθ - eθ = 0; ring
    rw [he1, mul_zero, sub_zero] at hcov_eq
    have hsq_pt : ∀ xy : Ω × Ω, γ xy * (θ xy.1 - θ xy.2) ^ 2 =
        γ xy * (θ xy.1 - eθ) ^ 2 + γ xy * (θ xy.2 - eθ) ^ 2 -
          2 * (γ xy * ((θ xy.1 - eθ) * (θ xy.2 - eθ))) := fun xy => by ring
    rw [Finset.sum_congr rfl (fun xy _ => hsq_pt xy), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← hvf_eq, ← hvg_eq, ← hcov_eq]
    ring
  have hcov_le : probCov γ θ θ ≤ (3 / 4 : ℝ) * probVar p θ := (abs_le.mp hcorr).2
  linarith [hvar_eq]

private lemma expectedStepSum_both_stepCondAt :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
      {ρ : ℝ} (hρ : 0 ≤ ρ)
      (op : ∀ (i : Fin N) (p0 q0 : α i → ℝ), (α i × α i → ℝ))
      (hop : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := op i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (f : ∀ k : Fin N, (α k → ℝ) → (α k → ℝ) → ℝ),
      let γ := buildStepCoupling N α inhab p q op
      (∑ xy : (∀ i, α i) × (∀ i, α i),
        γ xy * ∑ k : Fin N, f k (stepCondAt N α inhab p k xy.1) (stepCondAt N α inhab q k xy.2)) =
      expectedStepSum N α inhab p q op (fun k p0 q0 _ => f k p0 q0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, f => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, op, hop, f => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x => ∑ a : α (Fin.last n), p (e (a, x))
      let q_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q (e (b, x'))
      let p_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x a =>
        if p_init x = 0 then (if a = inhab (Fin.last n) then 1 else 0) else p (e (a, x)) / p_init x
      let q_step : (∀ i : Fin n, α i.castSucc) → α (Fin.last n) → ℝ := fun x' b =>
        if q_init x' = 0 then (if b = inhab (Fin.last n) then 1 else 0) else q (e (b, x')) /
            q_init x'
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      have hp_s : ∀ x, IsProbDist (p_step x) := fun x => by
        by_cases hx : p_init x = 0
        · simp only [p_step, hx, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => by dsimp [p_step]; simp only [hx, ↓reduceIte]; exact div_nonneg
              (hp.1 _) (hp_init.1 x), ?_⟩
          dsimp [p_step]; simp only [hx, ↓reduceIte, ← finset_sum_div]; exact div_self hx
      have hq_s : ∀ x', IsProbDist (q_step x') := fun x' => by
        by_cases hx' : q_init x' = 0
        · simp only [q_step, hx', ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun b => by dsimp [q_step]; simp only [hx', ↓reduceIte]; exact div_nonneg
              (hq.1 _) (hq_init.1 x'), ?_⟩
          dsimp [q_step]; simp only [hx', ↓reduceIte, ← finset_sum_div]; exact div_self hx'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init (fun i => op i.castSucc)
      let γ := buildStepCoupling (n + 1) α inhab p q op
      let eProd : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
          (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
          ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
      have hcond_eq_cast_p : ∀ (a : α (Fin.last n)) (x : ∀ i : Fin n, α i.castSucc) (j : Fin n),
          stepCondAt (n + 1) α inhab p j.castSucc (e (a, x)) =
          stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x := by
        intro a x j; dsimp [stepCondAt]; simp only [Fin.lastCases_castSucc]
        congr 1; ext i; simp [e]
      have hcond_eq_cast_q : ∀ (b : α (Fin.last n)) (x' : ∀ i : Fin n, α i.castSucc) (j : Fin n),
          stepCondAt (n + 1) α inhab q j.castSucc (e (b, x')) =
          stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j x' := by
        intro b x' j; dsimp [stepCondAt]; simp only [Fin.lastCases_castSucc]
        congr 1; ext i; simp [e]
      have hcond_eq_last_p : ∀ (a : α (Fin.last n)) (x : ∀ i : Fin n, α i.castSucc),
          stepCondAt (n + 1) α inhab p (Fin.last n) (e (a, x)) = p_step x := by
        intro a x; ext a'; dsimp [stepCondAt, p_step]; simp only [Fin.lastCases_last]
        have hinit_eq : (fun i : Fin n => e (a, x) i.castSucc) = x := by ext i; simp [e]
        rw [hinit_eq]
      have hcond_eq_last_q : ∀ (b : α (Fin.last n)) (x' : ∀ i : Fin n, α i.castSucc),
          stepCondAt (n + 1) α inhab q (Fin.last n) (e (b, x')) = q_step x' := by
        intro b x'; ext b'; dsimp [stepCondAt, q_step]; simp only [Fin.lastCases_last]
        have hinit_eq : (fun i : Fin n => e (b, x') i.castSucc) = x' := by ext i; simp [e]
        rw [hinit_eq]
      rw [← Fintype.sum_equiv eProd _ _ (fun _ => rfl)]
      have hpt : ∀ abxy : (α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
            (α (Fin.last n) × (∀ i : Fin n, α i.castSucc)),
          γ (eProd abxy) * ∑ k : Fin (n + 1), f k
            (stepCondAt (n + 1) α inhab p k (eProd abxy).1)
            (stepCondAt (n + 1) α inhab q k (eProd abxy).2) =
          γ_init (abxy.1.2, abxy.2.2) *
            op (Fin.last n) (p_step abxy.1.2) (q_step abxy.2.2) (abxy.1.1, abxy.2.1) *
            ((∑ j : Fin n, f j.castSucc
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j abxy.1.2)
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j abxy.2.2))
                  +
             f (Fin.last n) (p_step abxy.1.2) (q_step abxy.2.2)) := by
        intro ⟨⟨a, x⟩, ⟨b, x'⟩⟩
        have hγ_val : γ (eProd ((a, x), (b, x'))) =
            γ_init (x, x') * op (Fin.last n) (p_step x) (q_step x') (a, b) := by
          dsimp [γ, eProd, buildStepCoupling]; rw [Equiv.symm_apply_apply]; rfl
        rw [hγ_val, Fin.sum_univ_castSucc]
        have he1 : (eProd ((a, x), (b, x'))).1 = e (a, x) := rfl
        have he2 : (eProd ((a, x), (b, x'))).2 = e (b, x') := rfl
        rw [he1, he2, hcond_eq_last_p a x, hcond_eq_last_q b x']
        congr 2
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hcond_eq_cast_p a x j, hcond_eq_cast_q b x' j]
      simp_rw [hpt]
      rw [Fintype.sum_prod_type]
      have hsum_ab : ∀ x x' : ∀ i : Fin n, α i.castSucc,
          (∑ b : α (Fin.last n), ∑ a : α (Fin.last n),
            γ_init (x, x') * op (Fin.last n) (p_step x) (q_step x') (a, b) *
            ((∑ j : Fin n, f j.castSucc
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j x')) +
             f (Fin.last n) (p_step x) (q_step x'))) =
          γ_init (x, x') *
            ((∑ j : Fin n, f j.castSucc
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j x')) +
             f (Fin.last n) (p_step x) (q_step x')) := by
        intro x x'
        have hk := (hop (Fin.last n) (p_step x) (q_step x') (hp_s x) (hq_s x')).1.2
        have htot : (∑ b : α (Fin.last n), ∑ a : α (Fin.last n),
            op (Fin.last n) (p_step x) (q_step x') (a, b)) = 1 := by
          rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hk
        have hfactor : ∀ (a : α (Fin.last n)) (b : α (Fin.last n)),
            γ_init (x, x') * op (Fin.last n) (p_step x) (q_step x') (a, b) *
              ((∑ j : Fin n, f j.castSucc
                (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)
                (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j x')) +
               f (Fin.last n) (p_step x) (q_step x')) =
            op (Fin.last n) (p_step x) (q_step x') (a, b) * (γ_init (x, x') *
              ((∑ j : Fin n, f j.castSucc
                (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)
                (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j x')) +
               f (Fin.last n) (p_step x) (q_step x'))) := fun _ _ => by ring
        simp_rw [hfactor, ← Finset.sum_mul, htot, one_mul]
      have hreorder : (∑ p1 : α (Fin.last n) × (∀ i : Fin n, α i.castSucc),
          ∑ p2 : α (Fin.last n) × (∀ i : Fin n, α i.castSucc),
            γ_init (p1.2, p2.2) *
              op (Fin.last n) (p_step p1.2) (q_step p2.2) (p1.1, p2.1) *
              ((∑ j : Fin n, f j.castSucc
                (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j p1.2)
                (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j p2.2)) +
               f (Fin.last n) (p_step p1.2) (q_step p2.2))) =
          ∑ x : ∀ i : Fin n, α i.castSucc, ∑ x' : ∀ i : Fin n, α i.castSucc,
            ∑ b : α (Fin.last n), ∑ a : α (Fin.last n),
              γ_init (x, x') * op (Fin.last n) (p_step x) (q_step x') (a, b) *
              ((∑ j : Fin n, f j.castSucc
                (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)
                (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j x')) +
               f (Fin.last n) (p_step x) (q_step x')) := by
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.sum_comm]
      rw [hreorder]
      simp_rw [hsum_ab, mul_add, Finset.sum_add_distrib, ← Fintype.sum_prod_type]
      dsimp only [expectedStepSum]
      rw [← expectedStepSum_both_stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => op i.castSucc) (fun i => hop i.castSucc)
        (fun i => f i.castSucc)]
      rfl

noncomputable def stepDetCenter (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (pFibR : (∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) → ℝ)
    (k : Fin (b * (P.lSig + 1))) : Fin P.q := by
  classical
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  exact if hs : k.1 % (P.lSig + 1) < P.lSig then
    let e := stepAlphaEquivSig P b hs
    let freq : Fin P.q → ℝ := fun c =>
      ∑ y : ∀ k' : Fin (b * (P.lSig + 1)), stepAlpha P b k',
        pFibR y * if (3 / 4 : ℝ) ≤ stepCondAt (b * (P.lSig + 1)) (stepAlpha P b)
          (stepAlphaInhab P b) pFibR k y (e.symm c) then 1 else 0
    (Finset.exists_max_image (Finset.univ : Finset (Fin P.q)) freq
      (fin_univ_nonempty hq_pos)).choose
  else ⟨0, hq_pos⟩

private lemma stepCondAt_mode_collapse (P : CompilerParams) (b : ℕ+) (mask : Fin b.1 → Bool)
    (pFibR : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ) (hp : IsProbDist pFibR)
    (k : Fin (b.1 * (P.lSig + 1)))
    (hm : mask ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩ = true)
    (hs : k.1 % (P.lSig + 1) < P.lSig) :
    let e := stepAlphaEquivSig P b.1 hs
    let cStar := stepDetCenter P b.1 mask pFibR k
    let γ := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      pFibR pFibR (permTestStepOp P b.1 mask)
    1 - (∑ y : ∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j,
      pFibR y * if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) pFibR k y (e.symm cStar) then 1 else 0) ≤
      4 * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        pFibR pFibR (permTestStepOp P b.1 mask) (fun j p0 q0 κ =>
          if j = k then permTestStepSlack P b.1 mask j p0 q0 κ else 0) := by
  classical
  intro e cStar γ
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hop : ∀ (j : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 j → ℝ),
      IsProbDist p0 → IsProbDist q0 →
      let κ := permTestStepOp P b.1 mask j p0 q0
      IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
      (∀ f g : stepAlpha P b.1 j → ℝ,
        |probCov κ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p0 f * probVar q0 g)) :=
    fun j p0 q0 hp0 hq0 => permTestStepOp_prop P b.1 mask j p0 q0 hp0 hq0
  have hγ_prop := buildStepCoupling_prop (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
    (stepAlphaInhab P b.1) pFibR pFibR hp hp (by norm_num) (permTestStepOp P b.1 mask) hop
  let θ_c : Fin P.q → (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) → ℝ := fun c y =>
    if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) pFibR k y (e.symm c) then 1 else 0
  let q_c : Fin P.q → ℝ := fun c => probExp pFibR (θ_c c)
  have hθ_sum_le1 : ∀ y, ∑ c : Fin P.q, θ_c c y ≤ 1 := by
    intro y
    have hp0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) pFibR hp k y
    by_cases hex : ∃ c0 : Fin P.q, θ_c c0 y = 1
    · obtain ⟨c0, hc0⟩ := hex
      have hc0_ge : 3 / 4 ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) pFibR k y (e.symm c0) := by
        dsimp [θ_c] at hc0; split_ifs at hc0 with h <;> [exact h; norm_num at hc0]
      have hother : ∀ c : Fin P.q, c ≠ c0 → θ_c c y = 0 := by
        intro c hne
        have hsum_pair : stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k y (e.symm c0) +
            stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
              (stepAlphaInhab P b.1) pFibR k y (e.symm c) ≤ 1 := by
          have hne_symm : e.symm c ≠ e.symm c0 := e.symm.injective.ne hne
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (e.symm c0))]
          have hle := Finset.single_le_sum (fun x _ => hp0.1 x)
            (Finset.mem_erase.mpr ⟨hne_symm, Finset.mem_univ _⟩)
          linarith [hp0.2]
        have hlt : ¬ (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k y (e.symm c) := by linarith
        dsimp [θ_c]; simp [hlt]
      rw [Finset.sum_eq_single c0]
      · linarith
      · intro c _ hne; exact hother c hne
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    · have hall0 : ∀ c : Fin P.q, θ_c c y = 0 := fun c => by
        dsimp [θ_c]; split_ifs with h
        · exfalso; exact hex ⟨c, by dsimp [θ_c]; simp [h]⟩
        · rfl
      simp [hall0]
  have hq_sum_le1 : ∑ c : Fin P.q, q_c c ≤ 1 := by
    dsimp [q_c, probExp]
    rw [Finset.sum_comm]
    calc
      ∑ y, ∑ c, pFibR y * θ_c c y = ∑ y, pFibR y * ∑ c, θ_c c y :=
        Finset.sum_congr rfl (fun y _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ y, pFibR y * 1 := Finset.sum_le_sum (fun y _ =>
        mul_le_mul_of_nonneg_left (hθ_sum_le1 y) (hp.1 y))
      _ = 1 := by simp [hp.2]
  have hq_nn : ∀ c, 0 ≤ q_c c := fun c =>
    Finset.sum_nonneg (fun y _ => mul_nonneg (hp.1 y) (by dsimp [θ_c]; split_ifs <;> norm_num))
  let exc_fn : (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) → ℝ := fun y =>
    1 - ∑ c : Fin P.q, θ_c c y
  let exc : ℝ := 1 - ∑ c : Fin P.q, q_c c
  have hexc_eq : ∑ y, pFibR y * exc_fn y = exc := by
    dsimp [exc_fn, exc, q_c, probExp]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hp.2, Finset.mul_sum]
    congr 1; exact Finset.sum_comm
  have hexc_nn : 0 ≤ exc := sub_nonneg.mpr hq_sum_le1
  have hexc_le1 : exc ≤ 1 := by linarith [Finset.sum_nonneg (fun c _ => hq_nn c)]
  have hlow_c : ∀ c : Fin P.q,
      (1 / 2 : ℝ) * (q_c c * (1 - q_c c)) ≤ ∑ yy', γ yy' * |θ_c c yy'.1 - θ_c c yy'.2| := by
    intro c
    have hcorr := history_coupling_corr_bound (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (by norm_num) γ hγ_prop.2.2.2 (θ_c c) (θ_c c)
    rw [hγ_prop.2.1, hγ_prop.2.2.1] at hcorr
    exact low_corr_binary_var_bound hγ_prop.1 hγ_prop.2.1 hγ_prop.2.2.1 (θ_c c)
      (fun y => by dsimp [θ_c]; split_ifs <;> simp) hcorr
  have hpt_pair : ∀ y₁ y₂ : ∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j,
      (∑ c : Fin P.q, |θ_c c y₁ - θ_c c y₂|) + exc_fn y₁ + exc_fn y₂ ≤
      2 * (if ¬ ∃ c : Fin P.q,
        (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) pFibR k y₁ (e.symm c) ∧
        (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) pFibR k y₂ (e.symm c) then (1 : ℝ) else 0) := by
    intro y₁ y₂
    have hex1_nn : 0 ≤ exc_fn y₁ := sub_nonneg.mpr (hθ_sum_le1 y₁)
    have hex2_nn : 0 ≤ exc_fn y₂ := sub_nonneg.mpr (hθ_sum_le1 y₂)
    by_cases hcommon : ∃ c0 : Fin P.q,
        (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) pFibR k y₁ (e.symm c0) ∧
        (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) pFibR k y₂ (e.symm c0)
    · obtain ⟨c0, hc1, hc2⟩ := hcommon
      simp only [hcommon, not_true_eq_false, ↓reduceIte, mul_zero]
      have hagree : ∀ c : Fin P.q, θ_c c y₁ = θ_c c y₂ := fun c => by
        by_cases hc : c = c0
        · subst hc; dsimp [θ_c]; simp [hc1, hc2]
        · have h1_zero : θ_c c y₁ = 0 := by
            have hle1 : ∑ c' : Fin P.q, θ_c c' y₁ ≤ 1 := hθ_sum_le1 y₁
            have hc0_1 : θ_c c0 y₁ = 1 := by dsimp [θ_c]; simp [hc1]
            have hpair_le : θ_c c0 y₁ + θ_c c y₁ ≤ 1 := by
              rw [← Finset.add_sum_erase Finset.univ (fun c' => θ_c c' y₁) (Finset.mem_univ c0)]
                at hle1
              have hle_c := Finset.single_le_sum (fun c' _ => by dsimp [θ_c]; split_ifs <;>
                  norm_num)
                (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩)
              linarith
            dsimp [θ_c] at hpair_le ⊢; split_ifs at hpair_le ⊢ <;> linarith
          have h2_zero : θ_c c y₂ = 0 := by
            have hle2 : ∑ c' : Fin P.q, θ_c c' y₂ ≤ 1 := hθ_sum_le1 y₂
            have hc0_2 : θ_c c0 y₂ = 1 := by dsimp [θ_c]; simp [hc2]
            have hpair_le : θ_c c0 y₂ + θ_c c y₂ ≤ 1 := by
              rw [← Finset.add_sum_erase Finset.univ (fun c' => θ_c c' y₂) (Finset.mem_univ c0)]
                at hle2
              have hle_c := Finset.single_le_sum (fun c' _ => by dsimp [θ_c]; split_ifs <;>
                  norm_num)
                (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩)
              linarith
            dsimp [θ_c] at hpair_le ⊢; split_ifs at hpair_le ⊢ <;> linarith
          rw [h1_zero, h2_zero]
      have hsum1 : ∑ c : Fin P.q, θ_c c y₁ = 1 := by
        have hle := hθ_sum_le1 y₁
        have hc0_1 : θ_c c0 y₁ = 1 := by dsimp [θ_c]; simp [hc1]
        have hge : 1 ≤ ∑ c : Fin P.q, θ_c c y₁ :=
          hc0_1 ▸ Finset.single_le_sum (fun c' _ => by dsimp [θ_c]; split_ifs <;> norm_num)
            (Finset.mem_univ c0)
        linarith
      have hsum2 : ∑ c : Fin P.q, θ_c c y₂ = 1 := by
        rw [← Finset.sum_congr rfl (fun c _ => hagree c)]
        exact hsum1
      have hdiff0 : ∑ c : Fin P.q, |θ_c c y₁ - θ_c c y₂| = 0 :=
        Finset.sum_eq_zero (fun c _ => by rw [hagree c, sub_self, abs_zero])
      dsimp [exc_fn]
      linarith
    · simp only [hcommon, not_false_eq_true, ↓reduceIte, mul_one]
      have habs_le : ∀ c : Fin P.q, |θ_c c y₁ - θ_c c y₂| ≤ θ_c c y₁ + θ_c c y₂ := fun c => by
        dsimp [θ_c]; split_ifs <;> norm_num
      have hsum_abs : ∑ c : Fin P.q, |θ_c c y₁ - θ_c c y₂| ≤
          (∑ c : Fin P.q, θ_c c y₁) + ∑ c : Fin P.q, θ_c c y₂ := by
        calc
          ∑ c, |θ_c c y₁ - θ_c c y₂| ≤ ∑ c, (θ_c c y₁ + θ_c c y₂) :=
            Finset.sum_le_sum (fun c _ => habs_le c)
          _ = _ := Finset.sum_add_distrib
      dsimp [exc_fn]
      linarith
  have hslack_ev : (∑ yy', γ yy' * if ¬ ∃ c : Fin P.q,
      (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) pFibR k yy'.1 (e.symm c) ∧
      (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) pFibR k yy'.2 (e.symm c) then (1 : ℝ) else 0) ≤
      expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        pFibR pFibR (permTestStepOp P b.1 mask) (fun j p0 q0 κ =>
          if j = k then permTestStepSlack P b.1 mask j p0 q0 κ else 0) := by
    let F_ind : ∀ j : Fin (b.1 * (P.lSig + 1)), (stepAlpha P b.1 j → ℝ) →
        (stepAlpha P b.1 j → ℝ) → ℝ := fun j p0 q0 =>
      if hj : j = k then
        if ¬ ∃ c : Fin P.q, (3 / 4 : ℝ) ≤ p0 ((stepAlphaEquivSig P b.1 (hj ▸ hs)).symm c) ∧
            (3 / 4 : ℝ) ≤ q0 ((stepAlphaEquivSig P b.1 (hj ▸ hs)).symm c) then (1 : ℝ) else 0
      else 0
    have hL := expectedStepSum_both_stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) pFibR pFibR hp hp (by norm_num) (permTestStepOp P b.1 mask) hop F_ind
    have hsum_F_eq : ∀ yy', (∑ j : Fin (b.1 * (P.lSig + 1)),
        F_ind j (stepCondAt _ _ _ pFibR j yy'.1) (stepCondAt _ _ _ pFibR j yy'.2)) =
        if ¬ ∃ c : Fin P.q,
          (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k yy'.1 (e.symm c) ∧
          (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k yy'.2 (e.symm c) then (1 : ℝ) else 0 := by
      intro yy'
      rw [Finset.sum_eq_single k]
      · dsimp [F_ind]; simp only [↓reduceDIte]; rfl
      · intro j _ hj; dsimp [F_ind]; simp [hj]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    simp_rw [hsum_F_eq] at hL
    rw [hL]
    refine expectedStepSum_mono (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      pFibR pFibR hp hp (by norm_num) (permTestStepOp P b.1 mask) hop _ _ ?_
    intro j p0 q0 hp0 hq0
    by_cases hj : j = k
    · subst hj
      have hsl := (permTestStepSlack_lower_props P b.1 mask j p0 q0 hp0 hq0).2.1 hm hs
      dsimp [F_ind]
      simp only [↓reduceDIte]
      split_ifs with hno
      · exact hsl.2 hno
      · exact (permTestStepSlack_lower_props P b.1 mask j p0 q0 hp0 hq0).1
    · dsimp [F_ind]; simp [hj]
  have hsum_ineq : (1 / 2 : ℝ) * ∑ c : Fin P.q, q_c c * (1 - q_c c) + 2 * exc ≤
      2 * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        pFibR pFibR (permTestStepOp P b.1 mask) (fun j p0 q0 κ =>
          if j = k then permTestStepSlack P b.1 mask j p0 q0 κ else 0) := by
    have hL1 : (1 / 2 : ℝ) * ∑ c : Fin P.q, q_c c * (1 - q_c c) + 2 * exc ≤
        ∑ yy', γ yy' * ((∑ c : Fin P.q, |θ_c c yy'.1 - θ_c c yy'.2|) + exc_fn yy'.1 +
            exc_fn yy'.2) := by
      have h1 : (1 / 2 : ℝ) * ∑ c : Fin P.q, q_c c * (1 - q_c c) ≤
          ∑ yy', γ yy' * ∑ c : Fin P.q, |θ_c c yy'.1 - θ_c c yy'.2| := by
        rw [Finset.mul_sum]
        calc
          ∑ c : Fin P.q, (1 / 2 : ℝ) * (q_c c * (1 - q_c c))
              ≤ ∑ c : Fin P.q, ∑ yy', γ yy' * |θ_c c yy'.1 - θ_c c yy'.2| :=
                Finset.sum_le_sum (fun c _ => hlow_c c)
          _ = ∑ yy', ∑ c : Fin P.q, γ yy' * |θ_c c yy'.1 - θ_c c yy'.2| := Finset.sum_comm
          _ = ∑ yy', γ yy' * ∑ c : Fin P.q, |θ_c c yy'.1 - θ_c c yy'.2| :=
                Finset.sum_congr rfl (fun yy' _ => (Finset.mul_sum _ _ _).symm)
      have he1 : ∑ yy', γ yy' * exc_fn yy'.1 = exc := by
        rw [Fintype.sum_prod_type]
        have hpt : ∀ y₁, (∑ y₂, γ (y₁, y₂) * exc_fn y₁) = pFibR y₁ * exc_fn y₁ := fun y₁ => by
          rw [← Finset.sum_mul]
          have hm1 : ∑ y₂, γ (y₁, y₂) = pFibR y₁ := by rw [← hγ_prop.2.1]; rfl
          rw [hm1]
        simp_rw [hpt, hexc_eq]
      have he2 : ∑ yy', γ yy' * exc_fn yy'.2 = exc := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hpt : ∀ y₂, (∑ y₁, γ (y₁, y₂) * exc_fn y₂) = pFibR y₂ * exc_fn y₂ := fun y₂ => by
          rw [← Finset.sum_mul]
          have hm2 : ∑ y₁, γ (y₁, y₂) = pFibR y₂ := by rw [← hγ_prop.2.2.1]; rfl
          rw [hm2]
        simp_rw [hpt, hexc_eq]
      simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    have hL2 : (∑ yy', γ yy' * ((∑ c : Fin P.q, |θ_c c yy'.1 - θ_c c yy'.2|) +
        exc_fn yy'.1 + exc_fn yy'.2)) ≤
        2 * ∑ yy', γ yy' * if ¬ ∃ c : Fin P.q,
          (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k yy'.1 (e.symm c) ∧
          (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k yy'.2 (e.symm c) then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun yy' _ => ?_)
      linarith [mul_le_mul_of_nonneg_left (hpt_pair yy'.1 yy'.2) (hγ_prop.1.1 yy')]
    linarith
  have hcStar_max : ∀ c : Fin P.q, q_c c ≤ q_c cStar := by
    intro c
    have hspec := (Finset.exists_max_image (Finset.univ : Finset (Fin P.q)) q_c
      (fin_univ_nonempty hq_pos)).choose_spec.2 c (Finset.mem_univ c)
    have hceq : cStar = (Finset.exists_max_image (Finset.univ : Finset (Fin P.q)) q_c
        (fin_univ_nonempty hq_pos)).choose := by
      dsimp [cStar, stepDetCenter]
      simp only [hs, ↓reduceDIte]
      rfl
    rw [hceq]; exact hspec
  have hqStar_bnd : 0 ≤ q_c cStar ∧ q_c cStar ≤ 1 := by
    refine ⟨hq_nn cStar,
        le_trans (Finset.single_le_sum (fun c _ => hq_nn c) (Finset.mem_univ cStar))
      hq_sum_le1⟩
  have hvar_sum_ge : (1 - exc) * (1 - q_c cStar) ≤ ∑ c : Fin P.q, q_c c * (1 - q_c c) := by
    have hsq_le : ∑ c : Fin P.q, q_c c ^ 2 ≤ q_c cStar * ∑ c : Fin P.q, q_c c := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun c _ => ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hcStar_max c) (hq_nn c)
    have hsplit : ∑ c : Fin P.q, q_c c * (1 - q_c c) =
        (∑ c : Fin P.q, q_c c) - ∑ c : Fin P.q, q_c c ^ 2 := by
      simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib]
    have hQ : (∑ c : Fin P.q, q_c c) = 1 - exc := by dsimp [exc]; ring
    rw [hsplit, hQ]
    nlinarith
  have h1m_le : 1 - q_c cStar ≤ (1 - exc) * (1 - q_c cStar) + 4 * exc := by
    have hex_ge0 : 0 ≤ exc * (3 + q_c cStar) := mul_nonneg hexc_nn (by linarith [hqStar_bnd.1])
    linarith
  change 1 - q_c cStar ≤ _
  linarith

noncomputable def idealFibStepMarg (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (pFibR : (∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) → ℝ)
    (k : Fin (b * (P.lSig + 1))) : stepAlpha P b k → ℝ :=
  let i : Fin b := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
  let s := k.1 % (P.lSig + 1)
  if mask i then
    if hs : s < P.lSig then
      let e := stepAlphaEquivSig P b hs
      let cStar := stepDetCenter P b mask pFibR k
      fun a => gibbsSigCenterProb P ⟨s, hs⟩ cStar (e a)
    else
      fun _ => 1 / (P.T_tag : ℝ)
  else
    fun _ => 1 / (Fintype.card (stepAlpha P b k) : ℝ)

private lemma idealFibStepMarg_isProbDist (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (pFibR : (∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) → ℝ)
    (k : Fin (b * (P.lSig + 1))) :
    IsProbDist (idealFibStepMarg P b mask pFibR k) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hT_pos : 0 < P.T_tag := P.T_tag_pos
  dsimp [idealFibStepMarg]
  split_ifs with hm hs
  · let e := stepAlphaEquivSig P b hs
    let cStar := stepDetCenter P b mask pFibR k
    have hp := (gibbsSigCenterProb_prop P ⟨k.1 % (P.lSig + 1), hs⟩ cStar
      (p' := fun _ => 1 / (P.q : ℝ))
      ⟨fun _ => by positivity, by simp [(Nat.cast_pos.mpr hq_pos).ne']⟩).1
    refine ⟨fun a => hp.1 (e a), ?_⟩
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2
  · have hcard : Fintype.card (stepAlpha P b k) = P.T_tag := by
      exact Fintype.card_congr (stepAlphaEquivTag P b hs)
    refine ⟨fun _ => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_fin, hcard, nsmul_eq_mul, mul_one_div,
      div_self (Nat.cast_pos.mpr hT_pos).ne']
  · have hne : Nonempty (stepAlpha P b k) := ⟨stepAlphaInhab P b k⟩
    have hc_pos : (0 : ℝ) < (Fintype.card (stepAlpha P b k) : ℝ) :=
      Nat.cast_pos.mpr (@Fintype.card_pos _ _ hne)
    refine ⟨fun _ => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div, div_self hc_pos.ne']

private lemma idealFibStepMarg_pos (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (pFibR : (∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) → ℝ)
    (k : Fin (b * (P.lSig + 1))) (a : stepAlpha P b k) :
    0 < idealFibStepMarg P b mask pFibR k a := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hT_pos : 0 < P.T_tag := P.T_tag_pos
  dsimp [idealFibStepMarg]
  split_ifs with hm hs
  · exact (gibbsSigCenterProb_prop P ⟨k.1 % (P.lSig + 1), hs⟩ _
      (p' := fun _ => 1 / (P.q : ℝ))
      ⟨fun _ => by positivity, by simp [(Nat.cast_pos.mpr hq_pos).ne']⟩).2.1 _
  · exact one_div_pos.mpr (Nat.cast_pos.mpr hT_pos)
  · have hne : Nonempty (stepAlpha P b k) := ⟨stepAlphaInhab P b k⟩
    exact one_div_pos.mpr (Nat.cast_pos.mpr (@Fintype.card_pos _ _ hne))

private lemma oneRole_fib_coupling_and_H_bound (P : CompilerParams) (b : ℕ+)
    (pRaw : Word (Fin 4 → Fin P.q) b.1 → ℝ) (hpRaw : IsProbDist pRaw)
    (pFib : Word (Fin 4 → Fin P.q) b.1 →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (hpFib : ∀ R, IsProbDist (pFib R))
    (S_mask : Word (Fin 4 → Fin P.q) b.1 → Fin b.1 → Bool)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hsl_bound : (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
      expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R))) ≤ (b.1 : ℝ) * u ^ 2) :
    let pIdealFib : Word (Fin 4 → Fin P.q) b.1 →
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ := fun R y =>
      ∏ k : Fin (b.1 * (P.lSig + 1)), idealFibStepMarg P b.1 (S_mask R) (pFib R) k (y k)
    let γFib : Word (Fin 4 → Fin P.q) b.1 →
        ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
         (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ) := fun R =>
      buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pIdealFib R) (maxStepOp (stepAlpha P b.1))
    (∀ R, IsProbDist (pIdealFib R) ∧ IsProbDist (γFib R) ∧
      margLeft (γFib R) = pFib R ∧ margRight (γFib R) = pIdealFib R) ∧
    (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
      ∑ yy' : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
        γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
          (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u ∧
    ((b.1 : ℝ) * 4 * (P.kPow : ℝ) +
      ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * shannonEntropy (pFib R)) ≤
      (b.1 : ℝ) * log2 (P.M0 : ℝ) -
        permTestRa P * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
          ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
        (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u := by
  intro pIdealFib γFib
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hT_pos : 0 < P.T_tag := P.T_tag_pos
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hpIdeal_prob : ∀ R, IsProbDist (pIdealFib R) := fun R =>
    prod_pi_isProbDist (stepAlpha P b.1) (idealFibStepMarg P b.1 (S_mask R) (pFib R))
      (fun k => idealFibStepMarg_isProbDist P b.1 (S_mask R) (pFib R) k)
  have hγFib_prop : ∀ R, IsProbDist (γFib R) ∧ margLeft (γFib R) = pFib R ∧
      margRight (γFib R) = pIdealFib R ∧
      IsStepBoundedCorrCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) 1 (γFib R) := fun R =>
    buildStepCoupling_prop (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pIdealFib R) (hpFib R) (hpIdeal_prob R) zero_le_one (maxStepOp (stepAlpha P b.1))
      (fun k p0 q0 hp0 hq0 => maxStepOp_valid (stepAlpha P b.1) k p0 q0 hp0 hq0)
  refine ⟨fun R => ⟨hpIdeal_prob R, (hγFib_prop R).1, (hγFib_prop R).2.1,
    (hγFib_prop R).2.2.1⟩, ?_⟩
  let opSlack : ∀ R, (k : Fin (b.1 * (P.lSig + 1))) →
      (stepAlpha P b.1 k → ℝ) → (stepAlpha P b.1 k → ℝ) →
      (stepAlpha P b.1 k × stepAlpha P b.1 k → ℝ) := fun R =>
    permTestStepOp P b.1 (S_mask R)
  have hopSlack : ∀ R (k : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 k → ℝ),
      IsProbDist p0 → IsProbDist q0 →
      let κ := opSlack R k p0 q0
      IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
      (∀ f g : stepAlpha P b.1 k → ℝ,
        |probCov κ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p0 f * probVar q0 g)) :=
    fun R k p0 q0 hp0 hq0 => permTestStepOp_prop P b.1 (S_mask R) k p0 q0 hp0 hq0
  -- Per-step slack expectation under `γ_perm R`
  let stepSlack : Word (Fin 4 → Fin P.q) b.1 → Fin (b.1 * (P.lSig + 1)) → ℝ := fun R k =>
    expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R) (fun j p0 q0 κ =>
        if j = k then permTestStepSlack P b.1 (S_mask R) j p0 q0 κ else 0)
  have hstepSlack_nn : ∀ R k, 0 ≤ stepSlack R k := fun R k => by
    dsimp [stepSlack]
    have h0 := expectedStepSum_const (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num)
      (opSlack R) (hopSlack R) (fun _ => (0 : ℝ))
    have hle := expectedStepSum_mono (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num)
      (opSlack R) (hopSlack R) (fun _ _ _ _ => (0 : ℝ))
      (fun j p0 q0 κ => if j = k then permTestStepSlack P b.1 (S_mask R) j p0 q0 κ else 0)
      (fun j p0 q0 hp0 hq0 => by
        by_cases hj : j = k
        · subst hj; simp only [↓reduceIte]
          exact (permTestStepSlack_lower_props P b.1 (S_mask R) j p0 q0 hp0 hq0).1
        · simp [hj])
    simpa using le_trans h0.symm.le hle
  have hstepSlack_sum : ∀ R, ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k =
      expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (opSlack R) (permTestStepSlack P b.1 (S_mask R)) := by
    intro R
    let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R)
    have hpair_all := expectedStepSum_pair_eval (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num)
      (opSlack R) (hopSlack R)
    -- Better: split `permTestStepSlack` using `expectedStepSum_both_stepCondAt`!
    have hcond_full := expectedStepSum_both_stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num)
      (opSlack R) (hopSlack R)
      (fun j p0 q0 => permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0))
    have hcond_k : ∀ k, stepSlack R k = ∑ yy', γp yy' *
        permTestStepSlack P b.1 (S_mask R) k (stepCondAt _ _ _ (pFib R) k yy'.1)
          (stepCondAt _ _ _ (pFib R) k yy'.2)
          (opSlack R k (stepCondAt _ _ _ (pFib R) k yy'.1)
            (stepCondAt _ _ _ (pFib R) k yy'.2)) := by
      intro k
      have hk := expectedStepSum_both_stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num)
        (opSlack R) (hopSlack R) (fun j p0 q0 =>
          if j = k then permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0) else 0)
      dsimp only at hk
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
      exact hk.symm
    simp_rw [hcond_k, ← Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap : (∑ yy', ∑ k : Fin (b.1 * (P.lSig + 1)), γp yy' *
        permTestStepSlack P b.1 (S_mask R) k (stepCondAt _ _ _ (pFib R) k yy'.1)
          (stepCondAt _ _ _ (pFib R) k yy'.2)
          (opSlack R k (stepCondAt _ _ _ (pFib R) k yy'.1)
            (stepCondAt _ _ _ (pFib R) k yy'.2))) =
        ∑ yy', γp yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
          permTestStepSlack P b.1 (S_mask R) k (stepCondAt _ _ _ (pFib R) k yy'.1)
            (stepCondAt _ _ _ (pFib R) k yy'.2)
            (opSlack R k (stepCondAt _ _ _ (pFib R) k yy'.1)
              (stepCondAt _ _ _ (pFib R) k yy'.2)) :=
      Finset.sum_congr rfl (fun yy' _ => (Finset.mul_sum _ _ _).symm)
    rw [Finset.sum_comm] at hswap
    -- wait, we already swapped once, just rewrite with Finset.mul_sum directly
    have hsum_all : (∑ k : Fin (b.1 * (P.lSig + 1)), ∑ yy', γp yy' *
        permTestStepSlack P b.1 (S_mask R) k (stepCondAt _ _ _ (pFib R) k yy'.1)
          (stepCondAt _ _ _ (pFib R) k yy'.2)
          (opSlack R k (stepCondAt _ _ _ (pFib R) k yy'.1)
            (stepCondAt _ _ _ (pFib R) k yy'.2))) =
        expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (opSlack R) (fun j p0 q0 _ =>
            permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0)) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact hcond_full
    have hop_eq : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (opSlack R) (fun j p0 q0 _ =>
          permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0)) =
        expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (opSlack R) (permTestStepSlack P b.1 (S_mask R)) := by
      refine expectedStepSum_mono (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R) _ _ ?_
      intro j p0 q0 _ _; exact le_rfl
    rw [← hop_eq]
    convert hsum_all using 2
    ext k yy'; rfl
  -- Now define per-step ordinary TV term, exceptional term, and mode change term
  let ordTerm : Word (Fin 4 → Fin P.q) b.1 → Fin (b.1 * (P.lSig + 1)) → ℝ := fun R k =>
    let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R)
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
    let s := k.1 % (P.lSig + 1)
    let cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
    ∑ yy', γp yy' *
      let p0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) k yy'.1
      let q0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) k yy'.2
      if hm : S_mask R i then
        if hs : s < P.lSig then
          let e := stepAlphaEquivSig P b.1 hs
          if 3 / 4 ≤ p0 (e.symm cStar) ∧ 3 / 4 ≤ q0 (e.symm cStar) then
            tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
          else 0
        else
          let e := stepAlphaEquivTag P b.1 hs
          if (∀ t, p0 (e.symm t) ≤ 1 / 4) ∧ (∀ t, q0 (e.symm t) ≤ 1 / 4) then
            tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
          else 0
      else tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
  let excTerm : Word (Fin 4 → Fin P.q) b.1 → Fin (b.1 * (P.lSig + 1)) → ℝ := fun R k =>
    let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R)
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
    let s := k.1 % (P.lSig + 1)
    ∑ yy', γp yy' *
      let p0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) k yy'.1
      let q0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) k yy'.2
      if hm : S_mask R i then
        if hs : s < P.lSig then
          let e := stepAlphaEquivSig P b.1 hs
          if ¬ ∃ c : Fin P.q, 3 / 4 ≤ p0 (e.symm c) ∧ 3 / 4 ≤ q0 (e.symm c) then 1 else 0
        else
          let e := stepAlphaEquivTag P b.1 hs
          if ¬ ((∀ t, p0 (e.symm t) ≤ 1 / 4) ∧ (∀ t, q0 (e.symm t) ≤ 1 / 4)) then 1 else 0
      else 0
  let modeTerm : Word (Fin 4 → Fin P.q) b.1 → Fin (b.1 * (P.lSig + 1)) → ℝ := fun R k =>
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
    let s := k.1 % (P.lSig + 1)
    if hm : S_mask R i then
      if hs : s < P.lSig then
        let e := stepAlphaEquivSig P b.1 hs
        let cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
        1 - ∑ y, pFib R y * if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib R) k y (e.symm cStar) then 1 else 0
      else 0
    else 0
  have hordSq_le : ∀ R k, 0 ≤ ordTerm R k ∧ (ordTerm R k) ^ 2 ≤ stepSlack R k := by
    intro R k
    let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R)
    have hγp := buildStepCoupling_prop (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
    let f_ord : _ → ℝ := fun yy' =>
      let p0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) k yy'.1
      let q0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) k yy'.2
      let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
      let s := k.1 % (P.lSig + 1)
      let cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
      if hm : S_mask R i then
        if hs : s < P.lSig then
          let e := stepAlphaEquivSig P b.1 hs
          if 3 / 4 ≤ p0 (e.symm cStar) ∧ 3 / 4 ≤ q0 (e.symm cStar) then
            tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
          else 0
        else
          let e := stepAlphaEquivTag P b.1 hs
          if (∀ t, p0 (e.symm t) ≤ 1 / 4) ∧ (∀ t, q0 (e.symm t) ≤ 1 / 4) then
            tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
          else 0
      else tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
    have hf_nn : ∀ yy', 0 ≤ f_ord yy' := fun yy' => by
      dsimp [f_ord]; split_ifs <;> first | exact tvDist_nonneg _ _ | exact le_rfl
    have hnn : 0 ≤ ordTerm R k := Finset.sum_nonneg (fun yy' _ => mul_nonneg (hγp.1.1 yy')
      (hf_nn yy'))
    refine ⟨hnn, ?_⟩
    have hpt_sq : ∀ yy', (f_ord yy') ^ 2 ≤
        permTestStepSlack P b.1 (S_mask R) k
          (stepCondAt _ _ _ (pFib R) k yy'.1) (stepCondAt _ _ _ (pFib R) k yy'.2)
          (opSlack R k (stepCondAt _ _ _ (pFib R) k yy'.1)
            (stepCondAt _ _ _ (pFib R) k yy'.2)) := by
      intro yy'
      set p0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) k yy'.1
      set q0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) k yy'.2
      have hp0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (hpFib R) k yy'.1
      have hq0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (hpFib R) k yy'.2
      have hsl := permTestStepSlack_lower_props P b.1 (S_mask R) k p0 q0 hp0 hq0
      let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
      dsimp only [f_ord]
      by_cases hm : S_mask R i = true
      · by_cases hs : k.1 % (P.lSig + 1) < P.lSig
        · simp only [hm, ↓reduceDIte, hs]
          set cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
          split_ifs with hcommon
          · have hkl := (hsl.2.1 hm hs).1 cStar hcommon
            have htv_eq : tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) =
                tvDist (fun x => p0 ((stepAlphaEquivSig P b.1 hs).symm x))
                  (gibbsSigCenterProb P ⟨k.1 % (P.lSig + 1), hs⟩ cStar) := by
              unfold tvDist idealFibStepMarg
              simp only [hm, ↓reduceIte, hs, ↓reduceDIte]
              congr 1
              exact Fintype.sum_equiv (stepAlphaEquivSig P b.1 hs).symm _ _ (fun _ => rfl)
            have hp0' : IsProbDist (fun x => p0 ((stepAlphaEquivSig P b.1 hs).symm x)) :=
              ⟨fun _ => hp0.1 _, (Fintype.sum_equiv (stepAlphaEquivSig P b.1 hs).symm _ _
                (fun _ => rfl)).trans hp0.2⟩
            have hg := gibbsSigCenterProb_prop P ⟨k.1 % (P.lSig + 1), hs⟩ cStar hp0'
            have hpk := klDiv_ge_two_sq_tv hp0' hg.1 (fun x _ => hg.2.1 x)
            rw [htv_eq]; linarith
          · norm_num; exact hsl.1
        · simp only [hm, ↓reduceDIte, hs]
          split_ifs with htag
          · have hkl := (hsl.2.2.1 hm hs).1 htag
            have htv_eq : tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) =
                tvDist (fun t => p0 ((stepAlphaEquivTag P b.1 hs).symm t))
                  (fun _ => 1 / (P.T_tag : ℝ)) := by
              unfold tvDist idealFibStepMarg
              simp only [hm, ↓reduceIte, hs, ↓reduceDIte]
              congr 1
              exact Fintype.sum_equiv (stepAlphaEquivTag P b.1 hs).symm _ _ (fun _ => rfl)
            have hp0' : IsProbDist (fun t => p0 ((stepAlphaEquivTag P b.1 hs).symm t)) :=
              ⟨fun _ => hp0.1 _, (Fintype.sum_equiv (stepAlphaEquivTag P b.1 hs).symm _ _
                (fun _ => rfl)).trans hp0.2⟩
            have hu' : IsProbDist (fun _ : Fin P.T_tag => 1 / (P.T_tag : ℝ)) :=
              ⟨fun _ => by positivity, by simp [(Nat.cast_pos.mpr hT_pos).ne']⟩
            have hpk := klDiv_ge_two_sq_tv hp0' hu'
              (fun _ _ => one_div_pos.mpr (Nat.cast_pos.mpr hT_pos))
            rw [htv_eq]; linarith
          · norm_num; exact hsl.1
      · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceDIte]
        have hkl_unif_eq : ∀ (β : Type*) [Fintype β] [Nonempty β] (p' : β →
            ℝ) (hp' : IsProbDist p'),
            klDiv p' (fun _ => 1 / (Fintype.card β : ℝ)) =
              log2 (Fintype.card β : ℝ) - shannonEntropy p' := by
          intro β _ hne p' hp'
          have hc_pos : (0 : ℝ) <
              (Fintype.card β : ℝ) := Nat.cast_pos.mpr (@Fintype.card_pos _ _ hne)
          unfold klDiv shannonEntropy
          have hpt : ∀ x : β, (if p' x = 0 then (0 : ℝ) else
              p' x * log2 (p' x / (1 / (Fintype.card β : ℝ)))) =
              (if p' x = 0 then 0 else p' x * log2 (p' x)) + p' x * log2 (Fintype.card β : ℝ) := by
            intro x; by_cases hx : p' x = 0
            · simp [hx]
            · simp only [hx, ↓reduceIte]
              have hx_pos : 0 < p' x := lt_of_le_of_ne (hp'.1 x) (Ne.symm hx)
              rw [div_div_eq_mul_div, div_one, log2_mul_pos hx_pos hc_pos]; ring
          rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.sum_mul,
            hp'.2, one_mul]; ring
        have hne : Nonempty (stepAlpha P b.1 k) := ⟨stepAlphaInhab P b.1 k⟩
        have hpk := klDiv_ge_two_sq_tv hp0 (idealFibStepMarg_isProbDist P b.1 (S_mask R) (pFib R) k)
          (fun x _ => idealFibStepMarg_pos P b.1 (S_mask R) (pFib R) k x)
        have hid_unif : idealFibStepMarg P b.1 (S_mask R) (pFib R) k =
            fun _ => 1 / (Fintype.card (stepAlpha P b.1 k) : ℝ) := by
          ext a; unfold idealFibStepMarg; simp [hmf]
        rw [hid_unif, hkl_unif_eq _ p0 hp0] at hpk
        by_cases hs : k.1 % (P.lSig + 1) < P.lSig
        · have hcard : (Fintype.card (stepAlpha P b.1 k) : ℝ) = (P.q : ℝ) := by
            rw [Fintype.card_congr (stepAlphaEquivSig P b.1 hs), Fintype.card_fin]
          have hlogq : log2 (P.q : ℝ) = (P.kPow : ℝ) := by
            unfold CompilerParams.q; exact log2_two_pow P.kPow
          rw [hcard, hlogq] at hpk
          linarith [(hsl.2.2.2 hmf).1 hs]
        · have hcard : (Fintype.card (stepAlpha P b.1 k) : ℝ) = (P.T_tag : ℝ) := by
            rw [Fintype.card_congr (stepAlphaEquivTag P b.1 hs), Fintype.card_fin]
          rw [hcard] at hpk
          linarith [(hsl.2.2.2 hmf).2 hs]
    have hcs := finset_cauchy_schwarz
      (fun yy' : (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) ×
        (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) => Real.sqrt (γp yy'))
      (fun yy' => Real.sqrt (γp yy') * f_ord yy')
    have hl : (∑ yy', Real.sqrt (γp yy') * (Real.sqrt (γp yy') * f_ord yy')) = ordTerm R k := by
      refine Finset.sum_congr rfl (fun yy' _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hγp.1.1 yy')]; rfl)
    have hr1 : (∑ yy', (Real.sqrt (γp yy')) ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt (hγp.1.1 _)]; exact hγp.1.2
    have hr2 : (∑ yy', (Real.sqrt (γp yy') * f_ord yy') ^ 2) ≤ stepSlack R k := by
      have hk_cond := expectedStepSum_both_stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R)
        (hopSlack R) (fun j p0 q0 => if j = k then permTestStepSlack P b.1 (S_mask R) j p0 q0
          (opSlack R j p0 q0) else 0)
      dsimp only at hk_cond
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk_cond
      have hstep_eq : stepSlack R k = expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib R) (pFib R) (opSlack R) (fun j p0 q0 _ =>
            if j = k then permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0) else 0) :=
        expectedStepSum_mono _ _ _ _ _ (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
          _ _ (fun _ _ _ _ _ => le_rfl)
      rw [hstep_eq, ← hk_cond]
      calc
        ∑ yy', (Real.sqrt (γp yy') * f_ord yy') ^ 2
            = ∑ yy', γp yy' * (f_ord yy') ^ 2 := Finset.sum_congr rfl (fun yy' _ => by
                rw [mul_pow, Real.sq_sqrt (hγp.1.1 yy')])
        _ ≤ ∑ yy', γp yy' * permTestStepSlack P b.1 (S_mask R) k
              (stepCondAt _ _ _ (pFib R) k yy'.1) (stepCondAt _ _ _ (pFib R) k yy'.2)
              (opSlack R k (stepCondAt _ _ _ (pFib R) k yy'.1)
                (stepCondAt _ _ _ (pFib R) k yy'.2)) :=
            Finset.sum_le_sum (fun yy' _ => mul_le_mul_of_nonneg_left (hpt_sq yy') (hγp.1.1 yy'))
    rw [hl, hr1, one_mul] at hcs
    exact le_trans hcs hr2
  have hexc_le : ∀ R k, 0 ≤ excTerm R k ∧ excTerm R k ≤ stepSlack R k := by
    intro R k
    let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R)
    have hγp := buildStepCoupling_prop (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
    refine ⟨Finset.sum_nonneg (fun yy' _ => mul_nonneg (hγp.1.1 yy')
      (by split_ifs <;> norm_num)), ?_⟩
    have hk_cond := expectedStepSum_both_stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R)
      (hopSlack R) (fun j p0 q0 => if j = k then permTestStepSlack P b.1 (S_mask R) j p0 q0
        (opSlack R j p0 q0) else 0)
    dsimp only at hk_cond
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk_cond
    have hstep_eq : stepSlack R k = expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (opSlack R) (fun j p0 q0 _ =>
          if j = k then permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0) else 0) :=
      expectedStepSum_mono _ _ _ _ _ (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
        _ _ (fun _ _ _ _ _ => le_rfl)
    rw [hstep_eq, ← hk_cond]
    refine Finset.sum_le_sum (fun yy' _ => mul_le_mul_of_nonneg_left ?_ (hγp.1.1 yy'))
    set p0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) k yy'.1
    set q0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) k yy'.2
    have hp0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (hpFib R) k yy'.1
    have hq0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (hpFib R) k yy'.2
    have hsl := permTestStepSlack_lower_props P b.1 (S_mask R) k p0 q0 hp0 hq0
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
    by_cases hm : S_mask R i = true
    · by_cases hs : k.1 % (P.lSig + 1) < P.lSig
      · simp only [hm, ↓reduceDIte, hs]
        split_ifs with hno
        · exact (hsl.2.1 hm hs).2 hno
        · exact hsl.1
      · simp only [hm, ↓reduceDIte, hs]
        split_ifs with hno
        · exact (hsl.2.2.1 hm hs).2 hno
        · exact hsl.1
    · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceDIte]
      exact hsl.1
  have hmode_le : ∀ R k, 0 ≤ modeTerm R k ∧ modeTerm R k ≤ 4 * stepSlack R k := by
    intro R k
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
    by_cases hm : S_mask R i = true
    · by_cases hs : k.1 % (P.lSig + 1) < P.lSig
      · have hmc := stepCondAt_mode_collapse P b (S_mask R) (pFib R) (hpFib R) k hm hs
        have hmt : modeTerm R k = 1 - ∑ y, pFib R y * if (3 / 4 : ℝ) ≤
            stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1) (pFib R) k y
              ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
            then 1 else 0 := by
          dsimp [modeTerm]; simp [hm, hs]
        have hnn : 0 ≤ modeTerm R k := by
          rw [hmt]
          have hle1 : ∑ y, pFib R y * (if (3 / 4 : ℝ) ≤ _ then (1 : ℝ) else 0) ≤ 1 := by
            calc
              _ ≤ ∑ y, pFib R y * 1 := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
                (by split_ifs <;> norm_num) ((hpFib R).1 y))
              _ = 1 := by simp [(hpFib R).2]
          linarith
        refine ⟨hnn, ?_⟩
        rw [hmt]
        exact hmc
      · have hmt : modeTerm R k = 0 := by dsimp [modeTerm]; simp [hm, hs]
        rw [hmt]; exact ⟨le_rfl, mul_nonneg (by norm_num) (hstepSlack_nn R k)⟩
    · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
      have hmt : modeTerm R k = 0 := by dsimp [modeTerm]; simp [hmf]
      rw [hmt]; exact ⟨le_rfl, mul_nonneg (by norm_num) (hstepSlack_nn R k)⟩
  -- Key pointwise bound for `tvDist p0 ideal` AND for `shannonEntropy p0`!
  have htv_pt_bound : ∀ R k,
      (∑ y : ∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j, pFib R y *
        tvDist (stepCondAt _ _ _ (pFib R) k y) (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)) ≤
      ordTerm R k + excTerm R k + modeTerm R k := by
    intro R k
    let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R)
    have hγp := buildStepCoupling_prop (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
    have hmarg1 : ∑ y, pFib R y *
        tvDist (stepCondAt _ _ _ (pFib R) k y) (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) =
        ∑ yy', γp yy' * tvDist (stepCondAt _ _ _ (pFib R) k yy'.1)
          (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun y₁ _ => ?_)
      have hm : ∑ y₂, γp (y₁, y₂) = pFib R y₁ := by rw [← hγp.2.1]; rfl
      rw [← Finset.sum_mul, hm]
    have hmode_marg : modeTerm R k = ∑ yy', γp yy' *
        let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
        let s := k.1 % (P.lSig + 1)
        if hm : S_mask R i then
          if hs : s < P.lSig then
            let e := stepAlphaEquivSig P b.1 hs
            let cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
            if (3 / 4 : ℝ) ≤ stepCondAt _ _ _ (pFib R) k yy'.1 (e.symm cStar) then 0 else 1
          else 0
        else 0 := by
      let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
      by_cases hm : S_mask R i = true
      · by_cases hs : k.1 % (P.lSig + 1) < P.lSig
        · dsimp [modeTerm]; simp only [hm, ↓reduceDIte, hs]
          rw [Fintype.sum_prod_type]
          have hsub : ∀ y₁, (∑ y₂, γp (y₁, y₂) *
              if (3 / 4 : ℝ) ≤ stepCondAt _ _ _ (pFib R) k y₁
                ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
              then (0 : ℝ) else 1) =
              pFib R y₁ * (1 - if (3 / 4 : ℝ) ≤ stepCondAt _ _ _ (pFib R) k y₁
                ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
                then 1 else 0) := by
            intro y₁
            have hm1 : ∑ y₂, γp (y₁, y₂) = pFib R y₁ := by rw [← hγp.2.1]; rfl
            rw [← Finset.sum_mul, hm1]
            split_ifs <;> ring
          simp_rw [hsub, mul_sub, mul_one, Finset.sum_sub_distrib, (hpFib R).2]
        · dsimp [modeTerm]; simp [hm, hs]
      · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
        dsimp [modeTerm]; simp [hmf]
    rw [hmarg1, hmode_marg]
    dsimp [ordTerm, excTerm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun yy' _ => ?_)
    have hγ_nn : 0 ≤ γp yy' := hγp.1.1 yy'
    have htv_le1 : tvDist (stepCondAt _ _ _ (pFib R) k yy'.1)
        (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) ≤ 1 := by
      have hp0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (hpFib R) k yy'.1
      have hq0 := idealFibStepMarg_isProbDist P b.1 (S_mask R) (pFib R) k
      have htri := tvDist_triangle (stepCondAt _ _ _ (pFib R) k yy'.1)
        (fun x => if x = stepAlphaInhab P b.1 k then 1 else 0)
        (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
      have h1 : tvDist (stepCondAt _ _ _ (pFib R) k yy'.1)
          (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) ≤ 1 := by
        unfold tvDist
        have hsum_abs : ∑ x : stepAlpha P b.1 k,
            |stepCondAt _ _ _ (pFib R) k yy'.1 x -
              idealFibStepMarg P b.1 (S_mask R) (pFib R) k x| ≤
            ∑ x : stepAlpha P b.1 k,
              (stepCondAt _ _ _ (pFib R) k yy'.1 x +
                idealFibStepMarg P b.1 (S_mask R) (pFib R) k x) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg (hp0.1 x), abs_of_nonneg (hq0.1 x)])
        rw [Finset.sum_add_distrib, hp0.2, hq0.2] at hsum_abs
        linarith
      exact h1
    set p0 := stepCondAt _ _ _ (pFib R) k yy'.1
    set q0 := stepCondAt _ _ _ (pFib R) k yy'.2
    have hp0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (hpFib R) k yy'.1
    have hq0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (hpFib R) k yy'.2
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hγ_nn
    by_cases hm : S_mask R i = true
    · by_cases hs : k.1 % (P.lSig + 1) < P.lSig
      · simp only [hm, ↓reduceDIte, hs]
        set cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
        set e := stepAlphaEquivSig P b.1 hs
        by_cases hc1 : 3 / 4 ≤ p0 (e.symm cStar)
        · by_cases hc2 : 3 / 4 ≤ q0 (e.symm cStar)
          · simp [hc1, hc2, show ∃ c : Fin P.q, 3 / 4 ≤ p0 (e.symm c) ∧ 3 / 4 ≤ q0 (e.symm c)
              from ⟨cStar, hc1, hc2⟩]
          · have hno : ¬ ∃ c : Fin P.q, 3 / 4 ≤ p0 (e.symm c) ∧ 3 / 4 ≤ q0 (e.symm c) := by
              rintro ⟨c, hpc, hqc⟩
              have hceq : c = cStar := by
                by_contra hne
                have hsum : p0 (e.symm c) + p0 (e.symm cStar) ≤ 1 := by
                  have hne' : e.symm c ≠ e.symm cStar := e.symm.injective.ne hne
                  rw [← Finset.add_sum_erase Finset.univ p0 (Finset.mem_univ (e.symm cStar))]
                  have hle := Finset.single_le_sum (fun x _ => hp0.1 x)
                    (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩)
                  linarith [hp0.2]
                linarith
              subst hceq; exact hc2 hqc
            have hnot : ¬ (3 / 4 ≤ p0 (e.symm cStar) ∧ 3 / 4 ≤ q0 (e.symm cStar)) :=
              fun h => hc2 h.2
            simp only [hnot, ↓reduceIte, hno, not_false_eq_true, zero_add]
            exact htv_le1
        · simp only [hc1, false_and, ↓reduceIte, zero_add]
          split_ifs with hno <;> linarith [htv_le1]
      · simp only [hm, ↓reduceDIte, hs, add_zero]
        split_ifs with h1 <;> linarith [htv_le1]
    · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
      simp [hmf]
  -- Now prove the two required bounds: (1) expected Hamming edits on fiber ≤ b*(lSig+7)*u
  have hfib_hamming : (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
      ∑ yy' : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
        γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
          (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 7) * u := by
    have hR_rew : ∀ R, (∑ yy', γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
        (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) =
        ∑ k : Fin (b.1 * (P.lSig + 1)), ∑ y, pFib R y *
          tvDist (stepCondAt _ _ _ (pFib R) k y) (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) :=
              by
      intro R
      have hp_ev := expectedStepSum_pair_eval (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pIdealFib R) (hpFib R) (hpIdeal_prob R) zero_le_one
        (maxStepOp (stepAlpha P b.1))
        (fun k p0 q0 hp0 hq0 => maxStepOp_valid (stepAlpha P b.1) k p0 q0 hp0 hq0)
        (fun _ ab => if ab.1 ≠ ab.2 then (1 : ℝ) else 0)
      dsimp only at hp_ev
      have htv1 : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pIdealFib R) (maxStepOp (stepAlpha P b.1))
          (fun _ _ _ κ => ∑ ab, κ ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)) =
          expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib R) (pIdealFib R) (maxStepOp (stepAlpha P b.1))
            (fun _ p0 q0 _ => tvDist p0 q0) := by
        refine expectedStepSum_mono _ _ _ _ _ (hpFib R) (hpIdeal_prob R) zero_le_one
          (maxStepOp (stepAlpha P b.1))
          (fun k p0 q0 hp0 hq0 => maxStepOp_valid (stepAlpha P b.1) k p0 q0 hp0 hq0) _ _ ?_
        intro k p0 q0 hp0 hq0
        have heq : (∑ ab : stepAlpha P b.1 k × stepAlpha P b.1 k,
            maxStepOp (stepAlpha P b.1) k p0 q0 ab * (if ab.1 ≠ ab.2 then (1 : ℝ) else 0)) =
            ∑ ab, if ab.1 ≠ ab.2 then maxStepOp (stepAlpha P b.1) k p0 q0 ab else 0 :=
          Finset.sum_congr rfl (fun ab _ => by split_ifs <;> ring)
        rw [heq, (maxStepOp_spec (stepAlpha P b.1) k p0 q0 hp0 hq0).2.2.2.2]
      have hrc := expectedStepSum_right_const_prod (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (idealFibStepMarg P b.1 (S_mask R) (pFib R))
        (hpFib R) (fun k => idealFibStepMarg_isProbDist P b.1 (S_mask R) (pFib R) k) zero_le_one
        (maxStepOp (stepAlpha P b.1))
        (fun k p0 q0 hp0 hq0 => maxStepOp_valid (stepAlpha P b.1) k p0 q0 hp0 hq0)
        (fun _ p0 q0 _ => tvDist p0 q0)
      dsimp only at hrc
      have hleft := expectedStepSum_stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pIdealFib R) (hpFib R) (hpIdeal_prob R) zero_le_one
        (maxStepOp (stepAlpha P b.1))
        (fun k p0 q0 hp0 hq0 => maxStepOp_valid (stepAlpha P b.1) k p0 q0 hp0 hq0)
        (fun k p0 => tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k))
      dsimp only at hleft
      rw [hp_ev, htv1, hrc, ← hleft, Fintype.sum_prod_type]
      have hm_eq : ∀ y₁, (∑ y₂, γFib R (y₁, y₂) * ∑ k,
          tvDist (stepCondAt _ _ _ (pFib R) k y₁) (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)) =
          pFib R y₁ * ∑ k, tvDist (stepCondAt _ _ _ (pFib R) k y₁)
            (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) := fun y₁ => by
        rw [← Finset.sum_mul]
        have hm1 : ∑ y₂, γFib R (y₁, y₂) = pFib R y₁ := by rw [← (hγFib_prop R).2.1]; rfl
        rw [hm1]
      simp_rw [hm_eq, Finset.mul_sum]; exact Finset.sum_comm
    have hsum_le : (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        ∑ k : Fin (b.1 * (P.lSig + 1)), ∑ y, pFib R y *
          tvDist (stepCondAt _ _ _ (pFib R) k y) (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)) ≤
        (∑ R, pRaw R * ∑ k, ordTerm R k) + (∑ R, pRaw R * ∑ k, excTerm R k) +
        (∑ R, pRaw R * ∑ k, modeTerm R k) := by
      calc
        _ ≤ ∑ R, pRaw R * ∑ k, (ordTerm R k + excTerm R k + modeTerm R k) :=
          Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun k _ => htv_pt_bound R k)) (hpRaw.1 R))
        _ = _ := by
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have htot_slack : (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k) ≤ (b.1 : ℝ) * u ^ 2 := by
      simp_rw [hstepSlack_sum]; exact hsl_bound
    have hexc_tot : (∑ R, pRaw R * ∑ k, excTerm R k) ≤ (b.1 : ℝ) * u := by
      have h1 : (∑ R, pRaw R * ∑ k, excTerm R k) ≤
          ∑ R, pRaw R * ∑ k, stepSlack R k :=
        Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun k _ => (hexc_le R k).2)) (hpRaw.1 R))
      have hbu : (b.1 : ℝ) * u ^ 2 ≤ (b.1 : ℝ) * u := by
        nlinarith [mul_nonneg hb_pos.le hu0.le]
      exact le_trans h1 (le_trans htot_slack hbu)
    have hmode_tot : (∑ R, pRaw R * ∑ k, modeTerm R k) ≤ 4 * ((b.1 : ℝ) * u) := by
      have h1 : (∑ R, pRaw R * ∑ k, modeTerm R k) ≤
          4 * ∑ R, pRaw R * ∑ k, stepSlack R k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun R _ => ?_)
        have h2 : ∑ k, modeTerm R k ≤ 4 * ∑ k, stepSlack R k := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun k _ => (hmode_le R k).2)
        linarith [mul_le_mul_of_nonneg_left h2 (hpRaw.1 R)]
      have hbu : (b.1 : ℝ) * u ^ 2 ≤ (b.1 : ℝ) * u := by
        nlinarith [mul_nonneg hb_pos.le hu0.le]
      exact le_trans h1 (by linarith [htot_slack, hbu])
    have hord_sig_le : ∀ ℓ : Fin P.lSig,
        (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
          ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) ≤ (b.1 : ℝ) * u := by
      intro ℓ
      let idx : Fin b.1 → Fin (b.1 * (P.lSig + 1)) := fun i => prodStepEquiv P b.1 (i, ℓ.castSucc)
      have hcs := finset_cauchy_schwarz
        (fun Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1 => Real.sqrt (pRaw Ri.1))
        (fun Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1 =>
          Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))
      have hl : (∑ Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1,
          Real.sqrt (pRaw Ri.1) * (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))) =
          ∑ R, pRaw R * ∑ i, ordTerm R (idx i) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun R _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hpRaw.1 R)])
      have hr1 : (∑ Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1, (Real.sqrt (pRaw Ri.1)) ^ 2) =
          (b.1 : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Real.sq_sqrt (hpRaw.1 _), Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_mul, hpRaw.2, one_mul]
      have hr2 : (∑ Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1,
          (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2)) ^ 2) ≤ (b.1 : ℝ) * u ^ 2 := by
        rw [Fintype.sum_prod_type]
        have hsq : ∀ R, (∑ i : Fin b.1, (Real.sqrt (pRaw R) * ordTerm R (idx i)) ^ 2) ≤
            pRaw R * ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k := by
          intro R
          have h1 : (∑ i : Fin b.1, (Real.sqrt (pRaw R) * ordTerm R (idx i)) ^ 2) =
              pRaw R * ∑ i : Fin b.1, (ordTerm R (idx i)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => by
              rw [mul_pow, Real.sq_sqrt (hpRaw.1 R)])
          have h2 : ∑ i : Fin b.1, (ordTerm R (idx i)) ^ 2 ≤
              ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k := by
            have h3 : ∑ i : Fin b.1, (ordTerm R (idx i)) ^ 2 ≤ ∑ i : Fin b.1, stepSlack R (idx i) :=
              Finset.sum_le_sum (fun i _ => (hordSq_le R (idx i)).2)
            have h4 : ∑ i : Fin b.1, stepSlack R (idx i) ≤
                ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k := by
              rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type, Finset.sum_comm]
              have hrow : ∑ i : Fin b.1, stepSlack R (idx i) ≤
                  ∑ s : Fin (P.lSig + 1), ∑ i : Fin b.1,
                    stepSlack R (prodStepEquiv P b.1 (i, s)) :=
                Finset.single_le_sum (f := fun s => ∑ i : Fin b.1,
                    stepSlack R (prodStepEquiv P b.1 (i, s)))
                  (fun s _ => Finset.sum_nonneg (fun i _ => hstepSlack_nn R _))
                  (Finset.mem_univ ℓ.castSucc)
              exact hrow
            exact le_trans h3 h4
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 (hpRaw.1 R)
        exact le_trans (Finset.sum_le_sum (fun R _ => hsq R)) htot_slack
      rw [hl, hr1] at hcs
      have hsq_bound : (∑ R, pRaw R * ∑ i, ordTerm R (idx i)) ^ 2 ≤ ((b.1 : ℝ) * u) ^ 2 := by
        nlinarith
      have hsqrt := Real.sqrt_le_sqrt hsq_bound
      have hl_nn : 0 ≤ ∑ R, pRaw R * ∑ i, ordTerm R (idx i) :=
        Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw.1 R)
          (Finset.sum_nonneg (fun i _ => (hordSq_le R (idx i)).1)))
      have hbu_nn : 0 ≤ (b.1 : ℝ) * u := mul_nonneg hb_pos.le hu0.le
      rwa [Real.sqrt_sq hl_nn, Real.sqrt_sq hbu_nn] at hsqrt
    have hord_tag_le : (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
        ordTerm R (prodStepEquiv P b.1 (i, Fin.last P.lSig))) ≤ (b.1 : ℝ) * u := by
      let idx : Fin b.1 → Fin (b.1 * (P.lSig + 1)) := fun i =>
        prodStepEquiv P b.1 (i, Fin.last P.lSig)
      have hcs := finset_cauchy_schwarz
        (fun Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1 => Real.sqrt (pRaw Ri.1))
        (fun Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1 =>
          Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))
      have hl : (∑ Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1,
          Real.sqrt (pRaw Ri.1) * (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))) =
          ∑ R, pRaw R * ∑ i, ordTerm R (idx i) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun R _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hpRaw.1 R)])
      have hr1 : (∑ Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1, (Real.sqrt (pRaw Ri.1)) ^ 2) =
          (b.1 : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Real.sq_sqrt (hpRaw.1 _), Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_mul, hpRaw.2, one_mul]
      have hr2 : (∑ Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1,
          (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2)) ^ 2) ≤ (b.1 : ℝ) * u ^ 2 := by
        rw [Fintype.sum_prod_type]
        have hsq : ∀ R, (∑ i : Fin b.1, (Real.sqrt (pRaw R) * ordTerm R (idx i)) ^ 2) ≤
            pRaw R * ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k := by
          intro R
          have h1 : (∑ i : Fin b.1, (Real.sqrt (pRaw R) * ordTerm R (idx i)) ^ 2) =
              pRaw R * ∑ i : Fin b.1, (ordTerm R (idx i)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => by
              rw [mul_pow, Real.sq_sqrt (hpRaw.1 R)])
          have h2 : ∑ i : Fin b.1, (ordTerm R (idx i)) ^ 2 ≤
              ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k := by
            have h3 : ∑ i : Fin b.1, (ordTerm R (idx i)) ^ 2 ≤ ∑ i : Fin b.1, stepSlack R (idx i) :=
              Finset.sum_le_sum (fun i _ => (hordSq_le R (idx i)).2)
            have h4 : ∑ i : Fin b.1, stepSlack R (idx i) ≤
                ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k := by
              rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type, Finset.sum_comm]
              exact Finset.single_le_sum (f := fun s => ∑ i : Fin b.1,
                  stepSlack R (prodStepEquiv P b.1 (i, s)))
                (fun s _ => Finset.sum_nonneg (fun i _ => hstepSlack_nn R _))
                (Finset.mem_univ (Fin.last P.lSig))
            exact le_trans h3 h4
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 (hpRaw.1 R)
        exact le_trans (Finset.sum_le_sum (fun R _ => hsq R)) htot_slack
      rw [hl, hr1] at hcs
      have hsq_bound : (∑ R, pRaw R * ∑ i, ordTerm R (idx i)) ^ 2 ≤ ((b.1 : ℝ) * u) ^ 2 := by
        nlinarith
      have hsqrt := Real.sqrt_le_sqrt hsq_bound
      have hl_nn : 0 ≤ ∑ R, pRaw R * ∑ i, ordTerm R (idx i) :=
        Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw.1 R)
          (Finset.sum_nonneg (fun i _ => (hordSq_le R (idx i)).1)))
      have hbu_nn : 0 ≤ (b.1 : ℝ) * u := mul_nonneg hb_pos.le hu0.le
      rwa [Real.sqrt_sq hl_nn, Real.sqrt_sq hbu_nn] at hsqrt
    have hord_tot : (∑ R, pRaw R * ∑ k : Fin (b.1 * (P.lSig + 1)), ordTerm R k) ≤
        ((P.lSig : ℝ) + 1) * ((b.1 : ℝ) * u) := by
      have hsplit : (∑ R, pRaw R * ∑ k : Fin (b.1 * (P.lSig + 1)), ordTerm R k) =
          (∑ ℓ : Fin P.lSig, ∑ R, pRaw R * ∑ i : Fin b.1,
            ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
          (∑ R, pRaw R * ∑ i : Fin b.1,
            ordTerm R (prodStepEquiv P b.1 (i, Fin.last P.lSig))) := by
        have hR : ∀ R, (∑ k : Fin (b.1 * (P.lSig + 1)), ordTerm R k) =
            (∑ ℓ : Fin P.lSig, ∑ i : Fin b.1, ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
            (∑ i : Fin b.1, ordTerm R (prodStepEquiv P b.1 (i, Fin.last P.lSig))) := fun R => by
          rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type, Finset.sum_comm,
            Fin.sum_univ_castSucc]
        simp_rw [hR, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_comm
      rw [hsplit]
      have hsig_sum : (∑ ℓ : Fin P.lSig, ∑ R, pRaw R * ∑ i : Fin b.1,
          ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) ≤ (P.lSig : ℝ) * ((b.1 : ℝ) * u) := by
        calc
          _ ≤ ∑ _ℓ : Fin P.lSig, ((b.1 : ℝ) * u) := Finset.sum_le_sum (fun ℓ _ => hord_sig_le ℓ)
          _ = (P.lSig : ℝ) * ((b.1 : ℝ) * u) := by
                simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      linarith
    simp_rw [hR_rew]
    linarith [hsum_le, hord_tot, hexc_tot, hmode_tot]
  -- Now prove (2) the upper bound on `shannonEntropy px`
  have hH_px_bound : ((b.1 : ℝ) * 4 * (P.kPow : ℝ) +
      ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * shannonEntropy (pFib R)) ≤
      (b.1 : ℝ) * log2 (P.M0 : ℝ) -
        permTestRa P * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
          ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
        (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u := by
    have hsig_Z := permTest_gibbs_sig_prop P
    have hlogT : log2 (P.T_tag : ℝ) = 16 * ((P.B : ℝ) + 1) := by
      unfold CompilerParams.T_tag; rw [log2_two_pow]; push_cast; ring
    have hlogM0 : log2 (P.M0 : ℝ) =
        4 * (P.kPow : ℝ) + (P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ) := by
      have h1 : (P.M0 : ℝ) = (2 : ℝ) ^ ((4 + P.lSig) * P.kPow) * (P.T_tag : ℝ) := by
        unfold CompilerParams.M0 CompilerParams.q; push_cast; rw [← pow_mul]; ring
      rw [h1, log2_mul_pos (by positivity) (Nat.cast_pos.mpr P.T_tag_pos), log2_two_pow]
      push_cast; ring
    have hM0_sub_4k : log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ) =
        (P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ) := by linarith
    have hRa_eq : permTestRa P = (P.lSig : ℝ) * (P.kPow : ℝ) -
        (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) - permTestDs P := by
      unfold permTestRa permTestCs
      linarith [hsig_Z.2.2]
    let ds_step : Fin P.lSig → ℝ := fun ℓ =>
      ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e
    have hds_step_eq : ∀ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * (1 - gibbsSigProb P ℓ ⟨0, hq_pos⟩) =
        ds_step ℓ := fun ℓ => by
      dsimp [ds_step]
      let e0 : Fin P.q := ⟨0, hq_pos⟩
      have h1 : (1 - gibbsSigProb P ℓ e0) = ∑ e ∈ Finset.univ.erase e0, gibbsSigProb P ℓ e := by
        rw [← Finset.add_sum_erase Finset.univ (gibbsSigProb P ℓ) (Finset.mem_univ e0)] at *
        linarith [(hsig_Z.1 ℓ).1.2]
      rw [h1, Finset.mul_sum]
      rw [← Finset.add_sum_erase Finset.univ (fun e => gibbsSigProb P ℓ e * gibbsSigCost P ℓ e)
        (Finset.mem_univ e0)]
      have he0 : gibbsSigProb P ℓ e0 * gibbsSigCost P ℓ e0 = 0 := by
        simp [gibbsSigCost, e0]
      rw [he0, zero_add]
      refine Finset.sum_congr rfl (fun e he => ?_)
      have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
      unfold gibbsSigCost; simp [hne]; ring
    have hstep_H_bound : ∀ R (k : Fin (b.1 * (P.lSig + 1))) (y : ∀ j, stepAlpha P b.1 j),
        let p0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) k y
        let i : Fin b.1 := ⟨k.1 / (P.lSig + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
        let s := k.1 % (P.lSig + 1)
        shannonEntropy p0 ≤
          if hm : S_mask R i then
            if hs : s < P.lSig then
              let ℓ : Fin P.lSig := ⟨s, hs⟩
              let e := stepAlphaEquivSig P b.1 hs
              let cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
              log2 (gibbsSigZ P ℓ) + ds_step ℓ +
                (P.aSig s : ℝ) * (tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k))
            else log2 (P.T_tag : ℝ)
          else (if s < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ)) := by
      intro R k y p0 i s
      have hp0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (hpFib R) k y
      by_cases hm : S_mask R i = true
      · by_cases hs : s < P.lSig
        · simp only [hm, ↓reduceDIte, hs]
          let ℓ : Fin P.lSig := ⟨s, hs⟩
          let e := stepAlphaEquivSig P b.1 hs
          let cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
          let p' : Fin P.q → ℝ := fun x => p0 (e.symm x)
          have hp' : IsProbDist p' := ⟨fun _ => hp0.1 _, (Fintype.sum_equiv e.symm _ _
            (fun _ => rfl)).trans hp0.2⟩
          have hHp : shannonEntropy p' =
              shannonEntropy p0 := shannonEntropy_equiv_invariant e.symm p0
          have hgb := gibbsSigCenterProb_prop P ℓ cStar hp'
          have hkl_nn : 0 ≤ klDiv p' (gibbsSigCenterProb P ℓ cStar) :=
            klDiv_nonneg hp' hgb.1 (fun x _ => hgb.2.1 x)
          have hH_le : shannonEntropy p0 ≤ log2 (gibbsSigZ P ℓ) + (P.aSig s : ℝ) * (1 -
              p' cStar) := by
            rw [← hHp]
            have ha_eq : (P.aSig s : ℝ) = (P.aSig ℓ.1 : ℝ) := rfl
            linarith [hgb.2.2]
          have hdiff_c : 1 - p' cStar ≤ (1 - gibbsSigProb P ℓ ⟨0, hq_pos⟩) +
              tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) := by
            have hg0 : gibbsSigCenterProb P ℓ cStar cStar = gibbsSigProb P ℓ ⟨0, hq_pos⟩ := by
              unfold gibbsSigCenterProb gibbsSigProb gibbsSigCost; simp
            have htv_eq : tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) =
                tvDist p' (gibbsSigCenterProb P ℓ cStar) := by
              unfold tvDist idealFibStepMarg
              simp only [hm, ↓reduceIte, hs, ↓reduceDIte]
              congr 1; exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
            have hpt_tv : gibbsSigCenterProb P ℓ cStar cStar - p' cStar ≤
                tvDist p' (gibbsSigCenterProb P ℓ cStar) := by
              have h1 := (tvDist_pos_sum_eq hgb.1 hp').1
              have hle : gibbsSigCenterProb P ℓ cStar cStar - p' cStar ≤
                  max (gibbsSigCenterProb P ℓ cStar cStar - p' cStar) 0 := le_max_left _ _
              have hsum_le : max (gibbsSigCenterProb P ℓ cStar cStar - p' cStar) 0 ≤
                  ∑ x : Fin P.q, max (gibbsSigCenterProb P ℓ cStar x - p' x) 0 :=
                Finset.single_le_sum (fun x _ => le_max_right _ _) (Finset.mem_univ cStar)
              have hS_eq : (∑ x ∈ Finset.univ.filter (fun x : Fin P.q =>
                  p' x ≤ gibbsSigCenterProb P ℓ cStar x),
                  (gibbsSigCenterProb P ℓ cStar x - p' x)) =
                  ∑ x : Fin P.q, max (gibbsSigCenterProb P ℓ cStar x - p' x) 0 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl (fun x _ => by
                  by_cases h : p' x ≤ gibbsSigCenterProb P ℓ cStar x
                  · simp [h, max_eq_left (sub_nonneg.mpr h)]
                  · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))])
              rw [hS_eq] at h1
              linarith
            rw [htv_eq, ← hg0]; linarith
          have ha_nn : 0 ≤ (P.aSig s : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hdiff_c ha_nn
          have hds_eq : (P.aSig s : ℝ) * (1 - gibbsSigProb P ℓ ⟨0, hq_pos⟩) = ds_step ℓ := by
            have : (P.aSig s : ℝ) = (P.aSig ℓ.1 : ℝ) := rfl
            rw [this]; exact hds_step_eq ℓ
          linarith
        · simp only [hm, ↓reduceDIte, hs]
          have hcard : (Fintype.card (stepAlpha P b.1 k) : ℝ) = (P.T_tag : ℝ) := by
            rw [Fintype.card_congr (stepAlphaEquivTag P b.1 hs), Fintype.card_fin]
          have hle := @shannonEntropy_le_log2_card _ _ ⟨stepAlphaInhab P b.1 k⟩ p0 hp0
          rwa [hcard] at hle
      · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceDIte]
        by_cases hs : s < P.lSig
        · simp only [hs, ↓reduceIte]
          have hcard : (Fintype.card (stepAlpha P b.1 k) : ℝ) = (P.q : ℝ) := by
            rw [Fintype.card_congr (stepAlphaEquivSig P b.1 hs), Fintype.card_fin]
          have hlogq : log2 (P.q : ℝ) = (P.kPow : ℝ) := by
            unfold CompilerParams.q; exact log2_two_pow P.kPow
          have hle := @shannonEntropy_le_log2_card _ _ ⟨stepAlphaInhab P b.1 k⟩ p0 hp0
          rwa [hcard, hlogq] at hle
        · simp only [hs, ↓reduceIte]
          have hcard : (Fintype.card (stepAlpha P b.1 k) : ℝ) = (P.T_tag : ℝ) := by
            rw [Fintype.card_congr (stepAlphaEquivTag P b.1 hs), Fintype.card_fin]
          have hle := @shannonEntropy_le_log2_card _ _ ⟨stepAlphaInhab P b.1 k⟩ p0 hp0
          rwa [hcard] at hle
    have hH_R_bound : ∀ R, shannonEntropy (pFib R) ≤
        (b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) -
          permTestRa P * ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
          (if S_mask R i then ∑ y, pFib R y *
            tvDist (stepCondAt _ _ _ (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
              (idealFibStepMarg P b.1 (S_mask R) (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          else 0) := by
      intro R
      have hH_eq := expectedStepSum_entropy_left (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R)
        (hopSlack R)
      have hstep_eq := expectedStepSum_stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R)
        (hopSlack R) (fun _ p0 => shannonEntropy p0)
      let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (opSlack R)
      have hγp := buildStepCoupling_prop (b.1 * (P.lSig +
          1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
      have hm_rew : shannonEntropy (pFib R) = ∑ k : Fin (b.1 * (P.lSig + 1)), ∑ y, pFib R y *
          shannonEntropy (stepCondAt _ _ _ (pFib R) k y) := by
        rw [← hH_eq, ← hstep_eq, Fintype.sum_prod_type]
        have h1 : ∀ y₁, (∑ y₂, γp (y₁, y₂) * ∑ k, shannonEntropy (stepCondAt _ _ _ (pFib R) k y₁)) =
            pFib R y₁ * ∑ k, shannonEntropy (stepCondAt _ _ _ (pFib R) k y₁) := fun y₁ => by
          rw [← Finset.sum_mul]
          have hm1 : ∑ y₂, γp (y₁, y₂) = pFib R y₁ := by rw [← hγp.2.1]; rfl
          rw [hm1]
        simp_rw [h1, Finset.mul_sum]; exact Finset.sum_comm
      rw [hm_rew]
      have hsum_k : ∑ k : Fin (b.1 * (P.lSig + 1)), ∑ y, pFib R y *
          shannonEntropy (stepCondAt _ _ _ (pFib R) k y) ≤
          ∑ k : Fin (b.1 * (P.lSig + 1)), ∑ y, pFib R y *
            let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
            let s := k.1 % (P.lSig + 1)
            if hm : S_mask R i then
              if hs : s < P.lSig then
                log2 (gibbsSigZ P ⟨s, hs⟩) + ds_step ⟨s, hs⟩ +
                  (P.aSig s : ℝ) * tvDist (stepCondAt _ _ _ (pFib R) k y)
                    (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
              else log2 (P.T_tag : ℝ)
            else (if s < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ)) :=
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_left (hstep_H_bound R k y) ((hpFib R).1 y)))
      refine le_trans hsum_k ?_
      rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type]
      have hrow_eq : ∀ i : Fin b.1, (∑ s : Fin (P.lSig + 1), ∑ y, pFib R y *
          let k := prodStepEquiv P b.1 (i, s)
          let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
              Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
          let s' := k.1 % (P.lSig + 1)
          if hm : S_mask R i' then
            if hs : s' < P.lSig then
              log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                (P.aSig s' : ℝ) * tvDist (stepCondAt _ _ _ (pFib R) k y)
                  (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
            else log2 (P.T_tag : ℝ)
          else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
          (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) -
            (if S_mask R i then permTestRa P else 0) +
          ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
            (if S_mask R i then ∑ y, pFib R y *
              tvDist (stepCondAt _ _ _ (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
                (idealFibStepMarg P b.1 (S_mask R) (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
            else 0) := by
        intro i
        have hk_div : ∀ s : Fin (P.lSig + 1), (prodStepEquiv P b.1 (i, s)).1 / (P.lSig + 1) = i.1 :=
          fun s => by
            dsimp [prodStepEquiv]
            rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < P.lSig + 1),
              Nat.div_eq_of_lt s.2, zero_add]
        have hk_mod : ∀ s : Fin (P.lSig + 1), (prodStepEquiv P b.1 (i, s)).1 % (P.lSig + 1) = s.1 :=
          fun s => by
            dsimp [prodStepEquiv]
            rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        have hi_eq : ∀ s : Fin (P.lSig + 1),
            (⟨(prodStepEquiv P b.1 (i, s)).1 / (P.lSig + 1), Nat.div_lt_of_lt_mul
              (by rw [mul_comm]; exact (prodStepEquiv P b.1 (i, s)).2)⟩ : Fin b.1) = i :=
          fun s => by ext; exact hk_div s
        rw [Fin.sum_univ_castSucc]
        by_cases hm : S_mask R i = true
        · have hhead : (∑ j : Fin P.lSig, ∑ y, pFib R y *
              let k := prodStepEquiv P b.1 (i, j.castSucc)
              let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                  Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
              let s' := k.1 % (P.lSig + 1)
              if hm' : S_mask R i' then
                if hs : s' < P.lSig then
                  log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                    (P.aSig s' : ℝ) * tvDist (stepCondAt _ _ _ (pFib R) k y)
                      (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
                else log2 (P.T_tag : ℝ)
              else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
              (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) + permTestDs P +
              ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ y, pFib R y *
                tvDist (stepCondAt _ _ _ (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
                  (idealFibStepMarg P b.1 (S_mask R) (pFib R)
                    (prodStepEquiv P b.1 (i, ℓ.castSucc))) := by
            have hpt : ∀ j : Fin P.lSig, (∑ y, pFib R y *
                let k := prodStepEquiv P b.1 (i, j.castSucc)
                let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
                let s' := k.1 % (P.lSig + 1)
                if hm' : S_mask R i' then
                  if hs : s' < P.lSig then
                    log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                      (P.aSig s' : ℝ) * tvDist (stepCondAt _ _ _ (pFib R) k y)
                        (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
                  else log2 (P.T_tag : ℝ)
                else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
                log2 (gibbsSigZ P j) + ds_step j +
                  (P.aSig j.1 : ℝ) * ∑ y, pFib R y *
                    tvDist (stepCondAt _ _ _ (pFib R) (prodStepEquiv P b.1 (i, j.castSucc)) y)
                      (idealFibStepMarg P b.1 (S_mask R) (pFib R)
                        (prodStepEquiv P b.1 (i, j.castSucc))) := fun j => by
              dsimp only
              rw [hi_eq j.castSucc, hk_mod j.castSucc]
              simp only [hm, ↓reduceDIte, j.2]
              have hfin : (⟨j.1, j.2⟩ : Fin P.lSig) = j := rfl
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hpFib R).2, one_mul,
                ← mul_assoc, ← Finset.mul_sum]
              rfl
            rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib,
              Finset.sum_add_distrib]
            rfl
          have hlast : (∑ y, pFib R y *
              let k := prodStepEquiv P b.1 (i, Fin.last P.lSig)
              let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                  Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
              let s' := k.1 % (P.lSig + 1)
              if hm' : S_mask R i' then
                if hs : s' < P.lSig then
                  log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                    (P.aSig s' : ℝ) * tvDist (stepCondAt _ _ _ (pFib R) k y)
                      (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
                else log2 (P.T_tag : ℝ)
              else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
              log2 (P.T_tag : ℝ) := by
            dsimp only
            rw [hi_eq (Fin.last P.lSig), hk_mod (Fin.last P.lSig)]
            simp [hm, ← Finset.sum_mul, (hpFib R).2]
          rw [hhead, hlast]
          simp only [hm, ↓reduceIte]
          linarith [hM0_sub_4k, hRa_eq]
        · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
          have hhead : (∑ j : Fin P.lSig, ∑ y, pFib R y * _) = (P.lSig : ℝ) * (P.kPow : ℝ) := by
            have hpt : ∀ j : Fin P.lSig, (∑ y, pFib R y *
                let k := prodStepEquiv P b.1 (i, j.castSucc)
                let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
                let s' := k.1 % (P.lSig + 1)
                if hm' : S_mask R i' then _ else
                  (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) = (P.kPow : ℝ) :=
              fun j => by
                dsimp only; rw [hi_eq j.castSucc, hk_mod j.castSucc]
                simp [hmf, j.2, ← Finset.sum_mul, (hpFib R).2]
            rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
          have hlast : (∑ y, pFib R y *
              let k := prodStepEquiv P b.1 (i, Fin.last P.lSig)
              let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                  Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
              let s' := k.1 % (P.lSig + 1)
              if hm' : S_mask R i' then _ else
                (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
              log2 (P.T_tag : ℝ) := by
            dsimp only; rw [hi_eq (Fin.last P.lSig), hk_mod (Fin.last P.lSig)]
            simp [hmf, ← Finset.sum_mul, (hpFib R).2]
          rw [hhead, hlast]
          simp [hmf, hM0_sub_4k]
      rw [Finset.sum_congr rfl (fun i _ => hrow_eq i), Finset.sum_add_distrib,
          Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      refine le_of_eq ?_
      congr 1
      rw [Finset.sum_comm]
    have hsum_R := Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left (hH_R_bound R) (hpRaw.1
        R))
    have hconst_R : ∑ R : Word (Fin 4 → Fin P.q) b.1,
        pRaw R * ((b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ))) =
        (b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) := by
      rw [← Finset.sum_mul, hpRaw.2, one_mul]
    have hSa_sum : ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
          (if S_mask R i then ∑ y, pFib R y *
            tvDist (stepCondAt _ _ _ (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
              (idealFibStepMarg P b.1 (S_mask R) (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          else 0) ≤
        (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u := by
      have htot_slack : (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
          ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k) ≤ (b.1 : ℝ) * u ^ 2 := by
        simp_rw [hstepSlack_sum]; exact hsl_bound
      have ha_le_Sa : ∀ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) ≤ (P.Sa : ℝ) := fun ℓ => by
        exact_mod_cast (show P.aSig ℓ.1 ≤ P.Sa from by
          unfold CompilerParams.Sa
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ℓ.2))
      have hSa_eq : ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) = (P.Sa : ℝ) := by
        unfold CompilerParams.Sa; rw [Fin.sum_univ_eq_sum_range]; push_cast; rfl
      have hpt_tv : ∀ R ℓ i, (if S_mask R i then ∑ y, pFib R y *
            tvDist (stepCondAt _ _ _ (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
              (idealFibStepMarg P b.1 (S_mask R) (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          else 0) ≤ ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
            excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
            modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) := fun R ℓ i => by
        by_cases hm : S_mask R i
        · simp only [hm, ↓reduceIte]; exact htv_pt_bound R _
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact add_nonneg (add_nonneg (hordSq_le R _).1 (hexc_le R _).1) (hmode_le R _).1
      have hsplit3 : (∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
          (if S_mask R i then ∑ y, pFib R y *
            tvDist (stepCondAt _ _ _ (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
              (idealFibStepMarg P b.1 (S_mask R) (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          else 0)) ≤
          (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ R, pRaw R * ∑ i : Fin b.1,
            ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
          (P.Sa : ℝ) * (∑ R, pRaw R * ∑ k, excTerm R k) +
          (P.Sa : ℝ) * (∑ R, pRaw R * ∑ k, modeTerm R k) := by
        have hstep1 : (∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1, _) ≤
            ∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
              (ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
               excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
               modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) :=
          Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun ℓ _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun i _ => hpt_tv R ℓ i)) (Nat.cast_nonneg _))) (hpRaw.1 R))
        have hstep2 : (∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
              (ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
               excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
               modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)))) =
            (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ R, pRaw R * ∑ i : Fin b.1,
              ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
            (∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
              excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
            (∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
              modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) := by
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
          congr 2
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ℓ _ => Finset.sum_congr rfl (fun R _ => by ring))
        have he_bnd : (∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
              excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) ≤
            (P.Sa : ℝ) * (∑ R, pRaw R * ∑ k, excTerm R k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun R _ => ?_)
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (hpRaw.1 R)
          calc
            ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))
                ≤ ∑ ℓ : Fin P.lSig, (P.Sa : ℝ) * ∑ i : Fin b.1,
                    excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) :=
                  Finset.sum_le_sum (fun ℓ _ => mul_le_mul_of_nonneg_right (ha_le_Sa ℓ)
                    (Finset.sum_nonneg (fun i _ => (hexc_le R _).1)))
            _ = (P.Sa : ℝ) * ∑ ℓ : Fin P.lSig, ∑ i : Fin b.1,
                  excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) := (Finset.mul_sum _ _ _).symm
            _ ≤ (P.Sa : ℝ) * ∑ k, excTerm R k := by
                  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                  rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type,
                      Finset.sum_comm,
                    Fin.sum_univ_castSucc]
                  linarith [Finset.sum_nonneg (fun i _ => (hexc_le R
                    (prodStepEquiv P b.1 (i, Fin.last P.lSig))).1)]
        have hm_bnd : (∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
              modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) ≤
            (P.Sa : ℝ) * (∑ R, pRaw R * ∑ k, modeTerm R k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun R _ => ?_)
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (hpRaw.1 R)
          calc
            ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))
                ≤ ∑ ℓ : Fin P.lSig, (P.Sa : ℝ) * ∑ i : Fin b.1,
                    modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) :=
                  Finset.sum_le_sum (fun ℓ _ => mul_le_mul_of_nonneg_right (ha_le_Sa ℓ)
                    (Finset.sum_nonneg (fun i _ => (hmode_le R _).1)))
            _ = (P.Sa : ℝ) * ∑ ℓ : Fin P.lSig, ∑ i : Fin b.1,
                  modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) := (Finset.mul_sum _ _ _).symm
            _ ≤ (P.Sa : ℝ) * ∑ k, modeTerm R k := by
                  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                  rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type,
                      Finset.sum_comm,
                    Fin.sum_univ_castSucc]
                  linarith [Finset.sum_nonneg (fun i _ => (hmode_le R
                    (prodStepEquiv P b.1 (i, Fin.last P.lSig))).1)]
        linarith [hstep1, hstep2, he_bnd, hm_bnd]
      have hord_sig_le : ∀ ℓ : Fin P.lSig,
          (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
            ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) ≤ (b.1 : ℝ) * u := by
        intro ℓ
        let idx : Fin b.1 → Fin (b.1 * (P.lSig + 1)) := fun i => prodStepEquiv P b.1 (i, ℓ.castSucc)
        have hcs := finset_cauchy_schwarz
          (fun Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1 => Real.sqrt (pRaw Ri.1))
          (fun Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1 =>
            Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))
        have hl : (∑ Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1,
            Real.sqrt (pRaw Ri.1) * (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))) =
            ∑ R, pRaw R * ∑ i, ordTerm R (idx i) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun R _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by
            rw [← mul_assoc, Real.mul_self_sqrt (hpRaw.1 R)])
        have hr1 : (∑ Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1, (Real.sqrt (pRaw Ri.1)) ^ 2) =
            (b.1 : ℝ) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Real.sq_sqrt (hpRaw.1 _), Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.sum_mul, hpRaw.2, one_mul]
        have hr2 : (∑ Ri : Word (Fin 4 → Fin P.q) b.1 × Fin b.1,
            (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2)) ^ 2) ≤ (b.1 : ℝ) * u ^ 2 := by
          rw [Fintype.sum_prod_type]
          have hsq : ∀ R, (∑ i : Fin b.1, (Real.sqrt (pRaw R) * ordTerm R (idx i)) ^ 2) ≤
              pRaw R * ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k := by
            intro R
            have h1 : (∑ i : Fin b.1, (Real.sqrt (pRaw R) * ordTerm R (idx i)) ^ 2) =
                pRaw R * ∑ i : Fin b.1, (ordTerm R (idx i)) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => by rw [mul_pow, Real.sq_sqrt (hpRaw.1 R)])
            have h2 : ∑ i : Fin b.1, (ordTerm R (idx i)) ^ 2 ≤
                ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k := by
              have h3 := Finset.sum_le_sum (fun i _ => (hordSq_le R (idx i)).2)
              have h4 : ∑ i : Fin b.1, stepSlack R (idx i) ≤
                  ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k := by
                rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type, Finset.sum_comm]
                exact Finset.single_le_sum (f := fun s => ∑ i : Fin b.1,
                    stepSlack R (prodStepEquiv P b.1 (i, s)))
                  (fun s _ => Finset.sum_nonneg (fun i _ => hstepSlack_nn R _))
                  (Finset.mem_univ ℓ.castSucc)
              exact le_trans h3 h4
            rw [h1]; exact mul_le_mul_of_nonneg_left h2 (hpRaw.1 R)
          exact le_trans (Finset.sum_le_sum (fun R _ => hsq R)) htot_slack
        rw [hl, hr1] at hcs
        have hsq_bound : (∑ R, pRaw R * ∑ i, ordTerm R (idx i)) ^ 2 ≤ ((b.1 : ℝ) * u) ^ 2 := by
          nlinarith
        have hsqrt := Real.sqrt_le_sqrt hsq_bound
        have hl_nn : 0 ≤ ∑ R, pRaw R * ∑ i, ordTerm R (idx i) :=
          Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw.1 R)
            (Finset.sum_nonneg (fun i _ => (hordSq_le R (idx i)).1)))
        have hbu_nn : 0 ≤ (b.1 : ℝ) * u := mul_nonneg hb_pos.le hu0.le
        rwa [Real.sqrt_sq hl_nn, Real.sqrt_sq hbu_nn] at hsqrt
      have hord_Sa : (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ R, pRaw R * ∑ i : Fin b.1,
          ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) ≤ (P.Sa : ℝ) * ((b.1 : ℝ) * u) := by
        calc
          _ ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ((b.1 : ℝ) * u) :=
            Finset.sum_le_sum (fun ℓ _ => mul_le_mul_of_nonneg_left (hord_sig_le ℓ)
              (Nat.cast_nonneg _))
          _ = (P.Sa : ℝ) * ((b.1 : ℝ) * u) := by rw [← Finset.sum_mul, hSa_sum]
      have hexc_tot : (∑ R, pRaw R * ∑ k, excTerm R k) ≤ (b.1 : ℝ) * u := by
        have h1 := Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun k _ => (hexc_le R k).2)) (hpRaw.1 R))
        have hbu : (b.1 : ℝ) * u ^ 2 ≤ (b.1 : ℝ) * u := by
          nlinarith [mul_nonneg hb_pos.le hu0.le]
        exact le_trans h1 (le_trans htot_slack hbu)
      have hmode_tot : (∑ R, pRaw R * ∑ k, modeTerm R k) ≤ 4 * ((b.1 : ℝ) * u) := by
        have h1 : (∑ R, pRaw R * ∑ k, modeTerm R k) ≤
            4 * ∑ R, pRaw R * ∑ k, stepSlack R k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun R _ => ?_)
          have h2 : ∑ k, modeTerm R k ≤ 4 * ∑ k, stepSlack R k := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun k _ => (hmode_le R k).2)
          linarith [mul_le_mul_of_nonneg_left h2 (hpRaw.1 R)]
        have hbu : (b.1 : ℝ) * u ^ 2 ≤ (b.1 : ℝ) * u := by
          nlinarith [mul_nonneg hb_pos.le hu0.le]
        exact le_trans h1 (by linarith [htot_slack, hbu])
      have h1_le_l : (1 : ℝ) ≤ (P.lSig : ℝ) := by exact_mod_cast P.lSig_pos
      have h6_le : 6 * ((P.Sa : ℝ) * ((b.1 : ℝ) * u)) ≤
          (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u := by
        have hpos : 0 ≤ (P.Sa : ℝ) * ((b.1 : ℝ) * u) := by positivity
        nlinarith
      have hSa_nn : 0 ≤ (P.Sa : ℝ) := Nat.cast_nonneg _
      nlinarith [hsplit3, hord_Sa, mul_le_mul_of_nonneg_left hexc_tot hSa_nn,
        mul_le_mul_of_nonneg_left hmode_tot hSa_nn, h6_le]
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hconst_R,
      ← Finset.mul_sum] at hsum_R
    linarith
  exact ⟨hfib_hamming, hH_px_bound⟩

noncomputable def permTestDeltaL (P : CompilerParams) (ℓ : Fin P.lSig) : ℝ :=
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  1 - gibbsSigProb P ℓ ⟨0, hq⟩

private lemma permTestDeltaL_props (P : CompilerParams) (ℓ : Fin P.lSig) :
    0 < permTestDeltaL P ℓ ∧
    (P.q : ℝ) * permTestDeltaL P ℓ < 1 / 512 ∧
    (P.aSig ℓ.1 : ℝ) * permTestDeltaL P ℓ =
      ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e ∧
    permTestDeltaL P ℓ =
      ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hsig := permTest_gibbs_sig_prop P
  let e0 : Fin P.q := ⟨0, hq⟩
  have hZ_eq : gibbsSigZ P ℓ =
      ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
    unfold gibbsSigZ gibbsSigCost
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun e : Fin P.q => (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))))
      (Finset.mem_univ e0)
    have he0 : (2 : ℝ) ^ (-(if e0.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) = 1 := by simp [e0]
    have hrest : ∑ e ∈ Finset.univ.erase e0,
        (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
        ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
      have hconst : ∀ e ∈ Finset.univ.erase e0,
          (2 : ℝ) ^ (-(if e.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ))) =
            1 / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := fun e he => by
        have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
        simp only [hne, ↓reduceIte, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
        push_cast; rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ e0), Finset.card_fin, nsmul_eq_mul, mul_one_div]
    rw [← hsplit, he0, hrest]
    have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
    have hcast : ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) =
        ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) + ((P.q - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ P.q := by omega
      rw [show 2 ^ P.aSig ℓ.1 + P.q - 1 = 2 ^ P.aSig ℓ.1 + (P.q - 1) from by omega]
      push_cast; rfl
    rw [hcast]; field_simp [h2pos.ne']
  have hnum_pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
    have := P.q_ge_32
    exact_mod_cast (by omega : 0 < 2 ^ P.aSig ℓ.1 + P.q - 1)
  have hZ_pos : 0 < gibbsSigZ P ℓ := by rw [hZ_eq]; exact div_pos hnum_pos (by positivity)
  have hdelta_eq : permTestDeltaL P ℓ =
      ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
    unfold permTestDeltaL gibbsSigProb gibbsSigCost
    have he0_cost : (if e0.1 = 0 then (0 : ℝ) else (P.aSig ℓ.1 : ℝ)) = 0 := by simp [e0]
    rw [he0_cost, neg_zero, Real.rpow_zero, hZ_eq]
    have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
    have hcast : ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) =
        ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) + ((P.q - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ P.q := by omega
      rw [show 2 ^ P.aSig ℓ.1 + P.q - 1 = 2 ^ P.aSig ℓ.1 + (P.q - 1) from by omega]
      push_cast; rfl
    field_simp [hnum_pos.ne', h2pos.ne']
    linarith
  have hdelta_pos : 0 < permTestDeltaL P ℓ := by
    rw [hdelta_eq]
    have hqm1 : (0 : ℝ) < ((P.q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P.q - 1)
    exact div_pos hqm1 hnum_pos
  have ha_ge : 64 * P.q ≤ P.aSig ℓ.1 := by
    unfold CompilerParams.aSig CompilerParams.wSig
    have h1 : 1 ≤ 2 ^ ℓ.1 := Nat.one_le_two_pow
    nlinarith
  have hpow_ge : P.q * (P.q - 1) * 512 < 2 ^ P.aSig ℓ.1 + P.q - 1 := by
    have ha32 : 32 ≤ P.aSig ℓ.1 := by omega
    have hcube : ∀ n : ℕ, 32 ≤ n → n ^ 3 ≤ 2 ^ n := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ]; nlinarith
    have h1 : P.q * (P.q - 1) * 512 < P.aSig ℓ.1 ^ 3 := by
      have hq32 := P.q_ge_32
      nlinarith
    have h2 := hcube (P.aSig ℓ.1) ha32
    omega
  have hq_delta : (P.q : ℝ) * permTestDeltaL P ℓ < 1 / 512 := by
    rw [hdelta_eq, mul_div_assoc', div_lt_iff₀ hnum_pos]
    have hcast : ((P.q : ℝ) * ((P.q - 1 : ℕ) : ℝ)) * 512 <
        ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
      exact_mod_cast hpow_ge
    linarith
  have ha_delta : (P.aSig ℓ.1 : ℝ) * permTestDeltaL P ℓ =
      ∑ e : Fin P.q, gibbsSigProb P ℓ e * gibbsSigCost P ℓ e := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun e : Fin P.q => gibbsSigProb P ℓ e * gibbsSigCost P ℓ e) (Finset.mem_univ e0)
    have he0 : gibbsSigProb P ℓ e0 * gibbsSigCost P ℓ e0 = 0 := by simp [gibbsSigCost, e0]
    have h1 : permTestDeltaL P ℓ = ∑ e ∈ Finset.univ.erase e0, gibbsSigProb P ℓ e := by
      unfold permTestDeltaL
      rw [← Finset.add_sum_erase Finset.univ (gibbsSigProb P ℓ) (Finset.mem_univ e0)] at *
      linarith [(hsig.1 ℓ).1.2]
    rw [h1, Finset.mul_sum, ← hsplit, he0, zero_add]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
    unfold gibbsSigCost; simp [hne]; ring
  exact ⟨hdelta_pos, hq_delta, ha_delta, hdelta_eq⟩

/-- Disjoint-error outcome type for a single `q`-role signal field: `none` = zero errors,
    `some (r, alt)` = only role `r` errs with nonzero shift `alt`. -/
def DisjointErrIdx (q : ℕ) : Type :=
  Option (Fin q × { a : Fin q // a.1 ≠ 0 })

def applyDisjointErr {q : ℕ} (c : Fin q → Fin q) (idx : DisjointErrIdx q) : Fin q → Fin q :=
  match idx with
  | none => c
  | some (r, alt) => fun r' => if r' = r then c r + alt.1 else c r'

noncomputable def disjointErrSigDist (P : CompilerParams) (ℓ : Fin P.lSig) :
    DisjointErrIdx P.q → ℝ
  | none => 1 - (P.q : ℝ) * permTestDeltaL P ℓ
  | some _ => permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)

private lemma disjointErrSigDist_props (P : CompilerParams) (ℓ : Fin P.lSig) :
    IsProbDist (disjointErrSigDist P ℓ) ∧
    (∀ (c : Fin P.q → Fin P.q) (r : Fin P.q) (x : Fin P.q),
      (∑ idx : DisjointErrIdx P.q,
        if applyDisjointErr c idx r = x then disjointErrSigDist P ℓ idx else 0) =
      gibbsSigCenterProb P ℓ (c r) x) := by
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hqm1_pos : (0 : ℝ) < ((P.q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P.q - 1)
  have hdp := permTestDeltaL_props P ℓ
  have hcard_alt : Fintype.card { a : Fin P.q // a.1 ≠ 0 } = P.q - 1 := by
    have h1 : Fintype.card { a : Fin P.q // a.1 ≠ 0 } =
        (Finset.univ.filter (fun a : Fin P.q => a.1 ≠ 0)).card := Fintype.card_subtype _
    have h2 : (Finset.univ.filter (fun a : Fin P.q => a.1 ≠ 0)) =
        Finset.univ.erase ⟨0, hq⟩ := by
      ext a; simp [Fin.ext_iff]
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hprob : IsProbDist (disjointErrSigDist P ℓ) := by
    refine ⟨fun idx => ?_, ?_⟩
    · cases idx with
      | none => dsimp [disjointErrSigDist]; linarith [hdp.2.1]
      | some _ => exact div_nonneg hdp.1.le hqm1_pos.le
    · rw [Fintype.sum_option]
      dsimp [disjointErrSigDist]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, hcard_alt, nsmul_eq_mul, Finset.card_fin]
      field_simp [hqm1_pos.ne']
      ring
  refine ⟨hprob, fun c r x => ?_⟩
  rw [Fintype.sum_option]
  have hsome_split : (∑ p : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
      if applyDisjointErr c (some p) r = x then disjointErrSigDist P ℓ (some p) else 0) =
      (∑ p : { a : Fin P.q // a.1 ≠ 0 },
        if c r + p.1 = x then permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) else 0) +
      (∑ r' ∈ Finset.univ.erase r, ∑ _p : { a : Fin P.q // a.1 ≠ 0 },
        if c r = x then permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) else 0) := by
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      simp [applyDisjointErr]
    · refine Finset.sum_congr rfl (fun r' hr' => Finset.sum_congr rfl (fun p _ => ?_))
      have hne : r ≠ r' := (Finset.mem_erase.mp hr').1.symm
      simp [applyDisjointErr, hne]
  have hother_r : (∑ _r' ∈ Finset.univ.erase r, ∑ _p : { a : Fin P.q // a.1 ≠ 0 },
      if c r = x then permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) else 0) =
      if c r = x then ((P.q - 1 : ℕ) : ℝ) * permTestDeltaL P ℓ else 0 := by
    simp_rw [Finset.sum_const, hcard_alt, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
    split_ifs <;> field_simp [hqm1_pos.ne']
  have hadd_inj : ∀ a : Fin P.q, (c r + a = x) ↔ (a = x - c r) := fun a => by
    constructor <;> intro h
    · rw [← h]; ring
    · rw [h]; ring
  have hsig_prop := permTest_gibbs_sig_prop P
  have hZ_pos : 0 < gibbsSigZ P ℓ := by
    unfold gibbsSigZ
    exact Finset.sum_pos (fun _ _ => by positivity) (fin_univ_nonempty hq)
  by_cases hx : c r = x
  · subst hx
    have hnone : (if applyDisjointErr c none r = c r then disjointErrSigDist P ℓ none else 0) =
        1 - (P.q : ℝ) * permTestDeltaL P ℓ := by simp [applyDisjointErr, disjointErrSigDist]
    have hr_zero : (∑ p : { a : Fin P.q // a.1 ≠ 0 },
        if c r + p.1 = c r then permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun p _ => ?_)
      have hne : c r + p.1 ≠ c r := by
        intro heq
        have h0 : p.1 = 0 := by rw [hadd_inj] at heq; simpa using heq
        exact p.2 (by rw [h0]; rfl)
      simp [hne]
    rw [hsome_split, hnone, hr_zero, zero_add, hother_r]
    simp only [↓reduceIte]
    have hsum_val : (1 - (P.q : ℝ) * permTestDeltaL P ℓ) +
        ((P.q - 1 : ℕ) : ℝ) * permTestDeltaL P ℓ = 1 - permTestDeltaL P ℓ := by
      have hqm1_eq : ((P.q - 1 : ℕ) : ℝ) = (P.q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
      rw [hqm1_eq]; ring
    rw [hsum_val]
    have hg0 : gibbsSigCenterProb P ℓ (c r) (c r) = gibbsSigProb P ℓ ⟨0, hq⟩ := by
      unfold gibbsSigCenterProb gibbsSigProb gibbsSigCost; simp
    rw [hg0]
    unfold permTestDeltaL; ring
  · have hnone : (if applyDisjointErr c none r = x then disjointErrSigDist P ℓ none else 0) =
        0 := by
      simp [applyDisjointErr, hx]
    have hdiff_ne : (x - c r).1 ≠ 0 := by
      intro h0
      have heq : x - c r = 0 := Fin.ext h0
      exact hx (by rw [sub_eq_zero] at heq; exact heq.symm)
    let aStar : { a : Fin P.q // a.1 ≠ 0 } := ⟨x - c r, hdiff_ne⟩
    have hr_one : (∑ p : { a : Fin P.q // a.1 ≠ 0 },
        if c r + p.1 = x then permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) else 0) =
        permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single aStar]
      · have hmatch : c r + aStar.1 = x := by dsimp [aStar]; ring
        simp [hmatch]
      · intro p _ hpne
        have hne : c r + p.1 ≠ x := by
          intro h; apply hpne; ext; exact congrArg Fin.val ((hadd_inj p.1).mp h)
        simp [hne]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [hsome_split, hnone, zero_add, hr_one, hother_r]
    simp only [hx, ↓reduceIte, add_zero]
    rw [hdp.2.2.2]
    have hnum_pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
      have := P.q_ge_32; exact_mod_cast (by omega : 0 < 2 ^ P.aSig ℓ.1 + P.q - 1)
    have hdiv_eq : (((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ)) /
        ((P.q - 1 : ℕ) : ℝ) = 1 / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := by
      field_simp [hqm1_pos.ne', hnum_pos.ne']
    rw [hdiv_eq]
    unfold gibbsSigCenterProb
    have hne' : x ≠ c r := Ne.symm hx
    simp only [hne', ↓reduceIte]
    have hZ_eq : gibbsSigZ P ℓ =
        ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by
      rw [hdp.2.2.2] at *
      have h1 : permTestDeltaL P ℓ = 1 - 1 / gibbsSigZ P ℓ := by
        unfold permTestDeltaL gibbsSigProb gibbsSigCost; simp
      have heq_rec : 1 - 1 / gibbsSigZ P ℓ =
          ((P.q - 1 : ℕ) : ℝ) / ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) := h1 ▸ hdp.2.2.2
      have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
      have hcast : ((2 ^ P.aSig ℓ.1 + P.q - 1 : ℕ) : ℝ) =
          ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) + ((P.q - 1 : ℕ) : ℝ) := by
        have h1' : 1 ≤ P.q := by omega
        rw [show 2 ^ P.aSig ℓ.1 + P.q - 1 = 2 ^ P.aSig ℓ.1 + (P.q - 1) from by omega]
        push_cast; rfl
      field_simp [hZ_pos.ne', hnum_pos.ne'] at heq_rec
      rw [div_eq_iff h2pos.ne']
      linarith
    rw [hZ_eq, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have h2pos : (0 : ℝ) < ((2 ^ P.aSig ℓ.1 : ℕ) : ℝ) := by positivity
    push_cast
    field_simp [h2pos.ne', hnum_pos.ne']

private lemma distinctTagDist_props (P : CompilerParams) :
    let hT_ge_q : P.q ≤ P.T_tag := by
      have h1 : P.q = 2 ^ P.kPow := rfl
      have h2 : P.kPow < P.q := Nat.lt_pow_self (by norm_num : 1 < 2)
      have h3 : P.q ≤ P.B := by unfold CompilerParams.B; omega
      have h4 : P.kPow ≤ 16 * (P.B + 1) := by omega
      unfold CompilerParams.T_tag
      exact le_trans (by rw [h1]) (Nat.pow_le_pow_right (by norm_num) h4)
    Nonempty (Fin P.q ↪ Fin P.T_tag) ∧
    (0 < Fintype.card (Fin P.q ↪ Fin P.T_tag)) ∧
    let pTag : (Fin P.q ↪ Fin P.T_tag) → ℝ := fun _ =>
      1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ)
    IsProbDist pTag ∧
    (∀ (r : Fin P.q) (t : Fin P.T_tag),
      (∑ f : Fin P.q ↪ Fin P.T_tag, if f r = t then pTag f else 0) = 1 / (P.T_tag : ℝ)) := by
  classical
  have hT_ge_q : P.q ≤ P.T_tag := by
    have h1 : P.q = 2 ^ P.kPow := rfl
    have h2 : P.kPow < P.q := Nat.lt_pow_self (by norm_num : 1 < 2)
    have h3 : P.kPow ≤ 16 * (P.B + 1) := by unfold CompilerParams.B; omega
    unfold CompilerParams.T_tag
    exact le_trans (by rw [h1]) (Nat.pow_le_pow_right (by norm_num) h3)
  let f0 : Fin P.q ↪ Fin P.T_tag :=
    ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hT_ge_q⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hne : Nonempty (Fin P.q ↪ Fin P.T_tag) := ⟨f0⟩
  have hcard_pos : 0 < Fintype.card (Fin P.q ↪ Fin P.T_tag) := Fintype.card_pos_iff.mpr hne
  have hcard_posR : (0 : ℝ) < (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ) :=
    Nat.cast_pos.mpr hcard_pos
  let pTag : (Fin P.q ↪ Fin P.T_tag) → ℝ := fun _ =>
    1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ)
  have hpTag : IsProbDist pTag := ⟨fun _ => by positivity, by
    simp [pTag, hcard_posR.ne']⟩
  refine ⟨hne, hcard_pos, hpTag, fun r t => ?_⟩
  have hconst : ∀ t₁ t₂ : Fin P.T_tag,
      (∑ f : Fin P.q ↪ Fin P.T_tag, if f r = t₁ then pTag f else 0) =
      (∑ f : Fin P.q ↪ Fin P.T_tag, if f r = t₂ then pTag f else 0) := by
    intro t₁ t₂
    let eSwap : (Fin P.q ↪ Fin P.T_tag) ≃ (Fin P.q ↪ Fin P.T_tag) :=
      { toFun := fun f => f.trans (Equiv.swap t₁ t₂).toEmbedding
        invFun := fun f => f.trans (Equiv.swap t₁ t₂).toEmbedding
        left_inv := fun f => by ext x; simp
        right_inv := fun f => by ext x; simp }
    rw [← Fintype.sum_equiv eSwap _ _ (fun f => ?_)]
    have heq : (eSwap f r = t₂) ↔ (f r = t₁) := by
      dsimp [eSwap]
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_comm, Equiv.swap_apply_left]
    simp [heq, pTag]
  have hsum_all : (∑ t' : Fin P.T_tag, ∑ f : Fin P.q ↪ Fin P.T_tag,
      if f r = t' then pTag f else 0) = 1 := by
    rw [Finset.sum_comm]
    have hpt : ∀ f : Fin P.q ↪ Fin P.T_tag,
        (∑ t' : Fin P.T_tag, if f r = t' then pTag f else 0) = pTag f := fun f => by
      simp
    simp_rw [hpt]
    exact hpTag.2
  have hconst_sum : (∑ t' : Fin P.T_tag, ∑ f : Fin P.q ↪ Fin P.T_tag,
      if f r = t' then pTag f else 0) =
      (P.T_tag : ℝ) * ∑ f : Fin P.q ↪ Fin P.T_tag, if f r = t then pTag f else 0 := by
    rw [Finset.sum_congr rfl (fun t' _ => hconst t' t), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
  have hT_posR : (0 : ℝ) < (P.T_tag : ℝ) := Nat.cast_pos.mpr P.T_tag_pos
  rw [hconst_sum] at hsum_all
  exact (eq_one_div_of_mul_eq_one_right (by linarith)).symm ▸ (by
    rw [mul_comm] at hsum_all; exact eq_one_div_of_mul_eq_one_left hsum_all)

private lemma perm_two_coord_offdiag {q : ℕ} (hq : 2 ≤ q) (r0 r1 : Fin q) (hne : r0 ≠ r1) :
    ∀ x x' : Fin q,
      (∑ π : Equiv.Perm (Fin q),
        if π r0 = x ∧ π r1 = x' then 1 / ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0) =
      if x' ≠ x then 1 / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) else 0 := by
  classical
  intro x x'
  have hq_pos : 0 < q := by omega
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin q)) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨Equiv.refl _⟩)
  by_cases hxx' : x' = x
  · subst hxx'
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    refine Finset.sum_eq_zero (fun π _ => ?_)
    have hno : ¬ (π r0 = x' ∧ π r1 = x') := fun h => hne (π.injective (h.1.trans h.2.symm))
    simp [hno]
  · simp only [hne, ne_eq, hxx', not_false_eq_true, ↓reduceIte]
    have hconst : ∀ y y' : Fin q, y' ≠ y →
        (∑ π : Equiv.Perm (Fin q), if π r0 = y ∧ π r1 = y' then (1 : ℝ) else 0) =
        (∑ π : Equiv.Perm (Fin q), if π r0 = x ∧ π r1 = x' then (1 : ℝ) else 0) := by
      intro y y' hyy'
      obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : Equiv.Perm (Fin q), σ y = x ∧ σ y' = x' := by
        let σ₁ := Equiv.swap y x
        let σ₂ := Equiv.swap (σ₁ y') x'
        have h_neq : σ₁ y' ≠ x := fun h => hyy' (σ₁.injective (h.trans (Equiv.swap_apply_left y
            x).symm))
        refine ⟨σ₁.trans σ₂, ?_, ?_⟩
        · simp [σ₁, σ₂, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h_neq
            (fun h => hxx' h.symm)]
        · simp [σ₂, Equiv.swap_apply_left]
      let ePerm : Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin q) :=
        { toFun := fun π => π.trans σ
          invFun := fun π => π.trans σ.symm
          left_inv := fun π => by ext z; simp
          right_inv := fun π => by ext z; simp }
      rw [← Fintype.sum_equiv ePerm _ _ (fun π => ?_)]
      have heq : (ePerm π r0 = x ∧ ePerm π r1 = x') ↔ (π r0 = y ∧ π r1 = y') := by
        dsimp [ePerm]
        rw [← hσ0, ← hσ1]
        exact ⟨fun h => ⟨σ.injective h.1, σ.injective h.2⟩, fun h => ⟨congrArg σ h.1,
            congrArg σ h.2⟩⟩
      simp [heq]
    have hsum_all : (∑ yy' : Fin q × Fin q, if yy'.2 ≠ yy'.1 then
        (∑ π : Equiv.Perm (Fin q), if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
        (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
      rw [Finset.sum_comm]
      have hswap : (∑ π : Equiv.Perm (Fin q), ∑ yy' : Fin q × Fin q,
          if yy'.2 ≠ yy'.1 then (if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
          ∑ π : Equiv.Perm (Fin q), (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun π _ => ?_)
        have hne_π : π r1 ≠ π r0 := π.injective.ne hne.symm
        rw [Finset.sum_eq_single (π r0, π r1)]
        · simp [hne_π]
        · intro yy' _ hneq
          by_cases hcond : yy'.2 ≠ yy'.1
          · have hno : ¬ (π r0 = yy'.1 ∧ π r1 = yy'.2) := fun h => hneq (Prod.ext h.1 h.2)
            simp [hcond, hno]
          · simp [hcond]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hpt : (∑ yy' : Fin q × Fin q, if yy'.2 ≠ yy'.1 then
          (∑ π : Equiv.Perm (Fin q), if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
          ∑ π : Equiv.Perm (Fin q), ∑ yy' : Fin q × Fin q,
            if yy'.2 ≠ yy'.1 then (if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0 := by
        have hite_sum : ∀ yy' : Fin q × Fin q,
            (if yy'.2 ≠ yy'.1 then (∑ π : Equiv.Perm (Fin q),
              if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
            ∑ π : Equiv.Perm (Fin q), if yy'.2 ≠ yy'.1 then
              (if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0 := by
          intro yy'; split_ifs <;> simp
        simp_rw [hite_sum]
        exact Finset.sum_comm
      rw [hpt, hswap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcount_off : (∑ yy' : Fin q × Fin q, if yy'.2 ≠ yy'.1 then
        (∑ π : Equiv.Perm (Fin q), if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
        ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) *
          (∑ π : Equiv.Perm (Fin q), if π r0 = x ∧ π r1 = x' then (1 : ℝ) else 0) := by
      have hpt : ∀ yy' : Fin q × Fin q, (if yy'.2 ≠ yy'.1 then
          (∑ π : Equiv.Perm (Fin q), if π r0 = yy'.1 ∧ π r1 = yy'.2 then (1 : ℝ) else 0) else 0) =
          (if yy'.2 ≠ yy'.1 then (1 : ℝ) else 0) *
            (∑ π : Equiv.Perm (Fin q), if π r0 = x ∧ π r1 = x' then (1 : ℝ) else 0) := fun yy' => by
        by_cases h : yy'.2 ≠ yy'.1
        · simp [h, hconst yy'.1 yy'.2 h]
        · simp [h]
      rw [Finset.sum_congr rfl (fun yy' _ => hpt yy'), ← Finset.sum_mul]
      congr 1
      rw [Fintype.sum_prod_type]
      have hinner : ∀ y : Fin q, (∑ y' : Fin q, if y' ≠ y then (1 : ℝ) else 0) = ((q -
          1 : ℕ) : ℝ) :=
        fun y => by
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun y' : Fin q => y' ≠ y) = Finset.univ.erase y := by
            ext z; simp
          rw [hf, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_fin,
            nsmul_eq_mul, mul_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hq_posR : (0 : ℝ) < (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
      exact mul_pos h1 h2
    have hrew : (∑ π : Equiv.Perm (Fin q),
        if π r0 = x ∧ π r1 = x' then 1 / ((Fintype.card (Equiv.Perm (Fin q)) : ℕ) : ℝ) else 0) =
        (∑ π : Equiv.Perm (Fin q), if π r0 = x ∧ π r1 = x' then (1 : ℝ) else 0) /
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
      rw [finset_sum_div]
      refine Finset.sum_congr rfl (fun π _ => by split_ifs <;> simp)
    rw [hrew, div_eq_div_iff hcard_pos.ne' hq_posR.ne', one_mul]
    linarith [hsum_all, hcount_off]

private lemma V_empQ_pure_latin_and_err {q : ℕ} (hq : 32 ≤ q) (vals : Fin q → Fin q) :
    let hq0 : 0 < q := by omega
    (isPureTuple q hq0 vals = true → V_empQ q vals = 0 ∧
      isNearPrototypeQ q vals = true ∧ F_empQ q vals = 0) ∧
    (isLatinTuple q vals = true → V_empQ q vals = -(1 : ℚ) / (q : ℚ) ∧
      isNearPrototypeQ q vals = true ∧ F_empQ q vals = 1) ∧
    (isLatinTuple q vals = false → 0 ≤ V_empQ q vals) ∧
    (∀ (r : Fin q) (v : Fin q),
      let vals' := fun r' => if r' = r then v else vals r'
      (V_empQ q vals - (1 : ℚ) / (q : ℚ) ≤ V_empQ q vals' ∧
        V_empQ q vals' ≤ V_empQ q vals + (1 : ℚ) / (q : ℚ)) ∧
      (isPureTuple q hq0 vals = true → v ≠ vals r →
        V_empQ q vals' = (1 : ℚ) / (q : ℚ) ∧
        isNearPrototypeQ q vals' = true ∧ F_empQ q vals' = 0) ∧
      (isLatinTuple q vals = true → v ≠ vals r →
        V_empQ q vals' = 0 ∧
        isNearPrototypeQ q vals' = true ∧ F_empQ q vals' = 1)) := by
  intro hq0
  have hqR : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq0
  have hq32R : (32 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hpure : isPureTuple q hq0 vals = true → V_empQ q vals = 0 ∧
      isNearPrototypeQ q vals = true ∧ F_empQ q vals = 0 := by
    intro hp
    have hconst : ∀ r : Fin q, vals r = vals ⟨0, hq0⟩ := by
      unfold isPureTuple at hp; exact of_decide_eq_true hp
    let c0 := vals ⟨0, hq0⟩
    have hcnt0 : empiricalCounts q vals c0 = q := by
      unfold empiricalCounts
      have hf : Finset.univ.filter (fun t : Fin q => vals t = c0) = Finset.univ := by
        ext t; simp [hconst t, c0]
      rw [hf, Finset.card_univ, Fintype.card_fin]
    have hcnt_other : ∀ x : Fin q, x ≠ c0 → empiricalCounts q vals x = 0 := fun x hx => by
      unfold empiricalCounts
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _; simp [hconst t, c0, hx.symm]
    have hmaxC : Finset.univ.sup (empiricalCounts q vals) = q := by
      apply le_antisymm
      · refine Finset.sup_le (fun x _ => ?_)
        by_cases hx : x = c0
        · rw [hx, hcnt0]
        · rw [hcnt_other x hx]; exact Nat.zero_le _
      · exact hcnt0 ▸ Finset.le_sup (Finset.mem_univ c0)
    have hdU : dU_empQ q vals = ((q - 1 : ℕ) : ℚ) / (q : ℚ) := by
      unfold dU_empQ
      have hsum : ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) = 2 * (q - 1) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0), hcnt0]
        have he1 : Int.natAbs ((q : ℤ) - 1) = q - 1 := by omega
        have he2 : ∑ x ∈ Finset.univ.erase c0, Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) =
            q - 1 := by
          have hpt : ∀ x ∈ Finset.univ.erase c0,
              Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) = 1 := fun x hx => by
            rw [hcnt_other x (Finset.mem_erase.mp hx).1]; norm_num
          rw [Finset.sum_congr rfl hpt, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_fin, nsmul_eq_mul, mul_one]
        omega
      rw [hsum]; push_cast; field [hqR.ne']
    have hdU_cast : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
    have hV : V_empQ q vals = 0 := by
      unfold V_empQ; rw [hmaxC, hdU, hdU_cast]
      have h1 : 1 - (q : ℚ) / (q : ℚ) = 0 := by field [hqR.ne']
      have h2 : 0 ≤ ((q : ℚ) - 1) / (q : ℚ) - 1 / (q : ℚ) := by
        rw [← sub_div]; exact div_nonneg (by linarith) hqR.le
      rw [h1, min_eq_left h2]
    have hnear : isNearPrototypeQ q vals = true := by
      unfold isNearPrototypeQ; rw [hmaxC]; simp
    have hF : F_empQ q vals = 0 := by
      unfold F_empQ; rw [hdU, hdU_cast]
      have hneg : 2 - 4 * (((q : ℚ) - 1) / (q : ℚ)) ≤ 0 := by
        rw [div_eq_mul_inv]; nlinarith [inv_mul_cancel₀ hqR.ne']
      rw [max_eq_left hneg, min_eq_right zero_le_one]
    exact ⟨hV, hnear, hF⟩
  have hlatin : isLatinTuple q vals = true → V_empQ q vals = -(1 : ℚ) / (q : ℚ) ∧
      isNearPrototypeQ q vals = true ∧ F_empQ q vals = 1 := by
    intro hl
    have hsurj : ∀ x : Fin q, ∃ r : Fin q, vals r = x := by
      unfold isLatinTuple at hl; exact of_decide_eq_true hl
    have hbij : Function.Bijective vals := Finite.surjective_iff_bijective.mp hsurj
    have hcnt : ∀ x : Fin q, empiricalCounts q vals x = 1 := fun x => by
      obtain ⟨r, hr⟩ := hsurj x
      unfold empiricalCounts
      have hf : Finset.univ.filter (fun t : Fin q => vals t = x) = {r} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ht => hbij.1 (ht.trans hr.symm), fun ht => ht ▸ hr⟩
      rw [hf, Finset.card_singleton]
    have hmaxC : Finset.univ.sup (empiricalCounts q vals) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le (fun x _ => by rw [hcnt x])
      · exact hcnt ⟨0, hq0⟩ ▸ Finset.le_sup (Finset.mem_univ ⟨0, hq0⟩)
    have hdU : dU_empQ q vals = 0 := by
      unfold dU_empQ
      have hsum : ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [hcnt x]; norm_num)
      rw [hsum]; simp
    have hV : V_empQ q vals = -(1 : ℚ) / (q : ℚ) := by
      unfold V_empQ; rw [hmaxC, hdU]
      have h1 : -(1 : ℚ) / (q : ℚ) ≤ 1 - (1 : ℚ) / (q : ℚ) := by
        have : 0 ≤ (1 : ℚ) / (q : ℚ) := by positivity
        linarith
      rw [zero_sub]; exact min_eq_right (by linarith)
    have hnear : isNearPrototypeQ q vals = true := by
      unfold isNearPrototypeQ; rw [hdU]; simp [hqR.le]
    have hF : F_empQ q vals = 1 := by
      unfold F_empQ; rw [hdU]; norm_num
    exact ⟨hV, hnear, hF⟩
  have hnonlatin : isLatinTuple q vals = false → 0 ≤ V_empQ q vals := by
    intro hnl
    have hnot : ¬ ∀ x : Fin q, ∃ r : Fin q, vals r = x := by
      intro h; exact absurd (decide_eq_true h : isLatinTuple q vals = true) (by rw [hnl]; decide)
    have hex0 : ∃ x0 : Fin q, empiricalCounts q vals x0 = 0 := by
      by_contra hall
      apply hnot; intro x
      have hne0 : empiricalCounts q vals x ≠ 0 := fun h => hall ⟨x, h⟩
      unfold empiricalCounts at hne0
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      exact ⟨r, (Finset.mem_filter.mp hr).2⟩
    obtain ⟨x0, hx0⟩ := hex0
    have hex2 : ∃ x2 : Fin q, 2 ≤ empiricalCounts q vals x2 := by
      by_contra hlt
      have hle1 : ∀ x : Fin q, empiricalCounts q vals x ≤ 1 := fun x => by
        by_contra h; exact hlt ⟨x, by omega⟩
      have hsum_lt : ∑ x : Fin q, empiricalCounts q vals x < q := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0), hx0, zero_add]
        have hle : ∑ x ∈ Finset.univ.erase x0, empiricalCounts q vals x ≤ q - 1 := by
          calc
            _ ≤ ∑ _x ∈ Finset.univ.erase x0, 1 := Finset.sum_le_sum (fun x _ => hle1 x)
            _ = q - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ x0)]
        omega
      linarith [empiricalCounts_sum q vals]
    obtain ⟨x2, hx2⟩ := hex2
    have hmax_le_q : Finset.univ.sup (empiricalCounts q vals) ≤ q := by
      refine Finset.sup_le (fun x _ => ?_)
      have hle := empiricalCounts_sum q vals
      have := Finset.single_le_sum (f := empiricalCounts q vals) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
      linarith
    have hsum_abs_ge2 : 2 ≤ ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) := by
      have hne02 : x0 ≠ x2 := fun h => by rw [h, hx0] at hx2; omega
      have hpair := Finset.add_sum_erase Finset.univ
        (fun x => Int.natAbs ((empiricalCounts q vals x : ℤ) - 1)) (Finset.mem_univ x0)
      have hmem2 : x2 ∈ Finset.univ.erase x0 := Finset.mem_erase.mpr ⟨hne02.symm, Finset.mem_univ _⟩
      have ht0 : Int.natAbs ((empiricalCounts q vals x0 : ℤ) - 1) = 1 := by rw [hx0]; norm_num
      have ht2 : 1 ≤ Int.natAbs ((empiricalCounts q vals x2 : ℤ) - 1) := by omega
      have hle2 := Finset.single_le_sum (f := fun x => Int.natAbs ((empiricalCounts q vals x : ℤ) -
          1))
        (fun _ _ => Nat.zero_le _) hmem2
      omega
    have hdU_ge : (1 : ℚ) / (q : ℚ) ≤ dU_empQ q vals := by
      unfold dU_empQ
      have hcast : (2 : ℚ) ≤ (∑ x : Fin q, Int.natAbs ((empiricalCounts q vals x : ℤ) -
          1) : ℚ) := by
        exact_mod_cast hsum_abs_ge2
      rw [div_le_div_iff₀ hqR (by positivity : (0 : ℚ) < 2 * (q : ℚ))]
      nlinarith
    have hmax_le_qR : ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) ≤ (q : ℚ) := by
      exact_mod_cast hmax_le_q
    unfold V_empQ
    exact le_min (sub_nonneg.mpr ((div_le_one hqR).mpr hmax_le_qR)) (sub_nonneg.mpr hdU_ge)
  have herr_all : ∀ (r : Fin q) (v : Fin q),
      let vals' := fun r' => if r' = r then v else vals r'
      (V_empQ q vals - (1 : ℚ) / (q : ℚ) ≤ V_empQ q vals' ∧
        V_empQ q vals' ≤ V_empQ q vals + (1 : ℚ) / (q : ℚ)) ∧
      (isPureTuple q hq0 vals = true → v ≠ vals r →
        V_empQ q vals' = (1 : ℚ) / (q : ℚ) ∧
        isNearPrototypeQ q vals' = true ∧ F_empQ q vals' = 0) ∧
      (isLatinTuple q vals = true → v ≠ vals r →
        V_empQ q vals' = 0 ∧
        isNearPrototypeQ q vals' = true ∧ F_empQ q vals' = 1) := by
    intro r v vals'
    have hcnt_rel : ∀ x : Fin q,
        Int.natAbs ((empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ)) ≤ 1 ∧
        (empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ) =
          (if v = x then 1 else 0) - (if vals r = x then 1 else 0) := by
      intro x
      unfold empiricalCounts
      have hsplit1 := Finset.add_sum_erase Finset.univ
        (fun t : Fin q => if vals' t = x then (1 : ℤ) else 0) (Finset.mem_univ r)
      have hsplit2 := Finset.add_sum_erase Finset.univ
        (fun t : Fin q => if vals t = x then (1 : ℤ) else 0) (Finset.mem_univ r)
      have hrest : ∑ t ∈ Finset.univ.erase r, (if vals' t = x then (1 : ℤ) else 0) =
          ∑ t ∈ Finset.univ.erase r, (if vals t = x then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl (fun t ht => by simp [vals', (Finset.mem_erase.mp ht).1])
      have hc1 : (Finset.univ.filter (fun t : Fin q => vals' t = x)).card =
          ∑ t : Fin q, if vals' t = x then 1 else 0 := by
        rw [Finset.card_filter]
      have hc2 : (Finset.univ.filter (fun t : Fin q => vals t = x)).card =
          ∑ t : Fin q, if vals t = x then 1 else 0 := by
        rw [Finset.card_filter]
      have hr' : vals' r = v := by simp [vals']
      have heq_z : (empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ) =
          (if v = x then 1 else 0) - (if vals r = x then 1 else 0) := by
        unfold empiricalCounts
        rw [hc1, hc2]; push_cast
        rw [← hsplit1, ← hsplit2, hrest, hr']; ring
      refine ⟨by rw [heq_z]; split_ifs <;> decide, heq_z⟩
    have hmax_diff : (Finset.univ.sup (empiricalCounts q vals') : ℤ) -
        (Finset.univ.sup (empiricalCounts q vals) : ℤ) ≤ 1 ∧
        (Finset.univ.sup (empiricalCounts q vals) : ℤ) -
        (Finset.univ.sup (empiricalCounts q vals') : ℤ) ≤ 1 := by
      have hsup_le1 : Finset.univ.sup (empiricalCounts q vals') ≤
          Finset.univ.sup (empiricalCounts q vals) + 1 := by
        refine Finset.sup_le (fun x _ => ?_)
        have hx1 := (hcnt_rel x).1
        have hle : empiricalCounts q vals x ≤ Finset.univ.sup (empiricalCounts q vals) :=
          Finset.le_sup (Finset.mem_univ x)
        omega
      have hsup_le2 : Finset.univ.sup (empiricalCounts q vals) ≤
          Finset.univ.sup (empiricalCounts q vals') + 1 := by
        refine Finset.sup_le (fun x _ => ?_)
        have hx1 := (hcnt_rel x).1
        have hle : empiricalCounts q vals' x ≤ Finset.univ.sup (empiricalCounts q vals') :=
          Finset.le_sup (Finset.mem_univ x)
        omega
      omega
    have hdU_diff : |dU_empQ q vals' - dU_empQ q vals| ≤ (1 : ℚ) / (q : ℚ) := by
      unfold dU_empQ
      have hsum_diff : Int.natAbs ((∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals' x : ℤ) -
          1) : ℤ)) -
          ∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ)) ≤ 2 := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ x : Fin q,
            Int.natAbs ((Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ) -
              (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ)) ≤
            if x = v ∨ x = vals r then
              Int.natAbs ((empiricalCounts q vals' x : ℤ) - (empiricalCounts q vals x : ℤ))
            else 0 := fun x => by
          have h2 := (hcnt_rel x).2
          by_cases hx : x = v ∨ x = vals r
          · simp only [hx, ↓reduceIte]; omega
          · have h0 : (empiricalCounts q vals' x : ℤ) = (empiricalCounts q vals x : ℤ) := by
              have hnv : v ≠ x := fun h => hx (Or.inl h.symm)
              have hnr : vals r ≠ x := fun h => hx (Or.inr h.symm)
              simp [hnv, hnr] at h2; omega
            simp [hx, h0]
        have htri := Finset.abs_sum_le_sum_abs
          (fun x : Fin q => (Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ) -
            (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ)) Finset.univ
        have hsum_le2 : (∑ x : Fin q, |((Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ) -
            (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ))|) ≤ 2 := by
          have hle_pt : ∀ x : Fin q,
              |((Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ) -
                (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ))| ≤
              ((if x = v then (1 : ℤ) else 0) + (if x = vals r then (1 : ℤ) else 0)) := fun x => by
            have h2 := (hcnt_rel x).2
            by_cases hv : v = x <;> by_cases hr : vals r = x
            · simp only [hv, hr, ↓reduceIte] at h2 ⊢; omega
            · have hrx : x ≠ vals r := fun h => hr h.symm
              simp only [hv, hr, hrx, ↓reduceIte] at h2 ⊢; omega
            · have hvx : x ≠ v := fun h => hv h.symm
              simp only [hv, hvx, hr, ↓reduceIte] at h2 ⊢; omega
            · have hvx : x ≠ v := fun h => hv h.symm
              have hrx : x ≠ vals r := fun h => hr h.symm
              simp only [hv, hvx, hr, hrx, ↓reduceIte] at h2 ⊢; omega
          calc
            ∑ x : Fin q, _ ≤ ∑ x : Fin q,
                ((if x = v then (1 : ℤ) else 0) + (if x = vals r then (1 : ℤ) else 0)) :=
              Finset.sum_le_sum (fun x _ => hle_pt x)
            _ = 2 := by simp [Finset.sum_add_distrib]
        omega
      have hdiff_q : dU_empQ q vals' - dU_empQ q vals =
          (((∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ)) -
            ∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ)) : ℚ) /
            (2 * (q : ℚ)) := by
        unfold dU_empQ; push_cast; ring
      have hq_abs : |((∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) : ℤ)) -
          ∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ) : ℚ)| ≤ 2 := by
        exact_mod_cast (show |((∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals' x : ℤ) -
            1) : ℤ)) -
          ∑ x : Fin q, (Int.natAbs ((empiricalCounts q vals x : ℤ) - 1) : ℤ))| ≤ 2 from by omega)
      rw [hdiff_q, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 * (q : ℚ)),
        div_le_div_iff₀ (by positivity) hqR]
      linarith
    have hV_lip : V_empQ q vals - (1 : ℚ) / (q : ℚ) ≤ V_empQ q vals' ∧
        V_empQ q vals' ≤ V_empQ q vals + (1 : ℚ) / (q : ℚ) := by
      have hm1 : (1 - (Finset.univ.sup (empiricalCounts q vals) : ℚ) / (q : ℚ)) - (1 : ℚ) /
          (q : ℚ) ≤
          1 - (Finset.univ.sup (empiricalCounts q vals') : ℚ) / (q : ℚ) := by
        have h1 : ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℚ) ≤
            ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) + 1 := by
          exact_mod_cast (by omega : Finset.univ.sup (empiricalCounts q vals') ≤
            Finset.univ.sup (empiricalCounts q vals) + 1)
        have hdiv : ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℚ) / (q : ℚ) ≤
            ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) / (q : ℚ) +
              (1 : ℚ) / (q : ℚ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right h1 hqR.le
        linarith
      have hm2 : 1 - (Finset.univ.sup (empiricalCounts q vals') : ℚ) / (q : ℚ) ≤
          (1 - (Finset.univ.sup (empiricalCounts q vals) : ℚ) / (q : ℚ)) + (1 : ℚ) / (q : ℚ) := by
        have h1 : ((Finset.univ.sup (empiricalCounts q vals) : ℕ) : ℚ) ≤
            ((Finset.univ.sup (empiricalCounts q vals') : ℕ) : ℚ) + 1 := by
          exact_mod_cast (by omega : Finset.univ.sup (empiricalCounts q vals) ≤
            Finset.univ.sup (empiricalCounts q vals') + 1)
        nlinarith [div_le_div_iff_of_pos_right hqR |>.mpr h1]
      rw [abs_le] at hdU_diff
      unfold V_empQ
      constructor
      · refine le_min ?_ ?_
        · exact le_trans (sub_le_sub_right (min_le_left _ _) _) hm1
        · exact le_trans (sub_le_sub_right (min_le_right _ _) _) (by linarith)
      · exact min_le_min hm2 (by linarith)
    refine ⟨hV_lip, ?_, ?_⟩
    · intro hp hne
      have hconst : ∀ r' : Fin q, vals r' = vals ⟨0, hq0⟩ := by
        unfold isPureTuple at hp; exact of_decide_eq_true hp
      let c0 := vals r
      have hvals_c0 : ∀ r', vals r' = c0 := fun r' => (hconst r').trans (hconst r).symm
      have hcnt_c0 : empiricalCounts q vals' c0 = q - 1 := by
        unfold empiricalCounts
        have hf : Finset.univ.filter (fun t : Fin q => vals' t = c0) = Finset.univ.erase r := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, vals']
          by_cases ht : t = r
          · subst ht; simp [hne, c0]
          · simp [ht, hvals_c0 t, c0]
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
      have hcnt_v : empiricalCounts q vals' v = 1 := by
        unfold empiricalCounts
        have hf : Finset.univ.filter (fun t : Fin q => vals' t = v) = {r} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, vals']
          by_cases ht : t = r
          · subst ht; simp
          · simp [ht, hvals_c0 t, c0, hne.symm]
        rw [hf, Finset.card_singleton]
      have hcnt_0 : ∀ x : Fin q, x ≠ c0 → x ≠ v → empiricalCounts q vals' x =
          0 := fun x hx1 hx2 => by
        unfold empiricalCounts
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _
        dsimp [vals']
        split_ifs with ht
        · exact hx2.symm
        · rw [hvals_c0 t]; exact hx1.symm
      have hmaxC : Finset.univ.sup (empiricalCounts q vals') = q - 1 := by
        apply le_antisymm
        · refine Finset.sup_le (fun x _ => ?_)
          by_cases hx1 : x = c0
          · rw [hx1, hcnt_c0]
          · by_cases hx2 : x = v
            · rw [hx2, hcnt_v]; omega
            · rw [hcnt_0 x hx1 hx2]; omega
        · exact hcnt_c0 ▸ Finset.le_sup (Finset.mem_univ c0)
      have hdU : dU_empQ q vals' = ((q - 2 : ℕ) : ℚ) / (q : ℚ) := by
        unfold dU_empQ
        have hsum : ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) =
            2 * (q - 2) := by
          have hne_cv : c0 ≠ v := hne.symm
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0),
            ← Finset.add_sum_erase (Finset.univ.erase c0) _
              (Finset.mem_erase.mpr ⟨hne_cv.symm, Finset.mem_univ _⟩), hcnt_c0, hcnt_v]
          have hrest : ∑ x ∈ (Finset.univ.erase c0).erase v,
              Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) = q - 2 := by
            have hpt : ∀ x ∈ (Finset.univ.erase c0).erase v,
                Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) = 1 := fun x hx => by
              have hx2 : x ≠ v := (Finset.mem_erase.mp hx).1
              have hx1 : x ≠ c0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              rw [hcnt_0 x hx1 hx2]; norm_num
            rw [Finset.sum_congr rfl hpt, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_cv.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_fin, nsmul_eq_mul, mul_one]
          omega
        rw [hsum]; push_cast; field [hqR.ne']
      have hc1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
      have hc2 : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ q)]; push_cast; ring
      have hV : V_empQ q vals' = 1 / (q : ℚ) := by
        unfold V_empQ; rw [hmaxC, hdU, hc1, hc2]
        have h1 : 1 - ((q : ℚ) - 1) / (q : ℚ) = 1 / (q : ℚ) := by field [hqR.ne']
        have h2 : 1 / (q : ℚ) ≤ ((q : ℚ) - 2) / (q : ℚ) - 1 / (q : ℚ) := by
          rw [div_le_div_iff₀] at * <;> nlinarith [show ((q : ℚ) - 2) / (q : ℚ) - 1 / (q : ℚ) =
            ((q : ℚ) - 3) / (q : ℚ) from by ring]
        rw [h1, min_eq_left h2]
      have hnear : isNearPrototypeQ q vals' = true := by
        unfold isNearPrototypeQ; rw [hmaxC]; simp
      have hF : F_empQ q vals' = 0 := by
        unfold F_empQ; rw [hdU, hc2]
        have hneg : 2 - 4 * (((q : ℚ) - 2) / (q : ℚ)) ≤ 0 := by
          rw [div_eq_mul_inv]; nlinarith [inv_mul_cancel₀ hqR.ne']
        rw [max_eq_left hneg, min_eq_right zero_le_one]
      exact ⟨hV, hnear, hF⟩
    · intro hl hne
      have hsurj : ∀ x : Fin q, ∃ r' : Fin q, vals r' = x := by
        unfold isLatinTuple at hl; exact of_decide_eq_true hl
      have hbij : Function.Bijective vals := Finite.surjective_iff_bijective.mp hsurj
      have hcnt_orig : ∀ x : Fin q, empiricalCounts q vals x = 1 := fun x => by
        obtain ⟨r', hr'⟩ := hsurj x
        unfold empiricalCounts
        have hf : Finset.univ.filter (fun t : Fin q => vals t = x) = {r'} := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ht => hbij.1 (ht.trans hr'.symm), fun ht => ht ▸ hr'⟩
        rw [hf, Finset.card_singleton]
      have hcnt_v : empiricalCounts q vals' v = 2 := by
        have h2 := (hcnt_rel v).2
        have h1 : empiricalCounts q vals v = 1 := hcnt_orig v
        simp [hne] at h2; omega
      have hcnt_r : empiricalCounts q vals' (vals r) = 0 := by
        have h2 := (hcnt_rel (vals r)).2
        have h1 : empiricalCounts q vals (vals r) = 1 := hcnt_orig (vals r)
        simp [hne.symm] at h2; omega
      have hcnt_o : ∀ x : Fin q, x ≠ v → x ≠ vals r → empiricalCounts q vals' x = 1 :=
        fun x hx1 hx2 => by
          have h2 := (hcnt_rel x).2
          have h1 : empiricalCounts q vals x = 1 := hcnt_orig x
          simp [hx1.symm, hx2.symm] at h2; omega
      have hmaxC : Finset.univ.sup (empiricalCounts q vals') = 2 := by
        apply le_antisymm
        · refine Finset.sup_le (fun x _ => ?_)
          by_cases hx1 : x = v
          · rw [hx1, hcnt_v]
          · by_cases hx2 : x = vals r
            · rw [hx2, hcnt_r]; norm_num
            · rw [hcnt_o x hx1 hx2]; norm_num
        · exact hcnt_v ▸ Finset.le_sup (Finset.mem_univ v)
      have hdU : dU_empQ q vals' = (1 : ℚ) / (q : ℚ) := by
        unfold dU_empQ
        have hsum : ∑ x : Fin q, Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) = 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
            ← Finset.add_sum_erase (Finset.univ.erase v) _
              (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩), hcnt_v, hcnt_r]
          have hrest : ∑ x ∈ (Finset.univ.erase v).erase (vals r),
              Int.natAbs ((empiricalCounts q vals' x : ℤ) - 1) = 0 :=
            Finset.sum_eq_zero (fun x hx => by
              have hx2 : x ≠ vals r := (Finset.mem_erase.mp hx).1
              have hx1 : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              rw [hcnt_o x hx1 hx2]; norm_num)
          rw [hrest]; norm_num
        rw [hsum]; push_cast; field [hqR.ne']
      have hV : V_empQ q vals' = 0 := by
        unfold V_empQ; rw [hmaxC, hdU, sub_self]
        have h0 : 0 ≤ 1 - (2 : ℚ) / (q : ℚ) := by
          rw [sub_nonneg, div_le_one hqR]; linarith
        exact min_eq_right h0
      have hnear : isNearPrototypeQ q vals' = true := by
        unfold isNearPrototypeQ; rw [hdU]; simp
      have hF : F_empQ q vals' = 1 := by
        unfold F_empQ; rw [hdU]
        have hge : 1 ≤ 2 - 4 * ((1 : ℚ) / (q : ℚ)) := by
          rw [one_div]; nlinarith [inv_mul_cancel₀ hqR.ne']
        rw [max_eq_right (by linarith), min_eq_left hge]
      exact ⟨hV, hnear, hF⟩
  exact ⟨hpure, hlatin, hnonlatin, herr_all⟩

def ProbeNoiseSpace (P : CompilerParams) : Type :=
  (Fin P.lSig → DisjointErrIdx P.q) × (Fin P.q ↪ Fin P.T_tag)

noncomputable def probeNoiseProb (P : CompilerParams) (η : ProbeNoiseSpace P) : ℝ :=
  (∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (η.1 ℓ)) *
    (1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ))

def probeNoiseTuple (P : CompilerParams) (rawRow : Fin P.q → Fin 4 → Fin P.q)
    (C_sig : Fin P.lSig → Fin P.q → Fin P.q) (η : ProbeNoiseSpace P) : Fin P.q → Fin P.M0 :=
  fun r => mainIdxEncode P (rawRow r) (fun ℓ => applyDisjointErr (C_sig ℓ) (η.1 ℓ) r) (η.2 r)

private lemma probeNoiseProb_props (P : CompilerParams)
    (rawRow : Fin P.q → Fin 4 → Fin P.q) (C_sig : Fin P.lSig → Fin P.q → Fin P.q) :
    IsProbDist (probeNoiseProb P) ∧
    (∀ (ℓ0 : Fin P.lSig) (idx0 : DisjointErrIdx P.q),
      (∑ η : ProbeNoiseSpace P, if η.1 ℓ0 = idx0 then probeNoiseProb P η else 0) =
      disjointErrSigDist P ℓ0 idx0) ∧
    (∀ (r : Fin P.q) (sig : Fin P.lSig → Fin P.q) (t : Fin P.T_tag),
      (∑ η : ProbeNoiseSpace P,
        if (fun ℓ => applyDisjointErr (C_sig ℓ) (η.1 ℓ) r) = sig ∧ η.2 r = t
        then probeNoiseProb P η else 0) =
      (∏ ℓ : Fin P.lSig, gibbsSigCenterProb P ℓ (C_sig ℓ r) (sig ℓ)) * (1 / (P.T_tag : ℝ))) := by
  have hdt := distinctTagDist_props P
  have hcard_pos : 0 < Fintype.card (Fin P.q ↪ Fin P.T_tag) := hdt.2.1
  have hcard_posR : (0 : ℝ) < (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ) :=
    Nat.cast_pos.mpr hcard_pos
  have hpi_prob := prod_pi_isProbDist (fun _ : Fin P.lSig => DisjointErrIdx P.q)
    (disjointErrSigDist P) (fun ℓ => (disjointErrSigDist_props P ℓ).1)
  have hpTag : IsProbDist (fun _ : Fin P.q ↪ Fin P.T_tag =>
      1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ)) := hdt.2.2.1
  have hprob : IsProbDist (probeNoiseProb P) := by
    refine ⟨fun η => mul_nonneg (hpi_prob.1 η.1) (hpTag.1 η.2), ?_⟩
    unfold probeNoiseProb
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hpTag.2, mul_one]
    exact hpi_prob.2
  refine ⟨hprob, ?_, ?_⟩
  · intro ℓ0 idx0
    unfold probeNoiseProb
    rw [Fintype.sum_prod_type]
    have hsplit : (∑ e : Fin P.lSig → DisjointErrIdx P.q, ∑ t : Fin P.q ↪ Fin P.T_tag,
        if e ℓ0 = idx0 then (∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (e ℓ)) *
          (1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ)) else 0) =
        ∑ e : Fin P.lSig → DisjointErrIdx P.q,
          if e ℓ0 = idx0 then ∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (e ℓ) else 0 := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases he : e ℓ0 = idx0
      · simp only [he, ↓reduceIte, ← Finset.mul_sum, hpTag.2, mul_one]
      · simp [he]
    rw [hsplit]
    exact prod_pi_eval_marginal (fun _ : Fin P.lSig => DisjointErrIdx P.q)
      (disjointErrSigDist P) (fun ℓ => (disjointErrSigDist_props P ℓ).1) ℓ0 idx0
  · intro r sig t
    unfold probeNoiseProb
    rw [Fintype.sum_prod_type]
    have hfactor : (∑ e : Fin P.lSig → DisjointErrIdx P.q, ∑ f : Fin P.q ↪ Fin P.T_tag,
        if (fun ℓ => applyDisjointErr (C_sig ℓ) (e ℓ) r) = sig ∧ f r = t then
          (∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (e ℓ)) *
            (1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ))
        else 0) =
        (∑ e : Fin P.lSig → DisjointErrIdx P.q,
          if (fun ℓ => applyDisjointErr (C_sig ℓ) (e ℓ) r) = sig then
            ∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (e ℓ) else 0) *
        (∑ f : Fin P.q ↪ Fin P.T_tag,
          if f r = t then 1 / (Fintype.card (Fin P.q ↪ Fin P.T_tag) : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases he : (fun ℓ => applyDisjointErr (C_sig ℓ) (e ℓ) r) = sig
      · simp only [he, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun f _ => by split_ifs <;> ring)
      · simp [he]
    rw [hfactor, hdt.2.2.2 r t]
    congr 1
    have hpi_sum := (Fintype.prod_sum (fun ℓ (idx : DisjointErrIdx P.q) =>
      if applyDisjointErr (C_sig ℓ) idx r = sig ℓ then disjointErrSigDist P ℓ idx else 0)).symm
    have hlhs_eq : (∑ e : Fin P.lSig → DisjointErrIdx P.q,
        if (fun ℓ => applyDisjointErr (C_sig ℓ) (e ℓ) r) = sig then
          ∏ ℓ : Fin P.lSig, disjointErrSigDist P ℓ (e ℓ) else 0) =
        ∑ e : Fin P.lSig → DisjointErrIdx P.q, ∏ ℓ : Fin P.lSig,
          if applyDisjointErr (C_sig ℓ) (e ℓ) r =
              sig ℓ then disjointErrSigDist P ℓ (e ℓ) else 0 := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases he : (fun ℓ => applyDisjointErr (C_sig ℓ) (e ℓ) r) = sig
      · simp only [he, ↓reduceIte]
        refine Finset.prod_congr rfl (fun ℓ _ => ?_)
        have hℓ : applyDisjointErr (C_sig ℓ) (e ℓ) r = sig ℓ := congrFun he ℓ
        simp [hℓ]
      · simp only [he, ↓reduceIte]
        have hex : ∃ ℓ0 : Fin P.lSig, applyDisjointErr (C_sig ℓ0) (e ℓ0) r ≠ sig ℓ0 := by
          by_contra hall
          apply he; funext ℓ; by_contra hne; exact hall ⟨ℓ, hne⟩
        obtain ⟨ℓ0, hℓ0⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ ℓ0) ?_
        simp [hℓ0]
    rw [hlhs_eq, ← hpi_sum]
    refine Finset.prod_congr rfl (fun ℓ _ => (disjointErrSigDist_props P ℓ).2 (C_sig ℓ) r (sig ℓ))

private lemma probeHeightQ_disjoint_err_lower (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T) (hr : P.numRels =
        (opRelList T).length)
    (rawRow : Fin P.q → Fin 4 → Fin P.q) (C_sig : Fin P.lSig → Fin P.q → Fin P.q)
    (hraw_valid : ∀ s : Fin 4,
      isPureTuple P.q (lt_of_lt_of_le (by norm_num) P.q_ge_32) (fun r => rawRow r s) = true ∨
      isLatinTuple P.q (fun r => rawRow r s) = true) :
    let xs := probeNoiseTuple P rawRow C_sig
    (∀ η : ProbeNoiseSpace P, isValidProbe P (xs η) = true) ∧
    (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
      ((probeHeightQ T P (xs η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
      (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) +
      (P.eps : ℝ) * ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (probePsiQ T P (xs η) : ℝ) ∧
    ((∀ s : Fin 4, isLatinTuple P.q (fun r => rawRow r s) = true) →
      0 ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (xs η) : ℝ) - ((P.B : ℝ) + permTestDs P))) := by
  intro xs
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hq32 := P.q_ge_32
  have hpn := probeNoiseProb_props P rawRow C_sig
  have hvalid : ∀ η : ProbeNoiseSpace P, isValidProbe P (xs η) = true := by
    intro η
    unfold isValidProbe
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro r1 r2 htag
      have h1 := mainTag_mainIdxEncode P (rawRow r1)
        (fun ℓ => applyDisjointErr (C_sig ℓ) (η.1 ℓ) r1) (η.2 r1)
      have h2 := mainTag_mainIdxEncode P (rawRow r2)
        (fun ℓ => applyDisjointErr (C_sig ℓ) (η.1 ℓ) r2) (η.2 r2)
      dsimp [xs, probeNoiseTuple] at htag
      rw [h1, h2] at htag
      exact η.2.injective htag
    · intro s
      have hraw_eq : (fun r => mainRaw P (xs η r).1 s) = fun r => rawRow r s := by
        ext r; exact mainRaw_mainIdxEncode P (rawRow r)
          (fun ℓ => applyDisjointErr (C_sig ℓ) (η.1 ℓ) r) (η.2 r) s
      rw [hraw_eq]
      exact hraw_valid s
  have hsig_eq : ∀ η (ℓ : Fin P.lSig),
      (fun r => mainSig P (xs η r).1 ℓ) = applyDisjointErr (C_sig ℓ) (η.1 ℓ) := fun η ℓ => by
    ext r; exact mainSig_mainIdxEncode P (rawRow r)
      (fun ℓ' => applyDisjointErr (C_sig ℓ') (η.1 ℓ') r) (η.2 r) ℓ
  have hraw_slot_eq : ∀ η (ℓ : Fin P.lSig),
      (fun r => mainRaw P (xs η r).1 (sigRawSlot P ℓ)) = fun r => rawRow r (sigRawSlot P ℓ) :=
    fun η ℓ => by
      ext r; exact mainRaw_mainIdxEncode P (rawRow r)
        (fun ℓ' => applyDisjointErr (C_sig ℓ') (η.1 ℓ') r) (η.2 r) (sigRawSlot P ℓ)
  have hds_eq : permTestDs P = ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * permTestDeltaL P ℓ := by
    unfold permTestDs
    refine Finset.sum_congr rfl (fun ℓ _ => (permTestDeltaL_props P ℓ).2.2.1.symm)
  have hdiff_pt : ∀ η : ProbeNoiseSpace P,
      (probeHeightQ T P (xs η) : ℝ) - ((P.B : ℝ) + permTestDs P) =
      (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) +
      (P.eps : ℝ) * (probePsiQ T P (xs η) : ℝ) := by
    intro η
    unfold probeHeightQ
    push_cast
    rw [hds_eq]
    simp_rw [hsig_eq η, hraw_slot_eq η, ← Finset.sum_sub_distrib, ← mul_sub]
    ring
  have hsum_eq : (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
      ((probeHeightQ T P (xs η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
      (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) +
      (P.eps : ℝ) * ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (probePsiQ T P (xs η) : ℝ) := by
    simp_rw [hdiff_pt, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      have hterm1 : (∑ η : ProbeNoiseSpace P, probeNoiseProb P η * ((P.aSig ℓ.1 : ℝ) *
          ((V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ) -
            (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ))) =
          (P.aSig ℓ.1 : ℝ) * ((∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ)) -
            (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, ← Finset.sum_mul, hpn.1.2, one_mul]
        rw [Finset.mul_sum]
        simp_rw [mul_sub]
        congr 1
        · congr 1; refine Finset.sum_congr rfl (fun η _ => by ring)
        · ring
      rw [hterm1]
      congr 3
      have hsplit_idx : (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ)) =
          ∑ idx : DisjointErrIdx P.q, (∑ η : ProbeNoiseSpace P,
            if η.1 ℓ = idx then probeNoiseProb P η else 0) *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ) := by
        have hpt : ∀ η : ProbeNoiseSpace P, probeNoiseProb P η *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) (η.1 ℓ)) : ℝ) =
            ∑ idx : DisjointErrIdx P.q, (if η.1 ℓ = idx then probeNoiseProb P η else 0) *
              (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ) := fun η => by
          rw [Finset.sum_eq_single (η.1 ℓ)]
          · simp
          · intro idx _ hne; simp [hne.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun η _ => hpt η), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun idx _ => (Finset.sum_mul _ _ _).symm)
      rw [hsplit_idx]
      refine Finset.sum_congr rfl (fun idx _ => by rw [hpn.2.1 ℓ idx])
    · rw [← Finset.mul_sum]
      refine Finset.sum_congr rfl (fun η _ => by ring)
  refine ⟨hvalid, hsum_eq, ?_⟩
  intro hall_latin
  rw [hsum_eq]
  have hV_raw : ∀ ℓ : Fin P.lSig,
      (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) = -(1 : ℝ) / (P.q : ℝ) := fun ℓ => by
    have hv := (V_empQ_pure_latin_and_err hq32 (fun r => rawRow r (sigRawSlot P ℓ))).2.1
      (hall_latin (sigRawSlot P ℓ))
    exact_mod_cast hv.1
  have hV_sig_ge : ∀ ℓ : Fin P.lSig,
      (isLatinTuple P.q (C_sig ℓ) = true →
        (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) =
        -(1 : ℝ) / (P.q : ℝ) + permTestDeltaL P ℓ) ∧
      (isLatinTuple P.q (C_sig ℓ) = false →
        -(permTestDeltaL P ℓ) ≤ ∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) := by
    intro ℓ
    have hd_prop := (disjointErrSigDist_props P ℓ).1
    have hV_props := V_empQ_pure_latin_and_err hq32 (C_sig ℓ)
    have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
    have hqm1R : (0 : ℝ) < ((P.q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P.q - 1)
    have hcard_alt : Fintype.card { a : Fin P.q // a.1 ≠ 0 } = P.q - 1 := by
      have h1 : Fintype.card { a : Fin P.q // a.1 ≠ 0 } =
          (Finset.univ.filter (fun a : Fin P.q => a.1 ≠ 0)).card := Fintype.card_subtype _
      have h2 : (Finset.univ.filter (fun a : Fin P.q => a.1 ≠ 0)) =
          Finset.univ.erase ⟨0, hq⟩ := by ext a; simp [Fin.ext_iff]
      rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    constructor
    · intro hl
      have hl0 : (V_empQ P.q (C_sig ℓ) : ℝ) = -(1 : ℝ) / (P.q : ℝ) := by
        exact_mod_cast (hV_props.2.1 hl).1
      rw [Fintype.sum_option]
      have hnone : disjointErrSigDist P ℓ none *
          (V_empQ P.q (applyDisjointErr (C_sig ℓ) none) : ℝ) =
          (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (-(1 : ℝ) / (P.q : ℝ)) := by
        simp [disjointErrSigDist, applyDisjointErr, hl0]
      have hsome : ∑ p : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
          disjointErrSigDist P ℓ (some p) *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) : ℝ) = 0 := by
        refine Finset.sum_eq_zero (fun p _ => ?_)
        have hne : C_sig ℓ p.1 + p.2.1 ≠ C_sig ℓ p.1 := by
          intro heq
          have h0 : p.2.1 = 0 := by
            have := congrArg (fun x => x - C_sig ℓ p.1) heq; simpa using this
          exact p.2.2 (by rw [h0]; rfl)
        have hv0 : V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) = 0 :=
          ((hV_props.2.2.2 p.1 (C_sig ℓ p.1 + p.2.1)).2.2 hl hne).1
        simp [applyDisjointErr, hv0]
      rw [hnone, hsome, add_zero]
      field [hqR.ne']
    · intro hnl
      have h0_le : 0 ≤ (V_empQ P.q (C_sig ℓ) : ℝ) := by exact_mod_cast hV_props.2.2.1 hnl
      rw [Fintype.sum_option]
      have hnone : (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q (C_sig ℓ) : ℝ) ≤
          disjointErrSigDist P ℓ none * (V_empQ P.q (applyDisjointErr (C_sig ℓ) none) : ℝ) :=
        le_rfl
      have hsome : -((P.q : ℝ) * permTestDeltaL P ℓ) * (1 / (P.q : ℝ)) +
          ((P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q (C_sig ℓ) : ℝ) ≤
          ∑ p : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
            disjointErrSigDist P ℓ (some p) *
              (V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) : ℝ) := by
        have hpt : ∀ p : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
            disjointErrSigDist P ℓ (some p) *
              ((V_empQ P.q (C_sig ℓ) : ℝ) - 1 / (P.q : ℝ)) ≤
            disjointErrSigDist P ℓ (some p) *
              (V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) : ℝ) := fun p => by
          refine mul_le_mul_of_nonneg_left ?_ (hd_prop.1 (some p))
          have hlip : (V_empQ P.q (C_sig ℓ) : ℝ) - 1 / (P.q : ℝ) ≤
              (V_empQ P.q (applyDisjointErr (C_sig ℓ) (some p)) : ℝ) := by
            exact_mod_cast ((hV_props.2.2.2 p.1 (C_sig ℓ p.1 + p.2.1)).1).1
          exact hlip
        have hsum_some : ∑ p : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
            disjointErrSigDist P ℓ (some p) = (P.q : ℝ) * permTestDeltaL P ℓ := by
          dsimp [disjointErrSigDist]
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_const, hcard_alt, nsmul_eq_mul, Finset.card_fin]
          field_simp [hqm1R.ne']
        have h1 := Finset.sum_le_sum (fun p _ => hpt p)
        rw [← Finset.sum_mul, hsum_some] at h1
        linarith
      have hnone_nn : 0 ≤ (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q (C_sig ℓ) : ℝ) :=
        mul_nonneg (by linarith [(permTestDeltaL_props P ℓ).2.1]) h0_le
      have hq_cancel : -((P.q : ℝ) * permTestDeltaL P ℓ) * (1 / (P.q : ℝ)) =
          -permTestDeltaL P ℓ := by
        field_simp [hqR.ne']
      nlinarith
  by_cases h_all_C_latin : ∀ ℓ : Fin P.lSig, isLatinTuple P.q (C_sig ℓ) = true
  · have hterm_0 : ∀ ℓ : Fin P.lSig,
        (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ = 0 :=
      fun ℓ => by rw [(hV_sig_ge ℓ).1 (h_all_C_latin ℓ), hV_raw ℓ]; ring
    have hpsi_nn : ∀ η : ProbeNoiseSpace P, 0 ≤ (probePsiQ T P (xs η) : ℝ) := by
      intro η
      exact_mod_cast (by
        unfold probePsiQ
        have hsig_near : ∀ ℓ : Fin P.lSig,
            isNearPrototypeQ P.q (fun r => mainSig P (xs η r).1 ℓ) = true ∧
            F_empQ P.q (fun r => mainSig P (xs η r).1 ℓ) = 1 := fun ℓ => by
          rw [hsig_eq η ℓ]
          have hV_ℓ := V_empQ_pure_latin_and_err hq32 (C_sig ℓ)
          cases hidx : η.1 ℓ with
          | none =>
            have h1 := hV_ℓ.2.1 (h_all_C_latin ℓ)
            exact ⟨h1.2.1, h1.2.2⟩
          | some p =>
            have hne : C_sig ℓ p.1 + p.2.1 ≠ C_sig ℓ p.1 := by
              intro heq; have h0 : p.2.1 = 0 := by
                have := congrArg (fun x => x - C_sig ℓ p.1) heq; simpa using this
              exact p.2.2 (by rw [h0]; rfl)
            have h1 := (hV_ℓ.2.2.2 p.1 (C_sig ℓ p.1 + p.2.1)).2.2 (h_all_C_latin ℓ) hne
            exact ⟨h1.2.1, h1.2.2⟩
        have hnear_all : (List.finRange P.lSig).all
            (fun ℓ => isNearPrototypeQ P.q (fun r => mainSig P (xs η r).1 ℓ)) = true := by
          rw [List.all_eq_true]
          intro ℓ _; exact (hsig_near ℓ).1
        have hraw3_nl : isPureTuple P.q hq (fun r => mainRaw P (xs η r).1 3) = false := by
          rw [hraw_slot_eq η ⟨0, P.lSig_pos⟩ |> fun _ =>
            (show (fun r => mainRaw P (xs η r).1 3) = fun r => rawRow r 3 from by
              ext r; exact mainRaw_mainIdxEncode P (rawRow r) _ _ 3)]
          have hl := (V_empQ_pure_latin_and_err hq32 (fun r => rawRow r 3)).2.1 (hall_latin 3)
          by_contra hp
          have hp_t : isPureTuple P.q hq (fun r => rawRow r 3) = true := by
            cases hc : isPureTuple P.q hq (fun r => rawRow r 3)
            · contradiction
            · rfl
          have hpF := (V_empQ_pure_latin_and_err hq32 (fun r => rawRow r 3)).1 hp_t
          linarith [hl.2.2, hpF.2.2]
        have hzR : ∀ i : Fin 3, F_empQ P.q (fun r => mainRaw P (xs η r).1 ⟨i.1, by omega⟩) = 1 :=
          fun i => by
            have hreq : (fun r => mainRaw P (xs η r).1 ⟨i.1, by omega⟩) =
                fun r => rawRow r ⟨i.1, by omega⟩ := by
              ext r; exact mainRaw_mainIdxEncode P (rawRow r) _ _ _
            rw [hreq]
            exact ((V_empQ_pure_latin_and_err hq32 _).2.1 (hall_latin ⟨i.1, by omega⟩)).2.2
        have hzS : ∀ ℓ : Fin (3 * (P.nOps - 1) + 1),
            F_empQ P.q (fun r => mainSig P (xs η r).1 ⟨ℓ.1,
                by unfold CompilerParams.lSig; exact ℓ.2⟩) = 1 :=
          fun ℓ => (hsig_near ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩).2
        simp only [hnear_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hraw3_nl]
        have hpsi_ge0 : ∀ j : ℕ, 0 ≤ psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T)
            T.accept j (fun i => F_empQ P.q (fun r => mainRaw P (xs η r).1 ⟨i.1, by omega⟩))
            (fun ℓ => F_empQ P.q (fun r => mainSig P (xs η r).1
              ⟨ℓ.1, by unfold CompilerParams.lSig; exact ℓ.2⟩)) := fun j => by
          unfold psiPolyQ
          simp_rw [hzR, hzS, readOpFlagQ]
          split_ifs with hacc
          · simp
          · simp
        cases hfind : findAffineDatum P.q P.mWords (probeObservedMarker P (xs η)) with
        | none => exact Nat.cast_nonneg _
        | some j => exact hpsi_ge0 j : (0 : ℚ) ≤ probePsiQ T P (xs η))
    have hsum_main0 : (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) = 0 :=
      Finset.sum_eq_zero (fun ℓ _ => by rw [hterm_0 ℓ, mul_zero])
    rw [hsum_main0, zero_add]
    exact mul_nonneg (Rat.cast_nonneg.mpr P.eps_pos.le) (Finset.sum_nonneg (fun η _ =>
      mul_nonneg (hpn.1.1 η) (hpsi_nn η)))
  · have hex_nl : ∃ ℓ0 : Fin P.lSig, isLatinTuple P.q (C_sig ℓ0) = false := by
      by_contra hall
      apply h_all_C_latin; intro ℓ
      cases hc : isLatinTuple P.q (C_sig ℓ)
      · exfalso; exact hall ⟨ℓ, hc⟩
      · rfl
    obtain ⟨ℓ0, hℓ0⟩ := hex_nl
    have hterm_ge0 : ∀ ℓ : Fin P.lSig,
        0 ≤ (P.aSig ℓ.1 : ℝ) *
          ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
              (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
            (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) := by
      intro ℓ
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      rw [hV_raw ℓ]
      by_cases hl : isLatinTuple P.q (C_sig ℓ) = true
      · rw [(hV_sig_ge ℓ).1 hl]; ring_nf; exact le_rfl
      · have hlf : isLatinTuple P.q (C_sig ℓ) = false := Bool.eq_false_iff.mpr hl
        have h1 := (hV_sig_ge ℓ).2 hlf
        have h2 := (permTestDeltaL_props P ℓ).2.1
        have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
        have h3 : 2 * permTestDeltaL P ℓ ≤ 1 / (P.q : ℝ) := by
          rw [le_div_iff₀ hqR]; linarith
        linarith
    have hterm_ℓ0 : 32 ≤ (P.aSig ℓ0.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ0 idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ0) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ0)) : ℝ) - permTestDeltaL P ℓ0) := by
      rw [hV_raw ℓ0]
      have h1 := (hV_sig_ge ℓ0).2 hℓ0
      have h2 := (permTestDeltaL_props P ℓ0).2.1
      have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
      have hdiff : 1 / (2 * (P.q : ℝ)) ≤
          (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ0 idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ0) idx) : ℝ)) -
          (-(1 : ℝ) / (P.q : ℝ)) - permTestDeltaL P ℓ0 := by
        have h2d : 2 * permTestDeltaL P ℓ0 ≤ 1 / (2 * (P.q : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have ha_ge : (64 : ℝ) * (P.q : ℝ) ≤ (P.aSig ℓ0.1 : ℝ) := by
        exact_mod_cast (show 64 * P.q ≤ P.aSig ℓ0.1 from by
          unfold CompilerParams.aSig CompilerParams.wSig
          have h1' : 1 ≤ 2 ^ ℓ0.1 := Nat.one_le_two_pow; nlinarith)
      have ha_prod : 32 ≤ (P.aSig ℓ0.1 : ℝ) * (1 / (2 * (P.q : ℝ))) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
      exact le_trans ha_prod (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _))
    have hsum_ge32 : 32 ≤ ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
        ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr (C_sig ℓ) idx) : ℝ)) -
          (V_empQ P.q (fun r => rawRow r (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) := by
      have hsingle := Finset.single_le_sum (fun ℓ _ => hterm_ge0 ℓ) (Finset.mem_univ ℓ0)
      linarith
    have hpsi_ge : -1 ≤ (P.eps : ℝ) *
        ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (probePsiQ T P (xs η) : ℝ) := by
      have hpt : ∀ η : ProbeNoiseSpace P, -(P.K : ℝ) ≤ (probePsiQ T P (xs η) : ℝ) := fun η => by
        have habs : |(probePsiQ T P (xs η) : ℝ)| ≤ (P.K : ℝ) := by
          exact_mod_cast abs_probePsiQ_le_K T P hm hn hr (xs η)
        exact (abs_le.mp habs).1
      have hsum_K : -(P.K : ℝ) ≤ ∑ η : ProbeNoiseSpace P,
          probeNoiseProb P η * (probePsiQ T P (xs η) : ℝ) := by
        calc
          -(P.K : ℝ) = ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (-(P.K : ℝ)) := by
              rw [← Finset.sum_mul, hpn.1.2, one_mul]
          _ ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (probePsiQ T P (xs η) : ℝ) :=
              Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left (hpt η) (hpn.1.1 η))
      have heps_nn : 0 ≤ (P.eps : ℝ) := Rat.cast_nonneg.mpr P.eps_pos.le
      have heK : (P.eps : ℝ) * (P.K : ℝ) ≤ 1 := by exact_mod_cast P.eps_mul_K_lt_one.le
      nlinarith
    linarith

noncomputable def condRightDist {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (γ : α × β → ℝ) (b : β) (a : α) : ℝ :=
  if margRight γ b = 0 then (if a = Classical.arbitrary α then 1 else 0)
  else γ (a, b) / margRight γ b

private lemma condRightDist_props {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    {γ : α × β → ℝ} (hγ : IsProbDist γ) :
    (∀ b, IsProbDist (condRightDist γ b)) ∧
    (∀ a, ∑ b : β, margRight γ b * condRightDist γ b a = margLeft γ a) := by
  classical
  constructor
  · intro b
    by_cases hb : margRight γ b = 0
    · refine ⟨fun a => by simp [condRightDist, hb]; split_ifs <;> norm_num, ?_⟩
      simp [condRightDist, hb]
    · refine ⟨fun a => by
        simp only [condRightDist, hb, ↓reduceIte]
        exact div_nonneg (hγ.1 (a, b)) ((margRight_isProbDist hγ).1 b), ?_⟩
      simp only [condRightDist, hb, ↓reduceIte, ← finset_sum_div]
      exact div_self hb
  · intro a
    unfold margLeft
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : margRight γ b = 0
    · have h0 : γ (a, b) = 0 := by
        have hsum : ∑ a' : α, γ (a', b) = margRight γ b := rfl
        rw [hb] at hsum
        exact le_antisymm (le_trans (Finset.single_le_sum (fun a' _ => hγ.1 (a', b))
          (Finset.mem_univ a)) hsum.le) (hγ.1 (a, b))
      rw [hb, zero_mul, h0]
    · simp only [condRightDist, hb, ↓reduceIte]
      exact mul_div_cancel₀ _ hb

noncomputable def couplingGlue {Ω₁ Ω₂ Ω₃ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃]
    (γ₁ : Ω₁ × Ω₂ → ℝ) (γ₂ : Ω₂ × Ω₃ → ℝ) (p : Ω₁ × Ω₃) : ℝ :=
  ∑ x₂ : Ω₂, if margRight γ₁ x₂ = 0 then 0 else γ₁ (p.1, x₂) * γ₂ (x₂, p.2) / margRight γ₁ x₂

private lemma couplingGlue_props {Ω₁ Ω₂ Ω₃ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃]
    {γ₁ : Ω₁ × Ω₂ → ℝ} {γ₂ : Ω₂ × Ω₃ → ℝ} (hγ₁ : IsProbDist γ₁) (hγ₂ : IsProbDist γ₂)
    (hmatch : margRight γ₁ = margLeft γ₂) :
    IsProbDist (couplingGlue γ₁ γ₂) ∧
    margLeft (couplingGlue γ₁ γ₂) = margLeft γ₁ ∧
    margRight (couplingGlue γ₁ γ₂) = margRight γ₂ ∧
    (∀ (f : Ω₁ → Ω₂ → ℝ) (g : Ω₂ → Ω₃ → ℝ) (h : Ω₁ → Ω₃ → ℝ),
      (∀ x₁ x₂ x₃, h x₁ x₃ ≤ f x₁ x₂ + g x₂ x₃) →
      ∑ p : Ω₁ × Ω₃, couplingGlue γ₁ γ₂ p * h p.1 p.2 ≤
        (∑ p : Ω₁ × Ω₂, γ₁ p * f p.1 p.2) + ∑ p : Ω₂ × Ω₃, γ₂ p * g p.1 p.2) := by
  have hm_prob : IsProbDist (margRight γ₁) := margRight_isProbDist hγ₁
  have hm_zero_γ2 : ∀ x₂ x₃, margRight γ₁ x₂ = 0 → γ₂ (x₂, x₃) = 0 := fun x₂ x₃ hx => by
    have hsum : ∑ x3' : Ω₃, γ₂ (x₂, x3') = margLeft γ₂ x₂ := rfl
    rw [← hmatch, hx] at hsum
    exact le_antisymm (le_trans (Finset.single_le_sum (fun x3' _ => hγ₂.1 (x₂, x3'))
      (Finset.mem_univ x₃)) hsum.le) (hγ₂.1 (x₂, x₃))
  have hm_zero_γ1 : ∀ x₁ x₂, margRight γ₁ x₂ = 0 → γ₁ (x₁, x₂) = 0 := fun x₁ x₂ hx => by
    have hsum : ∑ x1' : Ω₁, γ₁ (x1', x₂) = margRight γ₁ x₂ := rfl
    rw [hx] at hsum
    exact le_antisymm (le_trans (Finset.single_le_sum (fun x1' _ => hγ₁.1 (x1', x₂))
      (Finset.mem_univ x₁)) hsum.le) (hγ₁.1 (x₁, x₂))
  have hml : margLeft (couplingGlue γ₁ γ₂) = margLeft γ₁ := by
    ext x₁; unfold margLeft couplingGlue; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    by_cases hx : margRight γ₁ x₂ = 0
    · simp [hx, hm_zero_γ1 x₁ x₂ hx]
    · simp only [hx, ↓reduceIte]
      have hdiv : (∑ x₃ : Ω₃, γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) =
          γ₁ (x₁, x₂) * (∑ x₃ : Ω₃, γ₂ (x₂, x₃)) / margRight γ₁ x₂ := by
        rw [← finset_sum_div, ← Finset.mul_sum]
      have hml2 : ∑ x₃ : Ω₃, γ₂ (x₂, x₃) = margRight γ₁ x₂ := by rw [hmatch]; rfl
      rw [hdiv, hml2, mul_div_cancel_right₀ _ hx]
  have hmr : margRight (couplingGlue γ₁ γ₂) = margRight γ₂ := by
    ext x₃; unfold margRight couplingGlue; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    by_cases hx : margRight γ₁ x₂ = 0
    · simp [hx, hm_zero_γ2 x₂ x₃ hx]
    · simp only [hx, ↓reduceIte]
      have hdiv : (∑ x₁ : Ω₁, γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) =
          (∑ x₁ : Ω₁, γ₁ (x₁, x₂)) * γ₂ (x₂, x₃) / margRight γ₁ x₂ := by
        rw [← finset_sum_div, ← Finset.sum_mul]
      have hmr1 : ∑ x₁ : Ω₁, γ₁ (x₁, x₂) = margRight γ₁ x₂ := rfl
      rw [hdiv, hmr1, mul_comm, mul_div_cancel_right₀ _ hx]
  have hprob : IsProbDist (couplingGlue γ₁ γ₂) := by
    refine ⟨fun p => Finset.sum_nonneg (fun x₂ _ => by
      split_ifs with hx
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hγ₁.1 _) (hγ₂.1 _)) (hm_prob.1 x₂)), ?_⟩
    rw [Fintype.sum_prod_type]
    have h1 : (∑ x₁ : Ω₁, ∑ x₃ : Ω₃, couplingGlue γ₁ γ₂ (x₁, x₃)) =
        ∑ x₁ : Ω₁, margLeft (couplingGlue γ₁ γ₂) x₁ := rfl
    rw [h1, hml]; exact (margLeft_isProbDist hγ₁).2
  refine ⟨hprob, hml, hmr, fun f g h htri => ?_⟩
  rw [Fintype.sum_prod_type]
  have hrew : (∑ x₁ : Ω₁, ∑ x₃ : Ω₃, couplingGlue γ₁ γ₂ (x₁, x₃) * h x₁ x₃) =
      ∑ x₁ : Ω₁, ∑ x₂ : Ω₂, ∑ x₃ : Ω₃,
        (if margRight γ₁ x₂ = 0 then 0 else γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) *
          h x₁ x₃ := by
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    dsimp [couplingGlue]; simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hrew]
  have hpt : (∑ x₁ : Ω₁, ∑ x₂ : Ω₂, ∑ x₃ : Ω₃,
      (if margRight γ₁ x₂ = 0 then 0 else γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) *
        h x₁ x₃) ≤
      ∑ x₁ : Ω₁, ∑ x₂ : Ω₂, ∑ x₃ : Ω₃,
        (if margRight γ₁ x₂ = 0 then 0 else γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) *
          (f x₁ x₂ + g x₂ x₃) :=
    Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => Finset.sum_le_sum (fun x₃ _ =>
      mul_le_mul_of_nonneg_left (htri x₁ x₂ x₃) (by
        split_ifs with hx
        · exact le_rfl
        · exact div_nonneg (mul_nonneg (hγ₁.1 _) (hγ₂.1 _)) (hm_prob.1 x₂)))))
  have hsplit : (∑ x₁ : Ω₁, ∑ x₂ : Ω₂, ∑ x₃ : Ω₃,
      (if margRight γ₁ x₂ = 0 then 0 else γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂) *
        (f x₁ x₂ + g x₂ x₃)) =
      (∑ p : Ω₁ × Ω₂, γ₁ p * f p.1 p.2) + ∑ p : Ω₂ × Ω₃, γ₂ p * g p.1 p.2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
      by_cases hx : margRight γ₁ x₂ = 0
      · simp [hx, hm_zero_γ1 x₁ x₂ hx]
      · simp only [hx, ↓reduceIte]
        have h1 : (∑ x₃ : Ω₃, γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂ * f x₁ x₂) =
            (γ₁ (x₁, x₂) * f x₁ x₂) * (∑ x₃ : Ω₃, γ₂ (x₂, x₃)) / margRight γ₁ x₂ := by
          rw [← finset_sum_div, ← Finset.sum_mul]
          refine congrArg (· / margRight γ₁ x₂) ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x₃ _ => by ring)
        have hml2 : ∑ x₃ : Ω₃, γ₂ (x₂, x₃) = margRight γ₁ x₂ := by rw [hmatch]; rfl
        rw [h1, hml2, mul_div_cancel_right₀ _ hx]
    · rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x₂ _ => Finset.sum_congr rfl (fun x₃ _ => ?_))
      by_cases hx : margRight γ₁ x₂ = 0
      · simp [hx, hm_zero_γ2 x₂ x₃ hx]
      · simp only [hx, ↓reduceIte]
        have h1 : (∑ x₁ : Ω₁, γ₁ (x₁, x₂) * γ₂ (x₂, x₃) / margRight γ₁ x₂ * g x₂ x₃) =
            (∑ x₁ : Ω₁, γ₁ (x₁, x₂)) * (γ₂ (x₂, x₃) * g x₂ x₃) / margRight γ₁ x₂ := by
          rw [← finset_sum_div, Finset.sum_mul]
          refine congrArg (· / margRight γ₁ x₂) ?_
          refine Finset.sum_congr rfl (fun x₁ _ => by ring)
        have hmr1 : ∑ x₁ : Ω₁, γ₁ (x₁, x₂) = margRight γ₁ x₂ := rfl
        rw [h1, hmr1, mul_comm (margRight γ₁ x₂), mul_div_cancel_right₀ _ hx]
  linarith

private lemma qRole_lift_eq61_ensemble (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {μ l : Word (permTestToLossTable T D r0 rt).X b.1 → ℝ}
    (hμ : IsProbDist μ) (hl : IsUpperVector (permTestToLossTable T D r0 rt) b l)
    (hcost : ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ u * l u ≤ (b.1 : ℝ) * (D : ℝ))
    {s : ℝ} (hs_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
      (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) - shannonEntropy μ)
    {Ω_id : Type*} [Fintype Ω_id] [Nonempty Ω_id]
    (toWord : Ω_id → Word (compilerParamsOf T D r0 rt).M0 b.1)
    (toMask : Ω_id → Fin b.1 → Bool)
    (γ_1role : Word (compilerParamsOf T D r0 rt).M0 b.1 × Ω_id → ℝ)
    (hγ_prob : IsProbDist γ_1role)
    (hγ_left : margLeft γ_1role =
      margLeft (fun xy => μ ((permTestMainEquivBuf (compilerParamsOf T D r0 rt) b.1).symm xy)))
    {κ_q : Type*} [Fintype κ_q] [Nonempty κ_q]
    (pQ : κ_q → ℝ) (hpQ : IsProbDist pQ)
    (projRole : κ_q → Fin (compilerParamsOf T D r0 rt).q → Ω_id)
    (hmarg_role : ∀ r : Fin (compilerParamsOf T D r0 rt).q, ∀ y : Ω_id,
      (∑ α : κ_q, if projRole α r = y then pQ α else 0) = margRight γ_1role y) :
    let P := compilerParamsOf T D r0 rt
    let eMB := permTestMainEquivBuf P b.1
    let px : Word P.M0 b.1 → ℝ := margLeft (fun xy => μ (eMB.symm xy))
    let pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun x i y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ (eMB.symm xy)) x v else 0
    let Sbar : κ_q → Fin b.1 → ℝ := fun α i =>
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q, (if toMask (projRole α r) i then (1 : ℝ) else 0)
    let maskDiff1 : ℝ := ∑ xy : Word P.M0 b.1 × Ω_id, γ_1role xy *
      ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
        (if toMask xy.2 i then (1 : ℝ) else 0)|
    (∑ α : κ_q, pQ α * ∑ i : Fin b.1,
      (Sbar α i * (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projRole α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P) +
        permTestH0 P * min (Sbar α i) (1 - Sbar α i))) ≤
      (shannonEntropy px - (b.1 : ℝ) * log2 (P.M0 : ℝ) + (b.1 : ℝ) * s) +
      (2 * (P.B : ℝ) + permTestH0 P) * maskDiff1 := by
  intro P eMB px pbuf Sbar maskDiff1
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  have hm : P.mWords = T.words.length := rfl
  have hn : P.nOps = totalOps T := rfl
  have hr : P.numRels = (opRelList T).length := rfl
  let K_bound : ℝ := (2 : ℝ) ^ ((b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s)
  have hK_pos : 0 < K_bound := Real.rpow_pos_of_pos (by norm_num) _
  have hlogK : log2 K_bound = (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s := by
    unfold log2 K_bound; rw [Real.log_rpow (by norm_num)]; field_simp [log_two_pos.ne']
  have hcond_p := condRightDist_props hγ_prob
  let nu : PUnit → κ_q → Word P.M0 b.1 → ℝ := fun _ α x =>
    (1 / (P.q : ℝ)) * ∑ r : Fin P.q, condRightDist γ_1role (projRole α r) x
  have hnu_prob : ∀ (_ : PUnit) (α : κ_q), IsProbDist (nu PUnit.unit α) := fun _ α => by
    refine ⟨fun x => mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ =>
      (hcond_p.1 _).1 x)), ?_⟩
    dsimp [nu]; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(hcond_p.1 _).2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel hqR.ne'
  have hmean : ∀ (_ : PUnit) (x : Word P.M0 b.1),
      ∑ α : κ_q, pQ α * nu PUnit.unit α x = px x := by
    intro _ x; dsimp [nu]; simp_rw [mul_left_comm (pQ _), ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hrole : ∀ r : Fin P.q, (∑ α : κ_q, pQ α * condRightDist γ_1role (projRole α r) x) =
        px x := by
      intro r
      have hsplit : (∑ α : κ_q, pQ α * condRightDist γ_1role (projRole α r) x) =
          ∑ y : Ω_id, (∑ α : κ_q, if projRole α r = y then pQ α else 0) *
            condRightDist γ_1role y x := by
        have hpt : ∀ α : κ_q, pQ α * condRightDist γ_1role (projRole α r) x =
            ∑ y : Ω_id, (if projRole α r = y then pQ α else 0) * condRightDist γ_1role y x :=
          fun α => by
            rw [Finset.sum_eq_single (projRole α r)]
            · simp
            · intro y _ hy; simp [hy.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => (Finset.sum_mul _ _ _).symm)
      rw [hsplit]; simp_rw [hmarg_role r]; rw [hcond_p.2 x, hγ_left]
    simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact one_div_mul_cancel hqR.ne'
  have heq61 := permTest_eq_6_1_ensemble T hD0 hD1 hr0 hrt1 hrt2 b (ι := PUnit)
    (fun _ => (1 : ℝ)) ⟨fun _ => zero_le_one, by simp⟩ (fun _ => μ) (fun _ => hμ)
    (fun _ => l) (fun _ => hl) (fun _ => κ_q) (fun _ => pQ) (fun _ => hpQ) nu hnu_prob
    hmean (D_lim := (D : ℝ)) (K_bound := K_bound) hK_pos (by simp [hcost])
    (by simp [hlogK, hs_eq])
  dsimp only at heq61
  have heq61_m := heq61.2.2
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, hlogK, sub_self, mul_zero,
    add_zero] at heq61_m
  have hgc_nn : 0 ≤ ∑ x : Word P.M0 b.1, px x * ((∑ i : Fin b.1, shannonEntropy (pbuf x i)) -
      shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x)) := heq61.1 PUnit.unit
  have hgb_nn : 0 ≤ ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestJp P (pbuf x i) :=
    heq61.2.1 PUnit.unit
  have heq61_pure : (∑ α : κ_q, pQ α * ∑ i : Fin b.1,
      ((∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)) *
        (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu PUnit.unit α x else 0) -
          permTestCmain P) +
       permTestH0 P * min (∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i))
         (1 - ∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)))) ≤
      shannonEntropy px - (b.1 : ℝ) * log2 (P.M0 : ℝ) + (b.1 : ℝ) * s := by
    have hrew : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s - (b.1 : ℝ) * (rt : ℝ) = (b.1 : ℝ) *
        s := by ring
    linarith [hrew]
  have hm_rew : ∀ α i m, (∑ x : Word P.M0 b.1, if x i = m then nu PUnit.unit α x else 0) =
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
        condRightDist γ_1role (projRole α r) x * (if x i = m then (1 : ℝ) else 0) := fun α i m => by
    dsimp [nu]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun x _ => by
      split_ifs <;> ring))
  have hCm := permTestCmain_bounds P
  have hmin_lip : ∀ a b' : ℝ, |min a (1 - a) - min b' (1 - b')| ≤ |a - b'| := fun a b' => by
    rw [abs_le]; constructor
    · exact le_min (le_trans (min_le_left _ _) (by linarith [le_abs_self (a - b')]))
        (le_trans (min_le_right _ _) (by linarith [neg_le_abs (a - b')]))
    · have h1' : min b' (1 - b') ≤ min a (1 - a) + |a - b'| :=
        le_min (by linarith [min_le_left a (1 - a), le_abs_self (b' - a), abs_sub_comm a b'])
          (by linarith [min_le_right a (1 - a), le_abs_self (b' - a), abs_sub_comm a b'])
      linarith
  have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
  have hpt_swap : ∀ α i,
      Sbar α i * (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projRole α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P) +
        permTestH0 P * min (Sbar α i) (1 - Sbar α i) ≤
      (∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)) *
        (mainG T P (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu PUnit.unit α x else 0) -
          permTestCmain P) +
       permTestH0 P * min (∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i))
         (1 - ∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)) +
      (2 * (P.B : ℝ) + permTestH0 P) *
        |(∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i| := by
    intro α i
    have hmar_prob : IsProbDist (fun m : Fin P.M0 => ∑ x : Word P.M0 b.1,
        if x i = m then nu PUnit.unit α x else 0) :=
      marginal_isProbDist (hnu_prob PUnit.unit α) i
    have hg_bnd := mainG_bounds T P hm hn hr hmar_prob
    have hg_abs : |mainG T P (fun m => ∑ x : Word P.M0 b.1,
        if x i = m then nu PUnit.unit α x else 0) - permTestCmain P| ≤ 2 * (P.B : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have hrew_m : (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
        condRightDist γ_1role (projRole α r) x * (if x i = m then (1 : ℝ) else 0)) =
        (fun m => ∑ x : Word P.M0 b.1, if x i = m then nu PUnit.unit α x else 0) := by
      ext m; exact (hm_rew α i m).symm
    rw [hrew_m]
    let t1 := ∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)
    let t2 := Sbar α i
    let g_diff := mainG T P (fun m => ∑ x : Word P.M0 b.1,
      if x i = m then nu PUnit.unit α x else 0) - permTestCmain P
    have hdiff1 : t2 * g_diff - t1 * g_diff ≤ 2 * (P.B : ℝ) * |t1 - t2| := by
      have h1 : t2 * g_diff - t1 * g_diff = (t2 - t1) * g_diff := by ring
      rw [h1]
      exact le_trans (le_abs_self _) (by
        rw [abs_mul, abs_sub_comm]; exact mul_le_mul hg_abs le_rfl (abs_nonneg _) (by positivity))
    have hdiff2 : permTestH0 P * min t2 (1 - t2) - permTestH0 P * min t1 (1 - t1) ≤
        permTestH0 P * |t1 - t2| := by
      have h1 : permTestH0 P * min t2 (1 - t2) - permTestH0 P * min t1 (1 - t1) =
          permTestH0 P * (min t2 (1 - t2) - min t1 (1 - t1)) := by ring
      rw [h1]
      have h2 := hmin_lip t1 t2
      nlinarith [show min t2 (1 - t2) - min t1 (1 - t1) ≤ |min t1 (1 - t1) - min t2 (1 - t2)|
        from by rw [abs_sub_comm]; exact le_abs_self _]
    linarith
  have hmask_sum : (∑ α : κ_q, pQ α * ∑ i : Fin b.1,
      |(∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i|) ≤
      maskDiff1 := by
    have hpt_abs : ∀ α i,
        |(∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i| ≤
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projRole α r) x *
            |permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)| := by
      intro α i
      have hdiff_eq : (∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)) -
          Sbar α i = (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projRole α r) x *
              (permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)) := by
        dsimp [nu, Sbar]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, (hcond_p.1 _).2, mul_one,
          Finset.sum_sub_distrib, Finset.mul_sum]
        refine congrArg₂ (· - ·) ?_ rfl
        exact Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun x _ => by ring))
      rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr hqR)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun r _ =>
        le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun x _ => by
          rw [abs_mul, abs_of_nonneg ((hcond_p.1 _).1 x)]))))
    calc
      ∑ α : κ_q, pQ α * ∑ i : Fin b.1,
          |(∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i|
          ≤ ∑ α : κ_q, pQ α * ∑ i : Fin b.1, (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              ∑ x : Word P.M0 b.1, condRightDist γ_1role (projRole α r) x *
                |permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)| :=
            Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun i _ => hpt_abs α i)) (hpQ.1 α))
      _ = (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ α : κ_q, pQ α *
            ∑ x : Word P.M0 b.1, condRightDist γ_1role (projRole α r) x * ∑ i : Fin b.1,
              |permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)| := by
            simp_rw [← Finset.mul_sum, mul_left_comm (pQ _), ← Finset.mul_sum]
            rw [Finset.sum_comm]; refine congrArg (· * ·) ?_
            refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun α _ => ?_))
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
      _ = maskDiff1 := by
            have hrole : ∀ r : Fin P.q, (∑ α : κ_q, pQ α * ∑ x : Word P.M0 b.1,
                condRightDist γ_1role (projRole α r) x * ∑ i : Fin b.1,
                  |permTestTheta P (pbuf x i) - (if toMask (projRole α r) i then (1 : ℝ) else 0)|) =
                maskDiff1 := by
              intro r
              have hsplit : (∑ α : κ_q, pQ α * ∑ x : Word P.M0 b.1,
                  condRightDist γ_1role (projRole α r) x * ∑ i : Fin b.1,
                    |permTestTheta P (pbuf x i) -
                      (if toMask (projRole α r) i then (1 : ℝ) else 0)|) =
                  ∑ y : Ω_id, (∑ α : κ_q, if projRole α r = y then pQ α else 0) *
                    ∑ x : Word P.M0 b.1, condRightDist γ_1role y x * ∑ i : Fin b.1,
                      |permTestTheta P (pbuf x i) - (if toMask y i then (1 : ℝ) else 0)| := by
                have hpt : ∀ α : κ_q, (pQ α * ∑ x, condRightDist γ_1role (projRole α r) x *
                    ∑ i, |permTestTheta P (pbuf x i) -
                      (if toMask (projRole α r) i then (1 : ℝ) else 0)|) =
                    ∑ y : Ω_id, (if projRole α r = y then pQ α else 0) *
                      ∑ x, condRightDist γ_1role y x * ∑ i,
                        |permTestTheta P (pbuf x i) - (if toMask y i then (1 : ℝ) else 0)| :=
                  fun α => by
                    rw [Finset.sum_eq_single (projRole α r)]
                    · simp
                    · intro y _ hy; simp [hy.symm]
                    · intro h; exact (h (Finset.mem_univ _)).elim
                rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
                refine Finset.sum_congr rfl (fun y _ => (Finset.sum_mul _ _ _).symm)
              rw [hsplit]; simp_rw [hmarg_role r]; dsimp [maskDiff1]
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              refine Finset.sum_congr rfl (fun y _ => ?_); rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              by_cases hy : margRight γ_1role y = 0
              · have h0 : γ_1role (x, y) = 0 := by
                  have hsum : ∑ x', γ_1role (x', y) = margRight γ_1role y := rfl
                  rw [hy] at hsum
                  exact le_antisymm (le_trans (Finset.single_le_sum (fun x' _ => hγ_prob.1 (x', y))
                    (Finset.mem_univ x)) hsum.le) (hγ_prob.1 (x, y))
                rw [hy, zero_mul, h0, zero_mul]
              · simp only [condRightDist, hy, ↓reduceIte]; rw [← mul_assoc, mul_div_cancel₀ _ hy]
            simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
              one_div_mul_cancel hqR.ne', one_mul]
  have hsum_all := Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => hpt_swap α i)) (hpQ.1 α))
  simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  have h_bound_add : (2 * (P.B : ℝ) + permTestH0 P) * ∑ α : κ_q, pQ α * ∑ i : Fin b.1,
      |(∑ x : Word P.M0 b.1, nu PUnit.unit α x * permTestTheta P (pbuf x i)) - Sbar α i| ≤
      (2 * (P.B : ℝ) + permTestH0 P) * maskDiff1 :=
    mul_le_mul_of_nonneg_left hmask_sum (by positivity)
  linarith

structure ForcedCenterModel (T : PermTest) (P : CompilerParams) (n_len : ℕ) where
  Seed : Type
  [fintypeSeed : Fintype Seed]
  [nonemptySeed : Nonempty Seed]
  pSeed : Seed → ℝ
  hpSeed : IsProbDist pSeed
  C : Word (Fin 4 → Fin P.q) n_len → Seed → Fin n_len → Fin P.lSig → Fin P.q

attribute [instance] ForcedCenterModel.fintypeSeed ForcedCenterModel.nonemptySeed

def IsValidProbeRawJoint (P : CompilerParams) (n_len : ℕ)
    (J : (Fin P.q → Word (Fin 4 → Fin P.q) n_len) → ℝ) : Prop :=
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  IsProbDist J ∧
  (∀ (r : Fin P.q) (R : Word (Fin 4 → Fin P.q) n_len),
    (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, if Rq r = R then J Rq else 0) =
      1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) ∧
  (∀ Rq, J Rq ≠ 0 → ∀ (i : Fin n_len) (s : Fin 4),
    isPureTuple P.q hq (fun r => Rq r i s) = true ∨
    isLatinTuple P.q (fun r => Rq r i s) = true)

noncomputable def probeEq44LHS (T : PermTest) (P : CompilerParams) (n_len : ℕ)
    (M : ForcedCenterModel T P n_len)
    (J : (Fin P.q → Word (Fin 4 → Fin P.q) n_len) → ℝ) : ℝ :=
  ∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, J Rq *
    ∑ sq : Fin P.q → M.Seed, (∏ r : Fin P.q, M.pSeed (sq r)) *
      ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))

private lemma permTest_extract_mask_var (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (b : ℕ+) (s u : ℝ) (hu0 : 0 < u) (hsu1 : s ≤ u)
    (px : Word P.M0 b.1 → ℝ) (pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ)
    (pRaw : Word (Fin 4 → Fin P.q) b.1 → ℝ) (hpRaw_prob : IsProbDist pRaw)
    (pFib : Word (Fin 4 → Fin P.q) b.1 →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : Word (Fin 4 → Fin P.q) b.1 → Fin b.1 → Bool)
    (hraw_nn : 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw)
    (hH_px : shannonEntropy px =
      shannonEntropy pRaw + ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * shannonEntropy (pFib R))
    (γRaw : Word (Fin 4 → Fin P.q) b.1 × Word (Fin 4 → Fin P.q) b.1 → ℝ)
    (hraw_cpl : IsProbDist γRaw ∧ margLeft γRaw = pRaw ∧
      (∀ R' : Word (Fin 4 → Fin P.q) b.1,
        margRight γRaw R' = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)) ∧
      ∑ RR' : Word (Fin 4 → Fin P.q) b.1 × Word (Fin 4 → Fin P.q) b.1,
        γRaw RR' * ∑ i : Fin b.1, (if RR'.1 i ≠ RR'.2 i then (1 : ℝ) else 0) ≤
        Real.sqrt (2 * (b.1 : ℝ) * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw)))
    (pIdealFib : Word (Fin 4 → Fin P.q) b.1 →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (γFib : Word (Fin 4 → Fin P.q) b.1 →
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ))
    (hfib_cpl : (∀ R, IsProbDist (pIdealFib R) ∧ IsProbDist (γFib R) ∧
      margLeft (γFib R) = pFib R ∧ margRight (γFib R) = pIdealFib R) ∧
      (∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
        ∑ yy' : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
          (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
          γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
            (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) ≤
        (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u ∧
      ((b.1 : ℝ) * 4 * (P.kPow : ℝ) +
        ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * shannonEntropy (pFib R)) ≤
        (b.1 : ℝ) * log2 (P.M0 : ℝ) -
          permTestRa P * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
            ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
          (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u)
    (pSeedRaw : (Word (Fin 4 → Fin P.q) b.1 → Word (Fin 4 → Fin P.q) b.1) → ℝ)
    (hcondRaw : (∀ b0, IsProbDist (condRightDist γRaw b0)) ∧
      (∀ a, ∑ b0 : Word (Fin 4 → Fin P.q) b.1,
        margRight γRaw b0 * condRightDist γRaw b0 a = margLeft γRaw a))
    (hpSeedRaw : IsProbDist pSeedRaw)
    (uRaw : Word (Fin 4 → Fin P.q) b.1 → ℝ)
    (huRaw_eq : ∀ R, uRaw R = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ))
    (γ_1role : Word P.M0 b.1 ×
      ((Word (Fin 4 → Fin P.q) b.1 → Word (Fin 4 → Fin P.q) b.1) × Word P.M0 b.1) → ℝ)
    (hγ1_eq : ∀ x_tr f y_id, γ_1role (x_tr, (f, y_id)) =
      if (rawFiberEquiv P b.1 x_tr).1 = f (rawFiberEquiv P b.1 y_id).1 then
        uRaw (rawFiberEquiv P b.1 y_id).1 * pSeedRaw f *
          γFib (f (rawFiberEquiv P b.1 y_id).1)
            ((rawFiberEquiv P b.1 x_tr).2, (rawFiberEquiv P b.1 y_id).2)
      else 0)
    (hγ1_mask : ∑ xy : Word P.M0 b.1 ×
      ((Word (Fin 4 → Fin P.q) b.1 → Word (Fin 4 → Fin P.q) b.1) × Word P.M0 b.1),
      γ_1role xy * ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
        (if S_mask (xy.2.1 (rawFiberEquiv P b.1 xy.2.2).1) i then (1 : ℝ) else 0)| ≤
      4 * ((b.1 : ℝ) * u))
    (fibPosMarg : Word (Fin 4 → Fin P.q) b.1 → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ)
    (hfibPos_prob : ∀ R_tr i, IsProbDist (fibPosMarg R_tr i))
    (hfibPos_eq : ∀ R_tr i st, fibPosMarg R_tr i st =
      (∏ ℓ : Fin P.lSig,
        if S_mask R_tr i then
          gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
            (prodStepEquiv P b.1 (i, ℓ.castSucc))) (st.1 ℓ)
        else 1 / (P.q : ℝ)) * (1 / (P.T_tag : ℝ)))
    (hpIdeal_pos_eq : ∀ (R_tr : Word (Fin 4 → Fin P.q) b.1) (y_id : Word P.M0 b.1),
      pIdealFib R_tr (rawFiberEquiv P b.1 y_id).2 = ∏ i : Fin b.1,
        fibPosMarg R_tr i (fun ℓ => mainSig P (y_id i).1 ℓ, mainTag P (y_id i).1))
    (p_mask : Fin b.1 → ℝ)
    (hp_mask_eq : ∀ i, p_mask i = ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
      (if S_mask R i then (1 : ℝ) else 0)) :
    ∑ i : Fin b.1, p_mask i * (1 - p_mask i) ≤ (b.1 : ℝ) * (permTestE0 P : ℝ) * u := by
  classical
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hq32 := P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  let eRF := rawFiberEquiv P b.1
  let SeedRaw := Word (Fin 4 → Fin P.q) b.1 → Word (Fin 4 → Fin P.q) b.1
  let Ω1 := SeedRaw × Word P.M0 b.1
  let PermSpace := Fin b.1 → Fin 4 → Equiv.Perm (Fin P.q)
  let pPerm : PermSpace → ℝ := fun _ => 1 / ((Fintype.card PermSpace : ℕ) : ℝ)
  have hPerm_card_pos : 0 < Fintype.card PermSpace :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ => Equiv.refl _⟩
  have hpPerm : IsProbDist pPerm := ⟨fun _ => by positivity, by
    simp [pPerm, (Nat.cast_pos.mpr hPerm_card_pos).ne']⟩
  let PosChoice := ProbeNoiseSpace P × (Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)
  let ηDef : ProbeNoiseSpace P := ⟨fun _ => none,
    ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 (by
      have h1 : P.q = 2 ^ P.kPow := rfl
      have h2 : P.kPow < P.q := Nat.lt_pow_self (by norm_num : 1 < 2)
      have h3 : P.kPow ≤ 16 * (P.B + 1) := by unfold CompilerParams.B; omega
      unfold CompilerParams.T_tag; exact le_trans (by rw [h1]) (Nat.pow_le_pow_right (by norm_num)
          h3))⟩,
     fun _ _ h => Fin.ext (Fin.mk.inj h)⟩⟩
  let freeDef : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag :=
    fun _ => (fun _ => ⟨0, hq⟩, ⟨0, P.T_tag_pos⟩)
  let κ_all := PermSpace × (Fin P.q → SeedRaw) × (Fin b.1 → PosChoice)
  let posProb : PermSpace → (Fin P.q → SeedRaw) → Fin b.1 → PosChoice → ℝ :=
    fun π fs i pc =>
      let R_id : Fin P.q → Word (Fin 4 → Fin P.q) b.1 := fun r i' s => (π i' s) r
      if ∀ r, S_mask (fs r (R_id r)) i = true then
        probeNoiseProb P pc.1 * (if pc.2 = freeDef then 1 else 0)
      else
        (if pc.1 = ηDef then 1 else 0) * ∏ r : Fin P.q, fibPosMarg (fs r (R_id r)) i (pc.2 r)
  have hposProb : ∀ π fs i, IsProbDist (posProb π fs i) := fun π fs i => by
    let R_id : Fin P.q → Word (Fin 4 → Fin P.q) b.1 := fun r i' s => (π i' s) r
    have hpn := (probeNoiseProb_props P (fun r => R_id r i) (fun _ _ => ⟨0, hq⟩)).1
    have hfp := prod_pi_isProbDist (fun _ : Fin P.q => (Fin P.lSig → Fin P.q) × Fin P.T_tag)
      (fun r => fibPosMarg (fs r (R_id r)) i) (fun r => hfibPos_prob (fs r (R_id r)) i)
    by_cases ha : ∀ r, S_mask (fs r (R_id r)) i = true
    · refine ⟨fun pc => by dsimp [posProb]; simp only [ha, ↓reduceIte]
        split_ifs <;> [exact mul_nonneg (hpn.1 _) zero_le_one; exact (mul_zero _).le], ?_⟩
      dsimp [posProb]; simp only [ha, ↓reduceIte]; rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]; exact hpn.2
    · refine ⟨fun pc => by dsimp [posProb]; simp only [ha, ↓reduceIte]
        split_ifs <;> [exact mul_nonneg zero_le_one (hfp.1 _); exact (zero_mul _).le], ?_⟩
      dsimp [posProb]; simp only [ha, ↓reduceIte]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ηDef]
      · simp only [↓reduceIte, one_mul]; exact hfp.2
      · intro η _ hne; simp [hne]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  let pAll : κ_all → ℝ := fun α =>
    pPerm α.1 * (∏ r : Fin P.q, pSeedRaw (α.2.1 r)) *
      ∏ i : Fin b.1, posProb α.1 α.2.1 i (α.2.2 i)
  have hpAll : IsProbDist pAll := by
    refine ⟨fun α => mul_nonneg (mul_nonneg (hpPerm.1 _)
      (Finset.prod_nonneg (fun r _ => hpSeedRaw.1 _)))
      (Finset.prod_nonneg (fun i _ => (hposProb _ _ i).1 _)), ?_⟩
    dsimp [pAll]; rw [Fintype.sum_prod_type]
    have h1 : ∀ π : PermSpace, (∑ fsp : (Fin P.q → SeedRaw) × (Fin b.1 → PosChoice),
        pPerm π * (∏ r : Fin P.q, pSeedRaw (fsp.1 r)) *
          ∏ i : Fin b.1, posProb π fsp.1 i (fsp.2 i)) = pPerm π := fun π => by
      rw [Fintype.sum_prod_type]
      have h2 : ∀ fs : Fin P.q → SeedRaw, (∑ pv : Fin b.1 → PosChoice,
          pPerm π * (∏ r : Fin P.q, pSeedRaw (fs r)) *
            ∏ i : Fin b.1, posProb π fs i (pv i)) = pPerm π * (∏ r : Fin P.q, pSeedRaw (fs r)) :=
        fun fs => by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [(prod_pi_isProbDist (fun _ => PosChoice) (posProb π fs) (hposProb π fs)).2, mul_one]
      rw [Finset.sum_congr rfl (fun fs _ => h2 fs), ← Finset.mul_sum,
        (prod_pi_isProbDist (fun _ => SeedRaw) (fun _ => pSeedRaw) (fun _ => hpSeedRaw)).2,
        mul_one]
    rw [Finset.sum_congr rfl (fun π _ => h1 π), hpPerm.2]
  let projAll : κ_all → Fin P.q → Ω1 := fun ⟨π, fs, pv⟩ r =>
    let R_id : Word (Fin 4 → Fin P.q) b.1 := fun i s => (π i s) r
    let y_id : Word P.M0 b.1 := fun i =>
      if ∀ r', S_mask (fs r' (fun i' s => (π i' s) r')) i = true then
        probeNoiseTuple P (fun r' => (π i ·) r')
          (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
            (pFib (fs r' (fun i' s => (π i' s) r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          (pv i).1 r
      else
        mainIdxEncode P (R_id i) ((pv i).2 r).1 ((pv i).2 r).2
    (fs r, y_id)
  have hperm_unif : ∀ (r : Fin P.q) (x : Fin P.q),
      (∑ π : Equiv.Perm (Fin P.q), if π r = x then
        1 / ((Fintype.card (Equiv.Perm (Fin P.q)) : ℕ) : ℝ) else 0) = 1 / (P.q : ℝ) := by
    intro r x
    have hconst : ∀ y : Fin P.q, (∑ π : Equiv.Perm (Fin P.q), if π r = y then (1 : ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin P.q), if π r = x then (1 : ℝ) else 0 := fun y => by
      let eSwap : Equiv.Perm (Fin P.q) ≃ Equiv.Perm (Fin P.q) :=
        { toFun := fun π => π.trans (Equiv.swap y x)
          invFun := fun π => π.trans (Equiv.swap y x)
          left_inv := fun π => by ext z; simp
          right_inv := fun π => by ext z; simp }
      rw [← Fintype.sum_equiv eSwap _ _ (fun π => by
        have h : (eSwap π r = x) ↔ (π r = y) := by
          dsimp [eSwap]; rw [Equiv.trans_apply, Equiv.swap_apply_eq_iff, Equiv.swap_comm,
            Equiv.swap_apply_left]
        simp [h])]
    have hsum1 : ∑ y : Fin P.q, ∑ π : Equiv.Perm (Fin P.q), if π r = y then (1 : ℝ) else 0 =
        (Fintype.card (Equiv.Perm (Fin P.q)) : ℝ) := by
      rw [Finset.sum_comm]; simp
    rw [Finset.sum_congr rfl (fun y _ => hconst y), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] at hsum1
    have hc_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin P.q)) : ℝ) :=
      Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨Equiv.refl _⟩)
    have hrew : (∑ π : Equiv.Perm (Fin P.q), if π r = x then
        1 / ((Fintype.card (Equiv.Perm (Fin P.q)) : ℕ) : ℝ) else 0) =
        (∑ π : Equiv.Perm (Fin P.q), if π r = x then (1 : ℝ) else 0) /
          (Fintype.card (Equiv.Perm (Fin P.q)) : ℝ) := by
      rw [finset_sum_div]; refine Finset.sum_congr rfl (fun π _ => by split_ifs <;> simp)
    rw [hrew, div_eq_div_iff hc_pos.ne' hqR.ne', one_mul]; exact hsum1
  have hmarg_all : ∀ r y, (∑ α : κ_all, if projAll α r = y then pAll α else 0) =
      margRight γ_1role y := by
    intro r ⟨f0, y_id0⟩
    rw [hγ1_right f0 y_id0]
    let R_id0 := (eRF y_id0).1
    have hpi_sum_pv : ∀ π fs,
        (if (fun i s => (π i s) r) = R_id0 ∧ fs r = f0 then
          pPerm π * (∏ r', pSeedRaw (fs r')) *
            ∑ pv : Fin b.1 → PosChoice,
              (if (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0 then
                ∏ i : Fin b.1, posProb π fs i (pv i) else 0) else 0) =
        (if (fun i s => (π i s) r) = R_id0 ∧ fs r = f0 then
          pPerm π * (∏ r', pSeedRaw (fs r')) * pIdealFib (f0 R_id0) (eRF y_id0).2 else 0) := by
      intro π fs
      by_cases hrf : (fun i s => (π i s) r) = R_id0 ∧ fs r = f0
      · simp only [hrf, ↓reduceIte]
        congr 1
        rw [hpIdeal_pos_eq (f0 R_id0) y_id0]
        have hpos_match : ∀ pv : Fin b.1 → PosChoice,
            (if (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0 then
              ∏ i : Fin b.1, posProb π fs i (pv i) else 0) =
            ∏ i : Fin b.1, (if (projAll ⟨π, fs, pv⟩ r).2 i = y_id0 i then
              posProb π fs i (pv i) else 0) := fun pv => by
          by_cases he : (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0
          · simp only [he, ↓reduceIte]
            exact (Finset.prod_congr rfl (fun i _ => by rw [congrFun he i]; simp)).symm
          · simp only [he, ↓reduceIte]
            have hex : ∃ i0, (projAll ⟨π, fs, pv⟩ r).2 i0 ≠ y_id0 i0 := by
              by_contra hall; apply he; ext i; by_contra hne; exact hall ⟨i, hne⟩
            obtain ⟨i0, hi0⟩ := hex
            exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])).symm
        have hfac_prod := (Fintype.prod_sum (fun i (pc : PosChoice) =>
          let R_id : Fin P.q → Word (Fin 4 → Fin P.q) b.1 := fun r' i' s => (π i' s) r'
          let y_i : Fin P.M0 := if ∀ r', S_mask (fs r' (R_id r')) i = true then
              probeNoiseTuple P (fun r' => (π i ·) r')
                (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
                  (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) pc.1 r
            else mainIdxEncode P (R_id r i) (pc.2 r).1 (pc.2 r).2
          if y_i = y_id0 i then posProb π fs i pc else 0)).symm
        have heq_fsum : (∑ pv : Fin b.1 → PosChoice,
            ∏ i : Fin b.1, (if (projAll ⟨π, fs, pv⟩ r).2 i = y_id0 i then
              posProb π fs i (pv i) else 0)) =
            ∏ i : Fin b.1, ∑ pc : PosChoice,
              (let R_id : Fin P.q → Word (Fin 4 → Fin P.q) b.1 := fun r' i' s => (π i' s) r'
               let y_i : Fin P.M0 := if ∀ r', S_mask (fs r' (R_id r')) i = true then
                   probeNoiseTuple P (fun r' => (π i ·) r')
                     (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
                       (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) pc.1 r
                 else mainIdxEncode P (R_id r i) (pc.2 r).1 (pc.2 r).2
               if y_i = y_id0 i then posProb π fs i pc else 0) := by
          rw [← hfac_prod]; rfl
        rw [Finset.sum_congr rfl (fun pv _ => hpos_match pv), heq_fsum]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        let R_id : Fin P.q → Word (Fin 4 → Fin P.q) b.1 := fun r' i' s => (π i' s) r'
        have hR_raw_eq : R_id r i = mainRaw P (y_id0 i).1 := by
          have h1 : R_id r = R_id0 := hrf.1
          have h2 : R_id0 i = mainRaw P (y_id0 i).1 := by
            have hy := (eRF.symm_apply_apply y_id0).symm
            have h3 := rawFiberEquiv_symm_mainRaw P b.1 R_id0 (eRF y_id0).2 i
            rw [← hy] at h3; exact h3.symm
          rw [h1, h2]
        have hR_eq_f : fs r (R_id r) = f0 R_id0 := by rw [hrf.1, hrf.2]
        by_cases ha : ∀ r', S_mask (fs r' (R_id r')) i = true
        · have hm_i : S_mask (f0 R_id0) i = true := hR_eq_f ▸ ha r
          have hfib_eq_pos : fibPosMarg (f0 R_id0) i
              (fun ℓ => mainSig P (y_id0 i).1 ℓ, mainTag P (y_id0 i).1) =
              (∏ ℓ : Fin P.lSig, gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask (f0 R_id0))
                (pFib (f0 R_id0)) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
                (mainSig P (y_id0 i).1 ℓ)) * (1 / (P.T_tag : ℝ)) := by
            rw [hfibPos_eq]; simp [hm_i]
          rw [hfib_eq_pos]
          rw [Fintype.sum_prod_type]
          have hpos_sum : (∑ η : ProbeNoiseSpace P, ∑ fr : Fin P.q → (Fin P.lSig →
              Fin P.q) × Fin P.T_tag,
              if probeNoiseTuple P (fun r' => (π i ·) r')
                  (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
                    (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) η r = y_id0 i
              then posProb π fs i (η, fr) else 0) =
              ∑ η : ProbeNoiseSpace P,
                if probeNoiseTuple P (fun r' => (π i ·) r')
                    (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
                      (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) η r = y_id0 i
                then probeNoiseProb P η else 0 := by
            refine Finset.sum_congr rfl (fun η _ => ?_)
            dsimp [posProb]; simp only [ha, ↓reduceIte]
            split_ifs with hy
            · simp [Finset.sum_ite_eq']
            · simp
          simp only [ha, ↓reduceIte]
          rw [hpos_sum]
          have henc_iff : ∀ η : ProbeNoiseSpace P,
              (probeNoiseTuple P (fun r' => (π i ·) r')
                (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
                  (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) η r = y_id0 i) ↔
              ((fun ℓ => applyDisjointErr (fun r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
                (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc))) (η.1 ℓ) r) =
                (fun ℓ => mainSig P (y_id0 i).1 ℓ) ∧ η.2 r = mainTag P (y_id0 i).1) := by
            intro η; constructor <;> intro h
            · dsimp [probeNoiseTuple] at h
              constructor
              · ext ℓ; have h1 := mainSig_mainIdxEncode P ((fun r' => (π i ·) r') r)
                  (fun ℓ' => applyDisjointErr _ (η.1 ℓ') r) (η.2 r) ℓ
                rw [h] at h1; exact h1.symm
              · have h1 := mainTag_mainIdxEncode P ((fun r' => (π i ·) r') r)
                  (fun ℓ' => applyDisjointErr _ (η.1 ℓ') r) (η.2 r)
                rw [h] at h1; exact h1.symm
            · dsimp [probeNoiseTuple]
              have hraw_r : (fun r' => (π i ·) r') r = mainRaw P (y_id0 i).1 := hR_raw_eq
              rw [hraw_r, h.1, h.2, mainIdxEncode_eta]
          simp_rw [henc_iff]
          have hpn_m := (probeNoiseProb_props P (fun r' => (π i ·) r')
            (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (R_id r')))
              (pFib (fs r' (R_id r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc)))).2.2
            r (fun ℓ => mainSig P (y_id0 i).1 ℓ) (mainTag P (y_id0 i).1)
          rw [hpn_m, hR_eq_f]; rfl
        · simp only [ha, ↓reduceIte, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single ηDef]
          · simp only [posProb, ha, ↓reduceIte, one_mul]
            have henc_iff : ∀ fr : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
                (mainIdxEncode P (R_id r i) (fr r).1 (fr r).2 = y_id0 i) ↔
                (fr r = (fun ℓ => mainSig P (y_id0 i).1 ℓ, mainTag P (y_id0 i).1)) := by
              intro fr; constructor <;> intro h
              · ext ℓ
                · have h1 := mainSig_mainIdxEncode P (R_id r i) (fr r).1 (fr r).2 ℓ
                  rw [h] at h1; exact h1.symm
                · have h1 := mainTag_mainIdxEncode P (R_id r i) (fr r).1 (fr r).2
                  rw [h] at h1; exact h1.symm
              · rw [hR_raw_eq, h]; exact mainIdxEncode_eta P (y_id0 i)
            simp_rw [henc_iff]
            rw [← hR_eq_f]
            exact prod_pi_eval_marginal (fun _ : Fin P.q => (Fin P.lSig → Fin P.q) × Fin P.T_tag)
              (fun r' => fibPosMarg (fs r' (R_id r')) i)
              (fun r' => hfibPos_prob (fs r' (R_id r')) i) r
              (fun ℓ => mainSig P (y_id0 i).1 ℓ, mainTag P (y_id0 i).1)
          · intro η _ hne; refine Finset.sum_eq_zero (fun fr _ => by
              dsimp [posProb]; simp [ha, hne])
          · intro hk; exact (hk (Finset.mem_univ _)).elim
      · simp [hrf]
    -- Now sum over `(π, fs, pv)`:
    have hsplit_all : (∑ α : κ_all, if projAll α r = (f0, y_id0) then pAll α else 0) =
        (∑ π : PermSpace, if (fun i s => (π i s) r) = R_id0 then pPerm π else 0) *
        (∑ fs : Fin P.q → SeedRaw, if fs r = f0 then ∏ r', pSeedRaw (fs r') else 0) *
        pIdealFib (f0 R_id0) (eRF y_id0).2 := by
      -- Note `projAll ⟨π, fs, pv⟩ r = (f0, y_id0)` requires `fs r = f0` AND `(eRF y_id).1 = (π ...
      -- r)`
      have hiff : ∀ (π : PermSpace) (fs : Fin P.q → SeedRaw) (pv : Fin b.1 → PosChoice),
          (projAll ⟨π, fs, pv⟩ r = (f0, y_id0)) ↔
          ((fun i s => (π i s) r) = R_id0 ∧ fs r = f0 ∧
            (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0) := by
        intro π fs pv; constructor <;> intro h
        · have hf : fs r = f0 := congrArg Prod.fst h
          have hy : (projAll ⟨π, fs, pv⟩ r).2 = y_id0 := congrArg Prod.snd h
          have hR : (fun i s => (π i s) r) = R_id0 := by
            ext i s
            have hyi : (projAll ⟨π, fs, pv⟩ r).2 i = y_id0 i := congrFun hy i
            have hm1 : mainRaw P ((projAll ⟨π, fs, pv⟩ r).2 i).1 s = (π i s) r := by
              dsimp [projAll]; split_ifs
              · exact mainRaw_mainIdxEncode P _ _ _ s
              · exact mainRaw_mainIdxEncode P _ _ _ s
            have hm2 : mainRaw P (y_id0 i).1 s = R_id0 i s := by
              have hy0 := (eRF.symm_apply_apply y_id0).symm
              have h3 := rawFiberEquiv_symm_mainRaw P b.1 R_id0 (eRF y_id0).2 i
              rw [← hy0] at h3; rw [h3]
            rw [← hm1, hyi, hm2]
          exact ⟨hR, hf, funext (fun i => congrFun hy i)⟩
        · ext
          · exact h.2.1
          · exact funext (fun i => congrFun h.2.2 i)
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hiff]
      have hrew1 : ∀ π fs, (∑ pv : Fin b.1 → PosChoice,
          if (fun i s => (π i s) r) = R_id0 ∧ fs r = f0 ∧
            (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0 then pAll ⟨π, fs, pv⟩ else 0) =
          if (fun i s => (π i s) r) = R_id0 ∧ fs r = f0 then
            pPerm π * (∏ r', pSeedRaw (fs r')) *
              ∑ pv : Fin b.1 → PosChoice,
                (if (fun i => (projAll ⟨π, fs, pv⟩ r).2 i) = y_id0 then
                  ∏ i : Fin b.1, posProb π fs i (pv i) else 0) else 0 := by
        intro π fs; by_cases hrf : (fun i s => (π i s) r) = R_id0 ∧ fs r = f0
        · simp only [hrf, true_and, ↓reduceIte, pAll, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun pv _ => by split_ifs <;> rfl)
        · simp only [hrf, false_and, ↓reduceIte]
          exact Finset.sum_eq_zero (fun _ _ => rfl)
      simp_rw [hrew1, hpi_sum_pv]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun π _ => ?_)
      by_cases hπ : (fun i s => (π i s) r) = R_id0
      · simp only [hπ, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun fs _ => ?_)
        split_ifs <;> ring
      · simp only [hπ, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [hsplit_all]
    have hpi_perm : (∑ π : PermSpace, if (fun i s => (π i s) r) = R_id0 then pPerm π else 0) =
        uRaw R_id0 := by
      let pPerm1 : Fin b.1 × Fin 4 → Equiv.Perm (Fin P.q) → ℝ := fun _ _ =>
        1 / ((Fintype.card (Equiv.Perm (Fin P.q)) : ℕ) : ℝ)
      have hp1 : ∀ k, IsProbDist (pPerm1 k) := fun _ => ⟨fun _ => by positivity, by
        simp [pPerm1, (Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨Equiv.refl _⟩)).ne']⟩
      let ePerm : (Fin b.1 × Fin 4 → Equiv.Perm (Fin P.q)) ≃ PermSpace :=
        Equiv.curry _ _ _
      rw [← Fintype.sum_equiv ePerm _ _ (fun _ => rfl)]
      have hcard_eq : (∏ _k : Fin b.1 × Fin 4,
          ((Fintype.card (Equiv.Perm (Fin P.q)) : ℕ) : ℝ)) =
          ((Fintype.card PermSpace : ℕ) : ℝ) := by
        have h1 : Fintype.card PermSpace = (Fintype.card (Equiv.Perm (Fin P.q))) ^ (b.1 * 4) := by
          simp [PermSpace, ← pow_mul, mul_comm]
        rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, ← Nat.cast_pow]
      have hprod_p : ∀ g : Fin b.1 × Fin 4 → Equiv.Perm (Fin P.q),
          pPerm (ePerm g) = ∏ k : Fin b.1 × Fin 4, pPerm1 k (g k) := fun g => by
        dsimp [pPerm, pPerm1]; rw [Finset.prod_div_distrib, Finset.prod_const_one, hcard_eq]
      have hiff_g : ∀ g : Fin b.1 × Fin 4 → Equiv.Perm (Fin P.q),
          ((fun i s => (ePerm g i s) r) = R_id0) ↔
          (∀ k : Fin b.1 × Fin 4, g k r = R_id0 k.1 k.2) := fun g => by
        constructor <;> intro h
        · intro ⟨i, s⟩; exact congrFun (congrFun h i) s
        · ext i s; exact h (i, s)
      have hsum_g : (∑ g : Fin b.1 × Fin 4 → Equiv.Perm (Fin P.q),
          if (fun i s => (ePerm g i s) r) = R_id0 then pPerm (ePerm g) else 0) =
          ∏ k : Fin b.1 × Fin 4, ∑ σ : Equiv.Perm (Fin P.q),
            if σ r = R_id0 k.1 k.2 then pPerm1 k σ else 0 := by
        have h1 : ∀ g, (if (fun i s => (ePerm g i s) r) = R_id0 then pPerm (ePerm g) else 0) =
            ∏ k : Fin b.1 × Fin 4, if g k r =
                R_id0 k.1 k.2 then pPerm1 k (g k) else 0 := fun g => by
          rw [hiff_g, hprod_p]; by_cases hg : ∀ k, g k r = R_id0 k.1 k.2
          · simp [hg]
          · simp only [hg, ↓reduceIte]
            have hex : ∃ k0, g k0 r ≠ R_id0 k0.1 k0.2 := by
              by_contra hall; apply hg; intro k; by_contra hne; exact hall ⟨k, hne⟩
            obtain ⟨k0, hk0⟩ := hex
            exact (Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])).symm
        rw [Finset.sum_congr rfl (fun g _ => h1 g)]
        exact (Fintype.prod_sum _).symm
      rw [hsum_g]
      have hfac_q : ∀ k : Fin b.1 × Fin 4, (∑ σ : Equiv.Perm (Fin P.q),
          if σ r = R_id0 k.1 k.2 then pPerm1 k σ else 0) = 1 / (P.q : ℝ) := fun k =>
        hperm_unif r (R_id0 k.1 k.2)
      rw [Finset.prod_congr rfl (fun k _ => hfac_q k), Finset.prod_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, one_div_pow, Nat.cast_pow]
    have hseed_m : (∑ fs : Fin P.q → SeedRaw, if fs r = f0 then ∏ r', pSeedRaw (fs r') else 0) =
        pSeedRaw f0 :=
      prod_pi_eval_marginal (fun _ => SeedRaw) (fun _ => pSeedRaw) (fun _ => hpSeedRaw) r f0
    rw [hpi_perm, hseed_m]
    rfl
  -- Now apply `qRole_lift_eq61_ensemble` to `(pAll, projAll)` and get mixed-coord bound `≤ b * E0 *
  -- u`!
  have hq61_all := qRole_lift_eq61_ensemble T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost hs_eq
    (fun fy => fy.2) (fun fy => S_mask (fy.1 (eRF fy.2).1)) γ_1role hγ1_prob hγ1_left
    pAll hpAll projAll hmarg_all
  dsimp only at hq61_all
  have hprobe_all_ge : ∀ α : κ_all, ∀ i : Fin b.1,
      let Sbar_i := (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)
      (if 0 < Sbar_i ∧ Sbar_i < 1 then (1 : ℝ) else 0) +
        (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
          (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projAll α r) x *
            (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) ≤
      Sbar_i * (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
        permTestH0 P * min Sbar_i (1 - Sbar_i) := by
    intro α i Sbar_i
    have hcond_p := condRightDist_props hγ1_prob
    let p_α_i : Fin P.M0 → ℝ := fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
      ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
        (if x i = m then (1 : ℝ) else 0)
    have hp_α_i : IsProbDist p_α_i := by
      refine ⟨fun m => mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ =>
        Finset.sum_nonneg (fun x _ => mul_nonneg ((hcond_p.1 _).1 x) (by split_ifs <;>
            norm_num)))), ?_⟩
      dsimp [p_α_i]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hr1 : ∀ r, (∑ m : Fin P.M0, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projAll α r) x * (if x i = m then (1 : ℝ) else 0)) = 1 := by
        intro r; rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
        exact (hcond_p.1 _).2
      simp_rw [hr1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      exact one_div_mul_cancel hqR.ne'
    have hg_bnd := mainG_bounds T P hm hn hr hp_α_i
    have hCm := permTestCmain_bounds P
    have hRa_bnd := hD1_bnd.2.2.2.2
    have hCm_sub_Ra : permTestCmain P - permTestRa P = (P.B : ℝ) + permTestDs P := by
      unfold permTestRa permTestCmain; ring
    have hg_sub_le : -(2 * (P.B : ℝ)) ≤ mainG T P p_α_i - permTestCmain P + permTestRa P := by
      linarith [hg_bnd.1, hCm.2.1, hRa_bnd.2.2.1]
    have hH0_gt : 2 * (P.B : ℝ) + 1 ≤ permTestH0 P / (P.q : ℝ) := by
      unfold permTestH0
      have hs0_ge : (2 ^ 14 * P.q * P.B : ℝ) ≤ (P.s0 : ℝ) := by
        exact_mod_cast (show 2 ^ 14 * P.q * P.B ≤ P.s0 from by unfold CompilerParams.s0; omega)
      rw [le_div_iff₀ hqR]
      have hB_nn : (0 : ℝ) ≤ (P.B : ℝ) := Nat.cast_nonneg _
      have hq32R : (32 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast hq32
      nlinarith
    have herr_nn : 0 ≤ 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
        condRightDist γ_1role (projAll α r) x *
          (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun x _ =>
        mul_nonneg ((hcond_p.1 _).1 x) (by split_ifs <;> norm_num))))
    by_cases hall_act : ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true
    · have hS1 : Sbar_i = 1 := by
        dsimp [Sbar_i]; simp only [hall_act, ↓reduceIte, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hqR.ne'
      rw [hS1]; simp only [lt_self_iff_false, and_false, ↓reduceIte, sub_self, min_zero, mul_zero,
        add_zero, one_mul, zero_add, hall_act]
      let xs : Fin P.q → Fin P.M0 := fun r => (projAll α r).2 i
      have hxs_eq : xs = probeNoiseTuple P (fun r' => (α.1 i ·) r')
          (fun ℓ r' => stepDetCenter P b.1 (S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')))
            (pFib (α.2.1 r' (fun i' s => (α.1 i' s) r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          (α.2.2 i).1 := by
        ext r; dsimp [xs, projAll]; simp [hall_act]
      have hlat : ∀ s : Fin 4, isLatinTuple P.q (fun r => (α.1 i s) r) = true := fun s => by
        unfold isLatinTuple; rw [decide_eq_true_eq]
        intro x; exact ⟨(α.1 i s).symm x, (α.1 i s).apply_symm_apply x⟩
      have hpr := probeHeightQ_disjoint_err_lower T P hm hn hr (fun r' => (α.1 i ·) r')
        (fun ℓ r' => stepDetCenter P b.1 (S_mask (α.2.1 r' (fun i' s => (α.1 i' s) r')))
          (pFib (α.2.1 r' (fun i' s => (α.1 i' s) r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
        (fun s => Or.inr (hlat s))
      have hval := hpr.1 (α.2.2 i).1
      rw [← hxs_eq] at hval
      -- Use 3-line probe bound for THIS realization `xs`!
      have hmain_ge : (probeHeightQ T P xs : ℝ) - 2 * (P.B : ℝ) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
            (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) ≤ mainG T P p_α_i := by
        let qIdx : ℕ := P.M0 * P.M0 + tupleToNat P.M0 P.q xs
        have hM0_pos : 0 < P.M0 := by
          unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
        have hqIdx_lt : qIdx < P.M0 * P.M0 + P.M0 ^ P.q :=
          Nat.add_lt_add_left (tupleToNat_lt hM0_pos P.q xs) _
        have hle_sup : mainBayesLoss T P ⟨qIdx, hqIdx_lt⟩ p_α_i ≤ mainG T P p_α_i := by
          unfold mainG; exact Finset.le_sup' (fun q' => mainBayesLoss T P q' p_α_i)
            (Finset.mem_univ ⟨qIdx, hqIdx_lt⟩)
        refine le_trans ?_ hle_sup
        unfold mainBayesLoss
        refine Finset.le_inf' _ _ (fun aMain _ => ?_)
        have hnat_eq : natToTuple hM0_pos P.q (qIdx - P.M0 * P.M0) = xs := by
          have hsub : qIdx - P.M0 * P.M0 = tupleToNat P.M0 P.q xs := by dsimp [qIdx]; omega
          rw [hsub]; ext r; exact digitAt_tupleToNat hM0_pos P.q xs r
        have hcost_pt : mainQuestionCostQ T P (xs aMain).1 qIdx aMain.1 =
            (P.q : ℚ) * probeHeightQ T P xs := by
          unfold mainQuestionCostQ
          have hnlt : ¬ qIdx < P.M0 * P.M0 := by dsimp [qIdx]; omega
          simp only [hnlt, ↓reduceIte, hnat_eq, hval, aMain.2, ↓reduceDIte]
        have hterm_ge : p_α_i (xs aMain) * (mainQuestionCostQ T P (xs aMain).1 qIdx aMain.1 : ℝ) ≤
            ∑ m : Fin P.M0, p_α_i m * (mainQuestionCostQ T P m.1 qIdx aMain.1 : ℝ) :=
          Finset.single_le_sum (fun m _ => mul_nonneg (hp_α_i.1 m) (Rat.cast_nonneg.mpr
            ((mainQuestionCostQ_bounds_and_zero T P hm hn hr m.1 qIdx).1 aMain).1))
            (Finset.mem_univ (xs aMain))
        have hp_ge : (1 / (P.q : ℝ)) * ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projAll α aMain) x * (if x i = xs aMain then (1 : ℝ) else 0) ≤
            p_α_i (xs aMain) := by
          dsimp [p_α_i]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun r _ => Finset.sum_nonneg
            (fun x _ => mul_nonneg ((hcond_p.1 _).1 x) (by split_ifs <;> norm_num)))
            (Finset.mem_univ aMain)) (by positivity)
        have hpr_pos : (0 : ℝ) < (probeHeightQ T P xs : ℝ) ∧
            (probeHeightQ T P xs : ℝ) < 2 * (P.B : ℝ) := by
          have h := probeHeightQ_bounds T P hm hn hr xs
          exact ⟨Rat.cast_pos.mpr h.1, by exact_mod_cast h.2⟩
        have hq_cancel : ((1 / (P.q : ℝ)) * ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projAll α aMain) x * (if x i = xs aMain then (1 : ℝ) else 0)) *
            ((P.q : ℝ) * (probeHeightQ T P xs : ℝ)) =
            (probeHeightQ T P xs : ℝ) * ∑ x : Word P.M0 b.1,
              condRightDist γ_1role (projAll α aMain) x * (if x i =
                  xs aMain then (1 : ℝ) else 0) := by
          field [hqR.ne']
        have hsum_eq1 : (∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α aMain) x *
            (if x i = xs aMain then (1 : ℝ) else 0)) =
            1 - ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α aMain) x *
              (if x i ≠ xs aMain then (1 : ℝ) else 0) := by
          have hpt : ∀ x : Word P.M0 b.1, condRightDist γ_1role (projAll α aMain) x *
              (if x i = xs aMain then (1 : ℝ) else 0) =
              condRightDist γ_1role (projAll α aMain) x -
              condRightDist γ_1role (projAll α aMain) x *
                (if x i ≠ xs aMain then (1 : ℝ) else 0) := fun x => by
            by_cases h : x i = xs aMain <;> simp [h]
          rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib,
            (hcond_p.1 _).2]
        have herr_r_le : ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α aMain) x *
            (if x i ≠ (projAll α aMain).2 i then (1 : ℝ) else 0) ≤
            ∑ r : Fin P.q, ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
              (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) :=
          Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun x _ => mul_nonneg
            ((hcond_p.1 _).1 x) (by split_ifs <;> norm_num))) (Finset.mem_univ aMain)
        have hxs_a : xs aMain = (projAll α aMain).2 i := rfl
        rw [hcost_pt] at hterm_ge
        push_cast at hterm_ge
        have hmul_cost := mul_le_mul_of_nonneg_right hp_ge (by positivity :
          0 ≤ (P.q : ℝ) * (probeHeightQ T P xs : ℝ))
        rw [hq_cancel, hsum_eq1, ← hxs_a] at hmul_cost
        nlinarith [herr_r_le, hpr_pos.1, hpr_pos.2]
      have hsub_ge : ((probeHeightQ T P xs : ℝ) - ((P.B : ℝ) + permTestDs P)) -
          2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projAll α r) x *
              (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) ≤
          mainG T P p_α_i - permTestCmain P + permTestRa P := by linarith
      exact hsub_ge
    · by_cases hnone : ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = false
      · have hS0 : Sbar_i = 0 := by
          dsimp [Sbar_i]
          have h0 : ∑ r : Fin P.q, (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true
              then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero (fun r _ => by simp [hnone r])
          rw [h0, mul_zero]
        rw [hS0]; simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_mul, sub_zero, min_self,
          add_zero, hall_act]; linarith
      · have hmix_1 : 1 / (P.q : ℝ) ≤ Sbar_i ∧ Sbar_i ≤ 1 - 1 / (P.q : ℝ) := by
          have hex_t : ∃ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true := by
            by_contra hall; apply hnone; intro r; by_cases ht : S_mask _ i = true
            · exact (hall ⟨r, ht⟩).elim
            · exact Bool.eq_false_iff.mpr ht
          have hex_f : ∃ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = false := by
            by_contra hall; apply hall_act; intro r; by_contra hf
            exact hall ⟨r, Bool.eq_false_iff.mpr hf⟩
          obtain ⟨rt', hrt'⟩ := hex_t; obtain ⟨rf', hrf'⟩ := hex_f
          have hge1 : (1 : ℝ) ≤ ∑ r : Fin P.q,
              if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then (1 : ℝ) else 0 :=
            (show (1 : ℝ) = if S_mask (α.2.1 rt' (fun i' s => (α.1 i' s) rt')) i = true
              then 1 else 0 by simp [hrt']) ▸
              Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ rt')
          have hle_qm1 : (∑ r : Fin P.q,
              if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then (1 : ℝ) else 0) ≤
              (P.q : ℝ) - 1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rf')]
            have hf0 : (if S_mask (α.2.1 rf' (fun i' s => (α.1 i' s) rf')) i = true
                then (1 : ℝ) else 0) = 0 := by simp [hrf']
            have hrest : ∑ r ∈ Finset.univ.erase rf',
                (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then (1 : ℝ) else 0) ≤
                (P.q : ℝ) - 1 := by
              calc
                _ ≤ ∑ _r ∈ Finset.univ.erase rf', (1 : ℝ) :=
                  Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
                _ = ((P.q - 1 : ℕ) : ℝ) := by
                  simp [Finset.card_erase_of_mem (Finset.mem_univ rf')]
                _ = (P.q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
            linarith
          dsimp [Sbar_i]; constructor
          · rw [one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hge1 (by positivity)
          · have hqinv : (1 / (P.q : ℝ)) * ((P.q : ℝ) - 1) = 1 - 1 / (P.q : ℝ) := by
              field_simp [hqR.ne']
            linarith [mul_le_mul_of_nonneg_left hle_qm1 (by positivity : 0 ≤ 1 / (P.q : ℝ))]
        have hmin_ge : 1 / (P.q : ℝ) ≤ min Sbar_i (1 - Sbar_i) :=
          le_min hmix_1.1 (by linarith [hmix_1.2])
        have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
        have hprod_ge : 2 * (P.B : ℝ) + 1 ≤ permTestH0 P * min Sbar_i (1 - Sbar_i) := by
          have h1 : permTestH0 P * (1 / (P.q : ℝ)) = permTestH0 P / (P.q : ℝ) := by ring
          exact le_trans hH0_gt (h1 ▸ mul_le_mul_of_nonneg_left hmin_ge hH0_nn)
        have hS1 : Sbar_i ≤ 1 := by linarith [hmix_1.2, show (0 : ℝ) < 1 / (P.q : ℝ) by positivity]
        have hS0 : 0 ≤ Sbar_i := by linarith [hmix_1.1, show (0 : ℝ) < 1 / (P.q : ℝ) by positivity]
        have hterm1 : -(2 * (P.B : ℝ)) ≤ Sbar_i *
            (mainG T P p_α_i - permTestCmain P + permTestRa P) := by
          have h1 : Sbar_i * (-(2 * (P.B : ℝ))) ≤
              Sbar_i * (mainG T P p_α_i - permTestCmain P + permTestRa P) :=
            mul_le_mul_of_nonneg_left hg_sub_le hS0
          have h2 : -(2 * (P.B : ℝ)) ≤ Sbar_i * (-(2 * (P.B : ℝ))) := by
            nlinarith [show (0 : ℝ) ≤ (P.B : ℝ) from Nat.cast_nonneg _]
          linarith
        have hmix_ind : (if 0 < Sbar_i ∧ Sbar_i < 1 then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        have hextra_nn : 0 ≤ if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
            (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
            else 0 := by simp [hall_act]
        simp only [hall_act, ↓reduceIte] at *; linarith
  -- Sum over `α : κ_all`, noting `E[if allActive then probeHeightQ - (B + ds) else 0] ≥ 0`!
  have hprobe_exp_nn : ∀ i : Fin b.1, 0 ≤ ∑ α : κ_all, pAll α *
      (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
        (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) +
            permTestDs P) else 0) := by
    intro i
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg (fun π _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg (fun fs _ => ?_)
    by_cases ha : ∀ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true
    · simp only [ha, ↓reduceIte]
      have hlat : ∀ s : Fin 4, isLatinTuple P.q (fun r => (π i s) r) = true := fun s => by
        unfold isLatinTuple; rw [decide_eq_true_eq]
        intro x; exact ⟨(π i s).symm x, (π i s).apply_symm_apply x⟩
      have hpr := (probeHeightQ_disjoint_err_lower T P hm hn hr (fun r' => (π i ·) r')
        (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
          (pFib (fs r' (fun i' s => (π i' s) r'))) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
        (fun s => Or.inr (hlat s))).2.2 hlat
      have hsplit_pv : (∑ pv : Fin b.1 → PosChoice, pAll ⟨π, fs, pv⟩ *
          ((probeHeightQ T P (fun r => (projAll ⟨π, fs, pv⟩ r).2 i) : ℝ) -
            ((P.B : ℝ) + permTestDs P))) =
          pPerm π * (∏ r, pSeedRaw (fs r)) *
          ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            ((probeHeightQ T P (probeNoiseTuple P (fun r' => (π i ·) r')
              (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
                (pFib (fs r' (fun i' s => (π i' s) r')))
                (prodStepEquiv P b.1 (i, ℓ.castSucc))) η) : ℝ) -
              ((P.B : ℝ) + permTestDs P)) := by
        have hpos_m : ∀ (pc0 : PosChoice),
            (∑ pv : Fin b.1 → PosChoice, if pv i = pc0 then
              ∏ j : Fin b.1, posProb π fs j (pv j) else 0) = posProb π fs i pc0 :=
          fun pc0 => prod_pi_eval_marginal (fun _ => PosChoice) (posProb π fs) (hposProb π fs) i pc0
        have hpt_pv : ∀ pv : Fin b.1 → PosChoice, pAll ⟨π, fs, pv⟩ *
            ((probeHeightQ T P (fun r => (projAll ⟨π, fs, pv⟩ r).2 i) : ℝ) -
              ((P.B : ℝ) + permTestDs P)) =
            pPerm π * (∏ r, pSeedRaw (fs r)) * ((∏ j : Fin b.1, posProb π fs j (pv j)) *
              ((probeHeightQ T P (probeNoiseTuple P (fun r' => (π i ·) r')
                (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
                  (pFib (fs r' (fun i' s => (π i' s) r')))
                  (prodStepEquiv P b.1 (i, ℓ.castSucc))) (pv i).1) : ℝ) -
                ((P.B : ℝ) + permTestDs P))) := fun pv => by
          have hxs : (fun r => (projAll ⟨π, fs, pv⟩ r).2 i) =
              probeNoiseTuple P (fun r' => (π i ·) r')
                (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
                  (pFib (fs r' (fun i' s => (π i' s) r')))
                  (prodStepEquiv P b.1 (i, ℓ.castSucc))) (pv i).1 := by
            ext r; dsimp [projAll]; simp [ha]
          rw [hxs]; dsimp [pAll]; ring
        rw [Finset.sum_congr rfl (fun pv _ => hpt_pv pv), ← Finset.mul_sum]
        congr 1
        have hsplit_i : (∑ pv : Fin b.1 → PosChoice, (∏ j : Fin b.1, posProb π fs j (pv j)) *
            ((probeHeightQ T P (probeNoiseTuple P (fun r' => (π i ·) r')
              (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
                (pFib (fs r' (fun i' s => (π i' s) r')))
                (prodStepEquiv P b.1 (i, ℓ.castSucc))) (pv i).1) : ℝ) -
              ((P.B : ℝ) + permTestDs P))) =
            ∑ pc0 : PosChoice, posProb π fs i pc0 *
              ((probeHeightQ T P (probeNoiseTuple P (fun r' => (π i ·) r')
                (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
                  (pFib (fs r' (fun i' s => (π i' s) r')))
                  (prodStepEquiv P b.1 (i, ℓ.castSucc))) pc0.1) : ℝ) -
                ((P.B : ℝ) + permTestDs P)) := by
          have h1 : ∀ pv, (∏ j : Fin b.1, posProb π fs j (pv j)) *
              ((probeHeightQ T P _ : ℝ) - ((P.B : ℝ) + permTestDs P)) =
              ∑ pc0 : PosChoice, (if pv i = pc0 then ∏ j : Fin b.1, posProb π fs j (pv j) else 0) *
                ((probeHeightQ T P (probeNoiseTuple P (fun r' => (π i ·) r')
                  (fun ℓ r' => stepDetCenter P b.1 (S_mask (fs r' (fun i' s => (π i' s) r')))
                    (pFib (fs r' (fun i' s => (π i' s) r')))
                    (prodStepEquiv P b.1 (i, ℓ.castSucc))) pc0.1) : ℝ) -
                  ((P.B : ℝ) + permTestDs P)) := fun pv => by
            rw [Finset.sum_eq_single (pv i)]
            · simp
            · intro pc0 _ hne; simp [hne.symm]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          rw [Finset.sum_congr rfl (fun pv _ => h1 pv), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun pc0 _ => by rw [← Finset.sum_mul, hpos_m pc0])
        rw [hsplit_i, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun η _ => ?_)
        dsimp [posProb]; simp only [ha, ↓reduceIte]
        simp_rw [Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
        simp [Finset.sum_ite_eq']
      rw [hsplit_pv]
      exact mul_nonneg (mul_nonneg (hpPerm.1 π) (Finset.prod_nonneg (fun r _ => hpSeedRaw.1 _)))
        hpr
    · simp only [ha, ↓reduceIte, mul_zero, Finset.sum_const_zero, le_rfl]
  have hSbar_sum_eq : ∑ α : κ_all, pAll α * ∑ i : Fin b.1,
      ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) =
      ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
        (if S_mask R i then (1 : ℝ) else 0) := by
    have hsplit : (∑ α : κ_all, pAll α * ∑ i : Fin b.1,
        ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0))) =
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ α : κ_all, pAll α *
          ∑ i : Fin b.1, (if S_mask (projAll α r).1 ((eRF (projAll α r).2).1) |> fun _ =>
            S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      simp_rw [← Finset.mul_sum]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hrew : ∀ i, S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i =
          S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i := fun i => by
        have hR : (eRF (projAll α r).2).1 = fun i' s => (α.1 i' s) r := by
          ext i' s; dsimp [projAll]; split_ifs
          · exact mainRaw_mainIdxEncode P _ _ _ s
          · exact mainRaw_mainIdxEncode P _ _ _ s
        rw [hR]; rfl
      simp_rw [hrew]; ring
    have hrole : ∀ r : Fin P.q, (∑ α : κ_all, pAll α * ∑ i : Fin b.1,
        (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0)) =
        ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
          (if S_mask R i then (1 : ℝ) else 0) := by
      intro r
      have hmarg_m : (∑ α : κ_all, pAll α * ∑ i : Fin b.1,
          (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0)) =
          ∑ y : Ω1, margRight γ_1role y * ∑ i : Fin b.1,
            (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := by
        have hpt : ∀ α : κ_all, pAll α * ∑ i : Fin b.1,
            (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0) =
            ∑ y : Ω1, (if projAll α r = y then pAll α else 0) * ∑ i : Fin b.1,
              (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := fun α => by
          rw [Finset.sum_eq_single (projAll α r)]
          · simp
          · intro y _ hy; simp [hy.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmarg_all r y])
      rw [hmarg_m]
      have hswap : (∑ y : Ω1, margRight γ_1role y * ∑ i : Fin b.1,
          (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0)) =
          ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy * ∑ i : Fin b.1,
            (if S_mask (xy.2.1 (eRF xy.2.2).1) i then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← Finset.sum_mul]; rfl
      rw [hswap, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
      have hu_eq_mr : uRaw = margRight γRaw := by ext R_id; exact (hraw_cpl.2.2.1 R_id).symm
      have hcollapse : (∑ y_id : Word P.M0 b.1, ∑ f : SeedRaw, ∑ x_tr : Word P.M0 b.1,
          γ_1role (x_tr, (f, y_id)) * ∑ i : Fin b.1,
              (if S_mask (f (eRF y_id).1) i then (1 : ℝ) else 0)) =
          ∑ R_tr : Word (Fin 4 → Fin P.q) b.1, pRaw R_tr * ∑ i : Fin b.1,
            (if S_mask R_tr i then (1 : ℝ) else 0) := by
        rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
        have hstep1 : ∀ R_id, (∑ y_fib_id, ∑ f : SeedRaw, ∑ R_tr, ∑ y_fib_tr,
            γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
              ∑ i : Fin b.1, (if S_mask (f (eRF (eRF.symm (R_id,
                  y_fib_id))).1) i then (1 : ℝ) else 0)) =
            ∑ R_tr, γRaw (R_tr, R_id) * ∑ i : Fin b.1, (if S_mask R_tr i then (1 : ℝ) else 0) := by
          intro R_id
          have h1 : ∀ y_fib_id f R_tr y_fib_tr,
              (eRF (eRF.symm (R_id, y_fib_id))).1 = R_id := fun _ _ _ _ => rfl
          rw [Finset.sum_comm]
          have hf_step : ∀ f : SeedRaw, (∑ y_fib_id, ∑ R_tr, ∑ y_fib_tr,
              γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
                ∑ i : Fin b.1, (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
              pSeedRaw f * uRaw R_id * ∑ i : Fin b.1,
                  (if S_mask (f R_id) i then (1 : ℝ) else 0) := by
            intro f
            rw [Finset.sum_comm]
            have hR_s : ∑ R_tr, ∑ y_fib_id, ∑ y_fib_tr,
                γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
                uRaw R_id * pSeedRaw f := by
              rw [Finset.sum_eq_single (f R_id)]
              · have hpt : ∀ y_fib_id, ∑ y_fib_tr,
                    γ_1role (eRF.symm (f R_id, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
                    uRaw R_id * pSeedRaw f * pIdealFib (f R_id) y_fib_id := fun y_fib_id => by
                  have h2 : ∀ y_fib_tr, γ_1role (eRF.symm (f R_id, y_fib_tr),
                      (f, eRF.symm (R_id, y_fib_id))) =
                      uRaw R_id * pSeedRaw f * γFib (f R_id) (y_fib_tr,
                          y_fib_id) := fun y_fib_tr => by
                    rw [hγ1_eq]; simp
                  simp_rw [h2, ← Finset.mul_sum]
                  congr 1; exact congrFun (hfib_cpl.1 (f R_id)).2.2.2 y_fib_id
                simp_rw [hpt, ← Finset.mul_sum, (hfib_cpl.1 (f R_id)).2.1.2, mul_one]
              · intro R_tr _ hne; refine Finset.sum_eq_zero (fun _ _ =>
                  Finset.sum_eq_zero (fun _ _ => by rw [hγ1_eq]; simp [hne]))
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            simp_rw [← Finset.sum_mul]
            rw [hR_s]; ring
          rw [Finset.sum_congr rfl (fun f _ => hf_step f)]
          have hgrp : (∑ f : SeedRaw, pSeedRaw f * uRaw R_id *
              ∑ i : Fin b.1, (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
              ∑ R_tr : Word (Fin 4 → Fin P.q) b.1,
                (∑ f : SeedRaw, if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
                  ∑ i : Fin b.1, (if S_mask R_tr i then (1 : ℝ) else 0) := by
            have hpt : ∀ f : SeedRaw, pSeedRaw f * uRaw R_id *
                ∑ i : Fin b.1, (if S_mask (f R_id) i then (1 : ℝ) else 0) =
                ∑ R_tr, (if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
                  ∑ i : Fin b.1, (if S_mask R_tr i then (1 : ℝ) else 0) := fun f => by
              rw [Finset.sum_eq_single (f R_id)]
              · simp
              · intro R_tr _ hne; simp [hne.symm]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            rw [Finset.sum_congr rfl (fun f _ => hpt f), Finset.sum_comm]
            refine Finset.sum_congr rfl (fun R_tr _ => by
              simp_rw [← Finset.sum_mul])
          rw [hgrp]
          refine Finset.sum_congr rfl (fun R_tr _ => ?_)
          have hm1 := prod_pi_eval_marginal (fun _ => Word (Fin 4 → Fin P.q) b.1)
            (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id R_tr
          rw [hm1, mul_comm _ (uRaw _), hu_eq_mr]
          by_cases hu0 : margRight γRaw R_id = 0
          · have h0 : γRaw (R_tr, R_id) = 0 := by
              have hsum : ∑ R', γRaw (R', R_id) = margRight γRaw R_id := rfl
              rw [hu0] at hsum
              exact le_antisymm (le_trans (Finset.single_le_sum (fun R' _ => hraw_cpl.1.1 _)
                (Finset.mem_univ R_tr)) hsum.le) (hraw_cpl.1.1 _)
            rw [hu0, zero_mul, h0, zero_mul]
          · simp only [condRightDist, hu0, ↓reduceIte]
            rw [mul_div_cancel₀ _ hu0]
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun R_tr _ => by
          rw [← Finset.sum_mul]; congr 1; exact congrFun hraw_cpl.2.1 R_tr)
      exact hcollapse
    rw [hsplit]
    simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hqR.ne', one_mul]
  have herr_sum_all : (∑ α : κ_all, pAll α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
      ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
        (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) ≤
      2 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u) := by
    have heq : (∑ α : κ_all, pAll α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
          (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) =
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ α : κ_all, pAll α * ∑ i : Fin b.1,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
            (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      simp_rw [← Finset.mul_sum]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl
        (fun x _ => by ring))
    have hrole : ∀ r : Fin P.q, (∑ α : κ_all, pAll α * ∑ i : Fin b.1,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
          (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) =
        ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
          ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) := by
      intro r
      have hsplit : (∑ α : κ_all, pAll α * ∑ i : Fin b.1,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
            (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0)) =
          ∑ y : Ω1, margRight γ_1role y * ∑ x : Word P.M0 b.1,
            condRightDist γ_1role y x * ∑ i : Fin b.1, (if x i ≠ y.2 i then (1 : ℝ) else 0) := by
        have hpt : ∀ α : κ_all, pAll α * ∑ i : Fin b.1, ∑ x,
            condRightDist γ_1role (projAll α r) x *
                (if x i ≠ (projAll α r).2 i then (1 : ℝ) else 0) =
            ∑ y : Ω1, (if projAll α r = y then pAll α else 0) * ∑ x,
              condRightDist γ_1role y x * ∑ i, (if x i ≠ y.2 i then (1 : ℝ) else 0) := fun α => by
          rw [Finset.sum_eq_single (projAll α r)]
          · simp only [↓reduceIte]; congr 1; rw [Finset.sum_comm]
          · intro y _ hy; simp [hy.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmarg_all r y])
      rw [hsplit, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hy : margRight γ_1role y = 0
      · have h0 : γ_1role (x, y) = 0 := by
          have hsum : ∑ x', γ_1role (x', y) = margRight γ_1role y := rfl
          rw [hy] at hsum
          exact le_antisymm (le_trans (Finset.single_le_sum (fun x' _ => hγ1_prob.1 (x', y))
            (Finset.mem_univ x)) hsum.le) (hγ1_prob.1 (x, y))
        rw [hy, zero_mul, h0, zero_mul]
      · simp only [condRightDist, hy, ↓reduceIte]; rw [← mul_assoc, mul_div_cancel₀ _ hy]
    rw [heq]; simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hγ1_edits (by positivity : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ))
    linarith
  have hmix_bound : (∑ α : κ_all, pAll α * ∑ i : Fin b.1,
      if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
        ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
      then (1 : ℝ) else 0) ≤ (b.1 : ℝ) * (permTestE0 P : ℝ) * u := by
    have hsum_ge := Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => hprobe_all_ge α i)) (hpAll.1 α))
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_ge
    have hE0_le : 1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
        4 * (2 * (P.B : ℝ) + permTestH0 P) + 2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8) ≤
        (permTestE0 P : ℝ) := by
      unfold permTestE0 permTestH0
      have hdm := Nat.div_add_mod P.s0 8
      have hml := Nat.mod_lt P.s0 (by norm_num : 0 < 8)
      have hs0_le : (P.s0 : ℝ) ≤ 8 * ((P.s0 / 8 : ℕ) : ℝ) + 8 := by
        exact_mod_cast (by omega : P.s0 ≤ 8 * (P.s0 / 8) + 8)
      have hB1 : (1 : ℝ) ≤ (P.B : ℝ) := by
        exact_mod_cast (show 1 ≤ P.B from by unfold CompilerParams.B; omega)
      have hq32R : (32 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast hq32
      have hBq : (4 : ℝ) ≤ 2 * (P.B : ℝ) * (P.q : ℝ) := by nlinarith
      push_cast; nlinarith
    have hSbar_rew : ∀ α : κ_all, ∀ i : Fin b.1,
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0) =
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0) := by
      intro α i; congr 1; refine Finset.sum_congr rfl (fun r _ => ?_)
      have hR : (eRF (projAll α r).2).1 = fun i' s => (α.1 i' s) r := by
        ext i' s; dsimp [projAll]; split_ifs
        · exact mainRaw_mainIdxEncode P _ _ _ s
        · exact mainRaw_mainIdxEncode P _ _ _ s
      rw [hR]; rfl
    have hRHS_split : (∑ α : κ_all, pAll α * ∑ i : Fin b.1,
        (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) *
          (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
              (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
         permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0))
          (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)))) =
        (∑ α : κ_all, pAll α * ∑ i : Fin b.1,
          (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0)) *
            (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              ∑ x : Word P.M0 b.1, condRightDist γ_1role (projAll α r) x *
                (if x i = m then (1 : ℝ) else 0)) - permTestCmain P) +
           permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0))
            (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((projAll α r).1 (eRF (projAll α r).2).1) i then (1 : ℝ) else 0)))) +
        permTestRa P * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
          (if S_mask R i then (1 : ℝ) else 0) := by
      rw [← hSbar_sum_eq, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hSbar_rew α i]; ring
    have hprobe_tot_nn : 0 ≤ ∑ α : κ_all, pAll α * ∑ i : Fin b.1,
        if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
          (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
        else 0 := by
      have hswap : (∑ α : κ_all, pAll α * ∑ i : Fin b.1,
          if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
            (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) =
          ∑ i : Fin b.1, ∑ α : κ_all, pAll α *
            (if ∀ r, S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i = true then
              (probeHeightQ T P (fun r => (projAll α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
            else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hswap]; exact Finset.sum_nonneg (fun i _ => hprobe_exp_nn i)
    have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
    have h2BH0 : (2 * (P.B : ℝ) + permTestH0 P) *
        (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy * ∑ i : Fin b.1,
          |permTestTheta P (pbuf xy.1 i) - (if S_mask (xy.2.1 (eRF xy.2.2).1) i then 1 else 0)|) ≤
        (2 * (P.B : ℝ) + permTestH0 P) * (4 * ((b.1 : ℝ) * u)) :=
      mul_le_mul_of_nonneg_left hγ1_mask (by positivity)
    have hE0_mul : (b.1 : ℝ) * (1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
        4 * (2 * (P.B : ℝ) + permTestH0 P) +
        2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8)) * u ≤
        (b.1 : ℝ) * (permTestE0 P : ℝ) * u := by
      have h1 := mul_le_mul_of_nonneg_left hE0_le hb_pos.le
      exact mul_le_mul_of_nonneg_right h1 hu0.le
    have hfib_h := hfib_cpl.2.2
    linarith [hsum_ge, hRHS_split, hq61_all, hH_px, hraw_nn, hfib_h, h2BH0, herr_sum_all,
      hprobe_tot_nn, hE0_mul, show (b.1 : ℝ) * s ≤ (b.1 : ℝ) * u from
        mul_le_mul_of_nonneg_left hsu1 hb_pos.le]
  -- §6.4: ANOVA off-diagonal correlation -> S_det extraction
  have hp_mask_var : ∑ i : Fin b.1, p_mask i * (1 - p_mask i) ≤
      (b.1 : ℝ) * (permTestE0 P : ℝ) * u := by
    let r0 : Fin P.q := ⟨0, hq⟩
    let r1 : Fin P.q := ⟨1, by omega⟩
    have hne01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
    let ePermFlat : (Fin (b.1 * 4) → Equiv.Perm (Fin P.q)) ≃ PermSpace :=
      { toFun := fun g i s => g ⟨i.1 * 4 + s.1, by
          calc
            i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
            _ = (i.1 + 1) * 4 := by ring
            _ ≤ b.1 * 4 := Nat.mul_le_mul_right _ i.2⟩
        invFun := fun π k => π ⟨k.1 / 4, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
          ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
        left_inv := fun g => by
          ext k x; dsimp
          have hk : (⟨(k.1 / 4) * 4 + k.1 % 4, by
              calc
                (k.1 / 4) * 4 + k.1 % 4 = k.1 := by
                  have := Nat.div_add_mod k.1 4; omega
                _ < b.1 * 4 := k.2⟩ : Fin (b.1 * 4)) = k := by
            ext; have := Nat.div_add_mod k.1 4; omega
          rw [hk]
        right_inv := fun π => by
          ext i s x; dsimp
          have h1 : (⟨(i.1 * 4 + s.1) / 4, by
              calc
                (i.1 * 4 + s.1) / 4 = i.1 := by
                  rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
                    Nat.div_eq_of_lt s.2, zero_add]
                _ < b.1 := i.2⟩ : Fin b.1) = i := by
            ext; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
              Nat.div_eq_of_lt s.2, zero_add]
          have h2 : (⟨(i.1 * 4 + s.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = s := by
            ext; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
          rw [h1, h2] }
    have hq_pow_eq : ((P.q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ))) = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ) := by
      rw [zpow_neg, zpow_natCast, one_div, Nat.cast_pow]
    have hperm_pair : ∀ x x' : Fin (b.1 * 4) → Fin P.q,
        (∑ π : PermSpace, pPerm π *
          (if (fun i s => (π i s) r0) = (rawSlotFlatEquiv P.q b.1).symm x ∧
              (fun i s => (π i s) r1) = (rawSlotFlatEquiv P.q b.1).symm x' then (1 : ℝ) else 0)) =
        (P.q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
          ∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((P.q - 1 : ℕ) : ℝ) else 0 := by
      intro x x'
      rw [← Fintype.sum_equiv ePermFlat _ _ (fun _ => rfl)]
      have hc_eq : (Fintype.card PermSpace : ℝ) =
          ((Fintype.card (Equiv.Perm (Fin P.q)) : ℕ) : ℝ) ^ (b.1 * 4) := by
        have h1 : Fintype.card PermSpace = (Fintype.card (Equiv.Perm (Fin P.q))) ^ (b.1 * 4) := by
          simp [PermSpace, ← pow_mul, mul_comm]
        rw [h1, Nat.cast_pow]
      have hiff : ∀ g : Fin (b.1 * 4) → Equiv.Perm (Fin P.q),
          ((fun i s => ePermFlat g i s r0) = (rawSlotFlatEquiv P.q b.1).symm x ∧
           (fun i s => ePermFlat g i s r1) = (rawSlotFlatEquiv P.q b.1).symm x') ↔
          (∀ k : Fin (b.1 * 4), g k r0 = x k ∧ g k r1 = x' k) := fun g => by
        constructor <;> intro h
        · intro k
          have h0 := congrFun (congrFun h.1 ⟨k.1 / 4,
              Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩)
            ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
          have h1 := congrFun (congrFun h.2 ⟨k.1 / 4,
              Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩)
            ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
          dsimp [ePermFlat, rawSlotFlatEquiv] at h0 h1
          have hk : (⟨(k.1 / 4) * 4 + k.1 % 4, by
              have := Nat.div_add_mod k.1 4; omega⟩ : Fin (b.1 * 4)) = k := by
            ext; have := Nat.div_add_mod k.1 4; omega
          rw [hk] at h0 h1; exact ⟨h0, h1⟩
        · constructor <;> ext i s <;> exact (h _).1 <|> exact (h _).2
      have hprod_g : ∀ g : Fin (b.1 * 4) → Equiv.Perm (Fin P.q),
          pPerm (ePermFlat g) *
            (if (fun i s => ePermFlat g i s r0) = (rawSlotFlatEquiv P.q b.1).symm x ∧
                (fun i s => ePermFlat g i s r1) = (rawSlotFlatEquiv P.q b.1).symm x'
             then (1 : ℝ) else 0) =
          ∏ k : Fin (b.1 * 4),
            if g k r0 = x k ∧ g k r1 = x' k then
              1 / ((Fintype.card (Equiv.Perm (Fin P.q)) : ℕ) : ℝ) else 0 := fun g => by
        rw [hiff]
        by_cases hg : ∀ k, g k r0 = x k ∧ g k r1 = x' k
        · simp only [hg, ↓reduceIte, mul_one, Finset.prod_const, Finset.card_fin, pPerm, hc_eq,
            one_div_pow]
        · simp only [hg, ↓reduceIte, mul_zero]
          have hex : ∃ k0, ¬ (g k0 r0 = x k0 ∧ g k0 r1 = x' k0) := by
            by_contra hall; apply hg; intro k; by_contra hne; exact hall ⟨k, hne⟩
          obtain ⟨k0, hk0⟩ := hex
          exact (Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])).symm
      rw [Finset.sum_congr rfl (fun g _ => hprod_g g), ← Fintype.prod_sum]
      have hpt : ∀ k : Fin (b.1 * 4),
          (∑ σ : Equiv.Perm (Fin P.q), if σ r0 = x k ∧ σ r1 = x' k then
            1 / ((Fintype.card (Equiv.Perm (Fin P.q)) : ℕ) : ℝ) else 0) =
          (1 / (P.q : ℝ)) * (if x' k ≠ x k then 1 / ((P.q - 1 : ℕ) : ℝ) else 0) := fun k => by
        rw [perm_two_coord_offdiag (by omega : 2 ≤ P.q) r0 r1 hne01 (x k) (x' k)]
        split_ifs <;> simp [div_eq_mul_inv, mul_comm]
      simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, one_div,
        ← zpow_neg, zpow_natCast, inv_pow, ← zpow_neg]
      rfl
    have hi_le : ∀ i : Fin b.1, p_mask i * (1 - p_mask i) ≤ ∑ α : κ_all, pAll α *
        (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
          ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
        then (1 : ℝ) else 0) := by
      intro i
      let f_i : (Fin (b.1 * 4) → Fin P.q) → SeedRaw → ℝ := fun x s =>
        if S_mask (s ((rawSlotFlatEquiv P.q b.1).symm x)) i then (1 : ℝ) else 0
      have hf01 : ∀ x s, f_i x s = 0 ∨ f_i x s = 1 := fun x s => by
        dsimp [f_i]; split_ifs <;> simp
      have hba := boolean_anova_offdiag_corr hq32 hpSeedRaw f_i hf01
      have hp_eq : (∑ x : Fin (b.1 * 4) → Fin P.q, ∑ s : SeedRaw,
          (P.q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) * pSeedRaw s * f_i x s) = p_mask i := by
        rw [← Equiv.sum_comp (rawSlotFlatEquiv P.q b.1), Finset.sum_comm]
        have h1 : ∀ R_id, (∑ s : SeedRaw, (P.q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) * pSeedRaw s *
            f_i (rawSlotFlatEquiv P.q b.1 R_id) s) =
            uRaw R_id * ∑ R_tr, condRightDist γRaw R_id R_tr *
              (if S_mask R_tr i then (1 : ℝ) else 0) := fun R_id => by
          rw [hq_pow_eq]; dsimp [f_i]; rw [huRaw_eq]
          simp only [(rawSlotFlatEquiv P.q b.1).symm_apply_apply]
          have hpt_s : ∀ s : SeedRaw, uRaw R_id * pSeedRaw s *
              (if S_mask (s R_id) i then (1 : ℝ) else 0) =
              ∑ R_tr, (if s R_id = R_tr then pSeedRaw s else 0) *
                (uRaw R_id * (if S_mask R_tr i then (1 : ℝ) else 0)) := fun s => by
            rw [Finset.sum_eq_single (s R_id)]
            · simp; ring
            · intro R_tr _ hne; simp [hne.symm]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          have hpt2 : (∑ s : SeedRaw, (1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)) * pSeedRaw s *
              (if S_mask (s R_id) i then (1 : ℝ) else 0)) =
              ∑ s : SeedRaw, uRaw R_id * pSeedRaw s *
                (if S_mask (s R_id) i then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl (fun s _ => by rw [huRaw_eq]; ring)
          rw [hpt2, Finset.sum_congr rfl (fun s _ => hpt_s s), Finset.sum_comm]
          simp_rw [← Finset.sum_mul, prod_pi_eval_marginal _ _ (fun R' => hcondRaw.1 R') R_id]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun R_tr _ => by ring)
        rw [Finset.sum_comm]
        simp_rw [h1]
        have hu_mr : uRaw = margRight γRaw := by
          ext R_id; rw [huRaw_eq R_id, (hraw_cpl.2.2.1 R_id)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun R_tr _ => ?_)
        rw [← Finset.sum_mul]
        have hsum_R : (∑ R_id, uRaw R_id * condRightDist γRaw R_id R_tr) = pRaw R_tr := by
          rw [hu_mr, hcondRaw.2 R_tr, hraw_cpl.2.1]
        have hrew : (∑ R_id, uRaw R_id * (condRightDist γRaw R_id R_tr *
            (if S_mask R_tr i then (1 : ℝ) else 0))) =
            (∑ R_id, uRaw R_id * condRightDist γRaw R_id R_tr) *
              (if S_mask R_tr i then (1 : ℝ) else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun R_id _ => by ring)
        rw [hrew, hsum_R, ← hp_mask_eq i]
      have hη_eq : (∑ x : Fin (b.1 * 4) → Fin P.q, ∑ x' : Fin (b.1 * 4) → Fin P.q,
          ∑ s : SeedRaw, ∑ s' : SeedRaw, (P.q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
            (∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((P.q - 1 : ℕ) : ℝ) else 0) *
            pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0)) =
          ∑ π : PermSpace, pPerm π * ∑ fs : Fin P.q → SeedRaw, (∏ r, pSeedRaw (fs r)) *
            (if S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
                S_mask (fs r1 (fun i' s => (π i' s) r1)) i then (1 : ℝ) else 0) := by
        have hsplit_fs : ∀ π : PermSpace,
            (∑ fs : Fin P.q → SeedRaw, (∏ r, pSeedRaw (fs r)) *
              (if S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
                  S_mask (fs r1 (fun i' s => (π i' s) r1)) i then (1 : ℝ) else 0)) =
            ∑ s : SeedRaw, ∑ s' : SeedRaw, pSeedRaw s * pSeedRaw s' *
              (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
                  S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0) := by
          intro π
          have hpt : ∀ fs : Fin P.q → SeedRaw,
              (∏ r, pSeedRaw (fs r)) *
                (if S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
                    S_mask (fs r1 (fun i' s => (π i' s) r1)) i then (1 : ℝ) else 0) =
              ∑ s : SeedRaw, ∑ s' : SeedRaw,
                (if fs r0 = s ∧ fs r1 = s' then ∏ r, pSeedRaw (fs r) else 0) *
                  (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
                      S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0) := by
            intro fs
            rw [Finset.sum_eq_single (fs r0)]
            · rw [Finset.sum_eq_single (fs r1)]
              · simp
              · intro s' _ hne; simp [hne.symm]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · intro s _ hne
              refine Finset.sum_eq_zero (fun s' _ => by simp [hne.symm])
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          rw [Finset.sum_congr rfl (fun fs _ => hpt fs), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s' _ => ?_)
          rw [← Finset.sum_mul]
          congr 1
          have hprod_split : ∀ fs : Fin P.q → SeedRaw,
              (if fs r0 = s ∧ fs r1 = s' then ∏ r, pSeedRaw (fs r) else 0) =
              ∏ r : Fin P.q, if r = r0 then (if fs r = s then pSeedRaw s else 0)
                else if r = r1 then (if fs r = s' then pSeedRaw s' else 0)
                else pSeedRaw (fs r) := fun fs => by
            by_cases h01 : fs r0 = s ∧ fs r1 = s'
            · simp only [h01, ↓reduceIte]
              refine Finset.prod_congr rfl (fun r _ => ?_)
              split_ifs with h0 h1
              · subst h0; rw [h01.1]
              · subst h1; rw [h01.2]
              · rfl
            · simp only [h01, ↓reduceIte]
              by_cases h0 : fs r0 = s
              · have h1 : fs r1 ≠ s' := fun h => h01 ⟨h0, h⟩
                symm; refine Finset.prod_eq_zero (Finset.mem_univ r1) ?_
                simp [hne01.symm, h1]
              · symm; refine Finset.prod_eq_zero (Finset.mem_univ r0) ?_
                simp [h0]
          rw [Finset.sum_congr rfl (fun fs _ => hprod_split fs), ← Fintype.prod_sum]
          have hfac : ∀ r : Fin P.q, (∑ sr : SeedRaw, if r = r0 then
              (if sr = s then pSeedRaw s else 0) else if r = r1 then
              (if sr = s' then pSeedRaw s' else 0) else pSeedRaw sr) =
              if r = r0 then pSeedRaw s else if r = r1 then pSeedRaw s' else 1 := fun r => by
            split_ifs <;> simp [hpSeedRaw.2]
          simp_rw [hfac]
          have hmul_prod : (∏ r : Fin P.q, if r = r0 then pSeedRaw s
              else if r = r1 then pSeedRaw s' else 1) = pSeedRaw s * pSeedRaw s' := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
            simp only [↓reduceIte]
            have hmem1 : r1 ∈ Finset.univ.erase r0 := Finset.mem_erase.mpr ⟨hne01.symm,
                Finset.mem_univ _⟩
            rw [← Finset.mul_prod_erase (Finset.univ.erase r0) _ hmem1]
            simp only [hne01.symm, ↓reduceIte]
            have hrest : ∏ r ∈ (Finset.univ.erase r0).erase r1,
                (if r = r0 then pSeedRaw s else if r = r1 then pSeedRaw s' else (1 : ℝ)) = 1 := by
              refine Finset.prod_eq_one (fun r hr => ?_)
              have hr1 := Finset.mem_erase.mp hr
              have hr0 := Finset.mem_erase.mp hr1.2
              simp [hr0.1, hr1.1]
            rw [hrest, mul_one]
          exact hmul_prod
        simp_rw [hsplit_fs]
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hswap_s : (∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ π : PermSpace, pPerm π *
            (pSeedRaw s * pSeedRaw s' *
              (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
                  S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0))) =
            ∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ x : Fin (b.1 * 4) → Fin P.q,
              ∑ x' : Fin (b.1 * 4) → Fin P.q,
              (∑ π : PermSpace, pPerm π *
                (if (fun i' s0 => (π i' s0) r0) = (rawSlotFlatEquiv P.q b.1).symm x ∧
                    (fun i' s0 => (π i' s0) r1) = (rawSlotFlatEquiv P.q b.1).symm x'
                 then (1 : ℝ) else 0)) *
                (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun s' _ => ?_))
          have hpt_π : ∀ π : PermSpace, pPerm π * (pSeedRaw s * pSeedRaw s' *
              (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
                  S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0)) =
              ∑ x : Fin (b.1 * 4) → Fin P.q, ∑ x' : Fin (b.1 * 4) → Fin P.q,
                (pPerm π * (if (fun i' s0 => (π i' s0) r0) = (rawSlotFlatEquiv P.q b.1).symm x ∧
                    (fun i' s0 => (π i' s0) r1) = (rawSlotFlatEquiv P.q b.1).symm x'
                  then (1 : ℝ) else 0)) *
                  (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0)) := by
            intro π
            let x0 := rawSlotFlatEquiv P.q b.1 (fun i' s0 => (π i' s0) r0)
            let x1 := rawSlotFlatEquiv P.q b.1 (fun i' s0 => (π i' s0) r1)
            rw [Finset.sum_eq_single x0]
            · rw [Finset.sum_eq_single x1]
              · simp [x0, x1, f_i]
              · intro x' _ hne; have hne' : (fun i' s0 => (π i' s0) r1) ≠
                  (rawSlotFlatEquiv P.q b.1).symm x' := fun h => hne (by
                  have := congrArg (rawSlotFlatEquiv P.q b.1) h
                  simpa [x1] using this.symm)
                simp [hne']
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · intro x _ hne
              refine Finset.sum_eq_zero (fun x' _ => ?_)
              have hne' : (fun i' s0 => (π i' s0) r0) ≠ (rawSlotFlatEquiv P.q b.1).symm x :=
                fun h => hne (by
                  have := congrArg (rawSlotFlatEquiv P.q b.1) h
                  simpa [x0] using this.symm)
              simp [hne']
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          rw [Finset.sum_congr rfl (fun π _ => hpt_π π), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ => (Finset.sum_mul _ _ _).symm)
        rw [Finset.sum_comm]
        have hswap_all : (∑ π : PermSpace, ∑ s : SeedRaw, ∑ s' : SeedRaw,
            pPerm π * (pSeedRaw s * pSeedRaw s' *
              (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
                  S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0))) =
            ∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ π : PermSpace, pPerm π *
              (pSeedRaw s * pSeedRaw s' *
                (if S_mask (s (fun i' s0 => (π i' s0) r0)) i ≠
                    S_mask (s' (fun i' s0 => (π i' s0) r1)) i then (1 : ℝ) else 0)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
        simp_rw [Finset.mul_sum]
        rw [hswap_all, hswap_s]
        have hswap_out : (∑ s : SeedRaw, ∑ s' : SeedRaw, ∑ x : Fin (b.1 * 4) → Fin P.q,
            ∑ x' : Fin (b.1 * 4) → Fin P.q,
              (∑ π : PermSpace, pPerm π *
                (if (fun i' s0 => (π i' s0) r0) = (rawSlotFlatEquiv P.q b.1).symm x ∧
                    (fun i' s0 => (π i' s0) r1) = (rawSlotFlatEquiv P.q b.1).symm x'
                 then (1 : ℝ) else 0)) *
                (pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0))) =
            ∑ x : Fin (b.1 * 4) → Fin P.q, ∑ x' : Fin (b.1 * 4) → Fin P.q,
              ∑ s : SeedRaw, ∑ s' : SeedRaw,
              (P.q : ℝ) ^ (-((b.1 * 4 : ℕ) : ℤ)) *
                (∏ k : Fin (b.1 * 4), if x' k ≠ x k then 1 / ((P.q - 1 : ℕ) : ℝ) else 0) *
                pSeedRaw s * pSeedRaw s' * (if f_i x s ≠ f_i x' s' then (1 : ℝ) else 0) := by
          simp_rw [hperm_pair]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s' _ => by ring)
        rw [hswap_out]
      have hη_le_mix : (∑ π : PermSpace, pPerm π * ∑ fs : Fin P.q → SeedRaw, (∏ r,
          pSeedRaw (fs r)) *
          (if S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
              S_mask (fs r1 (fun i' s => (π i' s) r1)) i then (1 : ℝ) else 0)) ≤
          ∑ α : κ_all, pAll α *
            (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
              ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
            then (1 : ℝ) else 0) := by
        have hsum_pv : (∑ α : κ_all, pAll α *
            (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
              ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
            then (1 : ℝ) else 0)) =
            ∑ π : PermSpace, pPerm π * ∑ fs : Fin P.q → SeedRaw, (∏ r, pSeedRaw (fs r)) *
              (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                  (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) ∧
                ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                  (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0)) < 1
              then (1 : ℝ) else 0) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun π _ => ?_)
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun fs _ => ?_)
          have hpi_sum : ∑ pv : Fin b.1 → PosChoice, pAll ⟨π, fs, pv⟩ =
              pPerm π * ∏ r, pSeedRaw (fs r) := by
            dsimp [pAll]; simp_rw [← Finset.mul_sum]
            rw [(prod_pi_isProbDist _ (posProb π fs) (hposProb π fs)).2, mul_one]
          rw [← Finset.sum_mul, hpi_sum, mul_assoc]
        rw [hsum_pv]
        refine Finset.sum_le_sum (fun π _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun fs _ => mul_le_mul_of_nonneg_left ?_
            (Finset.prod_nonneg (fun r _ => hpSeedRaw.1 _)))) (hpPerm.1 π))
        by_cases hneq : S_mask (fs r0 (fun i' s => (π i' s) r0)) i ≠
            S_mask (fs r1 (fun i' s => (π i' s) r1)) i
        · simp only [hneq, ↓reduceIte]
          have hex_t : ∃ r, S_mask (fs r (fun i' s => (π i' s) r)) i = true := by
            cases h0 : S_mask (fs r0 (fun i' s => (π i' s) r0)) i
            · exact ⟨r1, by
                cases h1 : S_mask (fs r1 (fun i' s => (π i' s) r1)) i
                · exact absurd (h0.trans h1.symm) hneq
                · rfl⟩
            · exact ⟨r0, h0⟩
          have hex_f : ∃ r, S_mask (fs r (fun i' s => (π i' s) r)) i = false := by
            cases h0 : S_mask (fs r0 (fun i' s => (π i' s) r0)) i
            · exact ⟨r0, h0⟩
            · exact ⟨r1, by
                cases h1 : S_mask (fs r1 (fun i' s => (π i' s) r1)) i
                · rfl
                · exact absurd (h0.trans h1.symm) hneq⟩
          obtain ⟨rt', hrt'⟩ := hex_t; obtain ⟨rf', hrf'⟩ := hex_f
          have hge1 : 1 / (P.q : ℝ) ≤ (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0 := by
            have h1 : (1 : ℝ) ≤ ∑ r : Fin P.q,
                if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0 :=
              (show (1 : ℝ) = if S_mask (fs rt' (fun i' s => (π i' s) rt')) i then 1 else 0 by
                simp [hrt']) ▸
                Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ rt')
            nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (P.q : ℝ))]
          have hlt1 : (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0) < 1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rf')]
            have hf0 : (if S_mask (fs rf' (fun i' s => (π i' s) rf')) i then (1 : ℝ) else 0) =
                0 := by
              simp [hrf']
            have hrest : ∑ r ∈ Finset.univ.erase rf',
                (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0) ≤
                (P.q : ℝ) - 1 := by
              calc
                _ ≤ ∑ _r ∈ Finset.univ.erase rf', (1 : ℝ) :=
                  Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
                _ = ((P.q - 1 : ℕ) : ℝ) := by
                  simp [Finset.card_erase_of_mem (Finset.mem_univ rf')]
                _ = (P.q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
            have hqinv : (1 / (P.q : ℝ)) * ((P.q : ℝ) - 1) = 1 - 1 / (P.q : ℝ) := by
              field_simp [hqR.ne']
            have hpos_q : (0 : ℝ) < 1 / (P.q : ℝ) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hrest hpos_q.le]
          have hgt0 : 0 < (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask (fs r (fun i' s => (π i' s) r)) i then (1 : ℝ) else 0) :=
            lt_of_lt_of_le (by positivity) hge1
          simp [hgt0, hlt1]
        · simp only [hneq, ↓reduceIte]; split_ifs <;> norm_num
      rw [hp_eq, hη_eq] at hba
      exact le_trans hba hη_le_mix
    have hsum_i := Finset.sum_le_sum (fun i _ => hi_le i)
    have hswap : (∑ i : Fin b.1, ∑ α : κ_all, pAll α *
        (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
          ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
        then (1 : ℝ) else 0)) =
        ∑ α : κ_all, pAll α * ∑ i : Fin b.1,
          (if 0 < ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) ∧
            ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask (α.2.1 r (fun i' s => (α.1 i' s) r)) i then (1 : ℝ) else 0)) < 1
          then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun α _ => (Finset.mul_sum _ _ _).symm)
    rw [hswap] at hsum_i
    exact le_trans hsum_i hmix_bound
  exact hp_mask_var

private lemma permTest_extract_forced_model (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {μ l : Word (permTestToLossTable T D r0 rt).X b.1 → ℝ}
    (hμ : IsProbDist μ) (hl : IsUpperVector (permTestToLossTable T D r0 rt) b l)
    (hcost : ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ u * l u ≤ (b.1 : ℝ) * (D : ℝ))
    {s : ℝ} (hs_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
      (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) - shannonEntropy μ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hsu : s ≤ u ^ 2)
    (hu_u0 : u ≤ (r0 : ℝ) / (4 * (5 + 4 * (permTestD1 (compilerParamsOf T D r0 rt) : ℝ))) ∧
      u ≤ (r0 : ℝ) / (16 * (permTestD1 (compilerParamsOf T D r0 rt) : ℝ) *
        (permTestE0 (compilerParamsOf T D r0 rt) : ℝ))) :
    let P := compilerParamsOf T D r0 rt
    let c : ℝ := (r0 : ℝ) / (8 * (permTestD1 P : ℝ))
    ∃ (n_len : ℕ) (_ : 0 < n_len) (_ : c * (b.1 : ℝ) ≤ (n_len : ℝ))
      (M : ForcedCenterModel T P n_len),
      ∀ (J : (Fin P.q → Word (Fin 4 → Fin P.q) n_len) → ℝ),
        IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len M J ≤ (n_len : ℝ) * ((permTestE2 P : ℝ) / c) * u := by
  classical
  intro P c
  have hP_exact := compilerParamsOf_exact hD0 hD1 hr0 hrt1 hrt2
  have hm : P.mWords = T.words.length := rfl
  have hn : P.nOps = totalOps T := rfl
  have hr : P.numRels = (opRelList T).length := rfl
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hq32 := P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hD1_bnd := compilerParams_D1_bounds P
  have hD1_pos : (0 : ℝ) < (permTestD1 P : ℝ) := by exact_mod_cast hD1_bnd.1
  have hc_pos : 0 < c := div_pos (by exact_mod_cast hr0) (by positivity)
  have hsu1 : s ≤ u := le_trans hsu (by nlinarith)
  let L := permTestToLossTable T D r0 rt
  let eMB := permTestMainEquivBuf P b.1
  let px : Word P.M0 b.1 → ℝ := margLeft (fun xy => μ (eMB.symm xy))
  let pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ := fun x i y =>
    ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ (eMB.symm xy)) x v else 0
  let eRF := rawFiberEquiv P b.1
  let pRaw : Word (Fin 4 → Fin P.q) b.1 → ℝ := margLeft (fun Ry => px (eRF.symm Ry))
  let pFib : Word (Fin 4 → Fin P.q) b.1 →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ := fun R y =>
    if pRaw R = 0 then (if y = stepAlphaInhab P b.1 then 1 else 0)
    else condProb (fun Ry => px (eRF.symm Ry)) R y
  let S_mask : Word (Fin 4 → Fin P.q) b.1 → Fin b.1 → Bool := fun R i =>
    decide (1 / 2 ≤ ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
      pFib R y * permTestTheta P (pbuf (eRF.symm (R, y)) i))
  have hjoint : IsProbDist (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 => μ (eMB.symm xy)) :=
    ⟨fun _ => hμ.1 _, (Fintype.sum_equiv eMB.symm _ _ (fun _ => rfl)).trans hμ.2⟩
  have hpx_prob : IsProbDist px := margLeft_isProbDist hjoint
  have hpx_rf : IsProbDist (fun Ry => px (eRF.symm Ry)) :=
    ⟨fun _ => hpx_prob.1 _, (Fintype.sum_equiv eRF.symm _ _ (fun _ => rfl)).trans hpx_prob.2⟩
  have hpRaw_prob : IsProbDist pRaw := margLeft_isProbDist hpx_rf
  have hpFib_prob : ∀ R, IsProbDist (pFib R) := fun R => by
    by_cases hR : pRaw R = 0
    · simp only [pFib, hR, ↓reduceIte]; exact isProbDist_dirac_step _
    · simp only [pFib, hR, ↓reduceIte]; exact condProb_isProbDist hpx_rf hR
  -- Get Eq. (6.2) and Eq. (6.3)
  let K_bound : ℝ := (2 : ℝ) ^ ((b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s)
  have hK_pos : 0 < K_bound := Real.rpow_pos_of_pos (by norm_num) _
  have hlogK : log2 K_bound = (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s := by
    unfold log2 K_bound; rw [Real.log_rpow (by norm_num)]; field_simp [log_two_pos.ne']
  have heq62 := permTest_eq_6_2 T hD0 hD1 hr0 hrt1 hrt2 b (ι := PUnit) (fun _ => (1 : ℝ))
    ⟨fun _ => zero_le_one, by simp⟩ (fun _ => μ) (fun _ => hμ) (fun _ => l) (fun _ => hl)
    (D_lim := (D : ℝ)) (K_bound := K_bound) hK_pos (by simp [hcost]) (by simp [hlogK, hs_eq])
  dsimp only at heq62
  have hs_tot_eq : log2 K_bound - (b.1 : ℝ) * (rt : ℝ) +
      (b.1 : ℝ) * (P.denom : ℝ) * ((D : ℝ) - (D : ℝ)) = (b.1 : ℝ) * s := by rw [hlogK]; ring
  rw [hs_tot_eq] at heq62
  have heq62_m := heq62.2.2.2.2
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at heq62_m
  have hgc_nn := (heq62.2.1 PUnit.unit).1
  have hgb_nn := (heq62.2.1 PUnit.unit).2
  have hraw_nn : 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw := by
    simpa using heq62.2.2.1 PUnit.unit
  have hslack_nn : 0 ≤ ∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
      (permTestStepSlack P b.1 (S_mask R)) :=
    Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R) (heq62.2.2.2.1 PUnit.unit R))
  have hsplit_main : ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
      (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R)) +
      (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
          (if S_mask R i then (1 : ℝ) else 0)|) =
      (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R))) +
      (1 / 4 : ℝ) * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
        ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
            (if S_mask R i then (1 : ℝ) else 0)| := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hdiff_nn : 0 ≤ ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
      ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
          (if S_mask R i then (1 : ℝ) else 0)| :=
    Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R) (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun y _ => mul_nonneg ((hpFib_prob R).1 y) (abs_nonneg _)))))
  have hraw_def_le : (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw ≤ (b.1 : ℝ) * u ^ 2 := by
    have h1 : (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw ≤ (b.1 : ℝ) * s := by linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hsu hb_pos.le)
  have hslack_le : (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
      (permTestStepSlack P b.1 (S_mask R))) ≤ (b.1 : ℝ) * u ^ 2 := by
    have h1 : _ ≤ (b.1 : ℝ) * s := by linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left hsu hb_pos.le)
  have htheta_diff_le : (∑ R, pRaw R * ∑ i, ∑ y, pFib R y *
      |permTestTheta P (pbuf (eRF.symm (R, y)) i) - (if S_mask R i then (1 : ℝ) else 0)|) ≤
      4 * ((b.1 : ℝ) * s) := by linarith
  have heq63 := eq63_active_mass_bound T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost hs_eq hu0 hu1 hsu
  -- 1-role coupling (Raw + Fib)
  have hraw_cpl := oneRole_raw_coupling_bound P b pRaw hpRaw_prob
  have hfib_cpl := oneRole_fib_coupling_and_H_bound P b pRaw hpRaw_prob pFib hpFib_prob S_mask
    hu0 hu1 hslack_le
  set γRaw := (oneRole_raw_coupling_bound P b pRaw hpRaw_prob).1.1 |> fun _ =>
    fun RR' : Word (Fin 4 → Fin P.q) b.1 × Word (Fin 4 → Fin P.q) b.1 =>
      buildStepCoupling (b.1 * 4) (fun _ => Fin P.q) (fun _ => ⟨0, hq⟩)
        (fun v => pRaw ((rawSlotFlatEquiv P.q b.1).symm v))
        (fun _ => 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ))
        (maxStepOp (fun _ : Fin (b.1 * 4) => Fin P.q))
        (rawSlotFlatEquiv P.q b.1 RR'.1, rawSlotFlatEquiv P.q b.1 RR'.2)
  let pIdealFib : Word (Fin 4 → Fin P.q) b.1 →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ := fun R y =>
    ∏ k : Fin (b.1 * (P.lSig + 1)), idealFibStepMarg P b.1 (S_mask R) (pFib R) k (y k)
  let γFib : Word (Fin 4 → Fin P.q) b.1 →
      ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
       (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ) := fun R =>
    buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pIdealFib R) (maxStepOp (stepAlpha P b.1))
  let SeedRaw := Word (Fin 4 → Fin P.q) b.1 → Word (Fin 4 → Fin P.q) b.1
  let pSeedRaw : SeedRaw → ℝ := fun f =>
    ∏ R_id : Word (Fin 4 → Fin P.q) b.1, condRightDist γRaw R_id (f R_id)
  have hcondRaw := condRightDist_props hraw_cpl.1
  have hpSeedRaw : IsProbDist pSeedRaw :=
    prod_pi_isProbDist (fun _ => Word (Fin 4 → Fin P.q) b.1) (fun R_id => condRightDist γRaw R_id)
      (fun R_id => hcondRaw.1 R_id)
  let uRaw : Word (Fin 4 → Fin P.q) b.1 → ℝ := fun _ => 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)
  have huRaw_prob : IsProbDist uRaw := ⟨fun _ => by positivity, by
    dsimp [uRaw]; rw [Finset.sum_const, Finset.card_fun, Finset.card_fun, Finset.card_fin,
      Finset.card_fin, ← pow_mul, mul_comm 4 b.1, nsmul_eq_mul, mul_one_div,
      div_self (by positivity)]⟩
  -- Define unified 1-role coupling `γ_1role : Word P.M0 b.1 × (SeedRaw × Word P.M0 b.1) → ℝ`
  let Ω1 := SeedRaw × Word P.M0 b.1
  let γ_1role : Word P.M0 b.1 × Ω1 → ℝ := fun (x_tr, (f, y_id)) =>
    let R_tr := (eRF x_tr).1; let y_fib_tr := (eRF x_tr).2
    let R_id := (eRF y_id).1; let y_fib_id := (eRF y_id).2
    if R_tr = f R_id then uRaw R_id * pSeedRaw f * γFib (f R_id) (y_fib_tr, y_fib_id)
    else 0
  have hγ1_prob : IsProbDist γ_1role := by
    refine ⟨fun p => ?_, ?_⟩
    · dsimp [γ_1role]; split_ifs
      · exact mul_nonneg (mul_nonneg (huRaw_prob.1 _) (hpSeedRaw.1 _)) ((hfib_cpl.1 _).2.1.1 _)
      · exact le_rfl
    · rw [Fintype.sum_prod_type]
      have hswap : (∑ x : Word P.M0 b.1, ∑ fy : Ω1, γ_1role (x, fy)) =
          ∑ f : SeedRaw, pSeedRaw f * ∑ R_id : Word (Fin 4 → Fin P.q) b.1, uRaw R_id *
            ∑ y_fib_id, ∑ y_fib_tr, γFib (f R_id) (y_fib_tr, y_fib_id) := by
        rw [Finset.sum_comm]
        have h1 : (∑ fy : Ω1, ∑ x : Word P.M0 b.1, γ_1role (x, fy)) =
            ∑ f : SeedRaw, ∑ R_id, ∑ y_fib_id, ∑ R_tr, ∑ y_fib_tr,
              γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun R_id _ => Finset.sum_congr rfl (fun y_fib_id _ => ?_))
          rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
        rw [h1]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun R_id _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y_fib_id _ => ?_)
        rw [Finset.sum_comm]
        have hr_single : ∀ y_fib_tr, (∑ R_tr, γ_1role (eRF.symm (R_tr, y_fib_tr),
            (f, eRF.symm (R_id, y_fib_id)))) =
            uRaw R_id * pSeedRaw f * γFib (f R_id) (y_fib_tr, y_fib_id) := fun y_fib_tr => by
          rw [Finset.sum_eq_single (f R_id)]
          · dsimp [γ_1role]; simp
          · intro R_tr _ hne; dsimp [γ_1role]; simp [hne]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        simp_rw [hr_single]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have hsum_y : ∑ y_fib_tr, γFib (f R_id) (y_fib_tr, y_fib_id) =
            pIdealFib (f R_id) y_fib_id := by
          have := congrFun (hfib_cpl.1 (f R_id)).2.2.2 y_fib_id; exact this
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rfl
      rw [hswap]
      have hmid : ∑ f : SeedRaw, pSeedRaw f * ∑ R_id : Word (Fin 4 → Fin P.q) b.1, uRaw R_id *
          ∑ y_fib_id, ∑ y_fib_tr, γFib (f R_id) (y_fib_tr, y_fib_id) =
          ∑ f : SeedRaw, pSeedRaw f * ∑ R_id : Word (Fin 4 → Fin P.q) b.1, uRaw R_id * 1 := by
        refine Finset.sum_congr rfl (fun f _ => congrArg (pSeedRaw f * ·)
          (Finset.sum_congr rfl (fun R_id _ => congrArg (uRaw R_id * ·) ?_)))
        rw [← Fintype.sum_prod_type]
        exact (hfib_cpl.1 (f R_id)).2.1.2
      simp_rw [hmid, mul_one, huRaw_prob.2, mul_one, hpSeedRaw.2]
  have hγ1_left : margLeft γ_1role = px := by
    ext x_tr
    unfold margLeft
    have hsum_fy : (∑ fy : Ω1, γ_1role (x_tr, fy)) =
        ∑ f : SeedRaw, pSeedRaw f * ∑ R_id : Word (Fin 4 → Fin P.q) b.1, uRaw R_id *
          (if (eRF x_tr).1 = f R_id then pFib (f R_id) (eRF x_tr).2 else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun R_id _ => ?_)
      have hm_fib : ∑ y_fib_id, γ_1role (x_tr, (f, eRF.symm (R_id, y_fib_id))) =
          uRaw R_id * pSeedRaw f *
            (if (eRF x_tr).1 = f R_id then pFib (f R_id) (eRF x_tr).2 else 0) := by
        dsimp [γ_1role]
        have h1 : ∀ y_fib_id, eRF (eRF.symm (R_id, y_fib_id)) = (R_id, y_fib_id) :=
          fun y_fib_id => eRF.apply_symm_apply _
        simp_rw [h1]
        by_cases hR : (eRF x_tr).1 = f R_id
        · simp only [hR, ↓reduceIte, ← Finset.mul_sum]
          congr 1; exact congrFun (hfib_cpl.1 (f R_id)).2.2.1 (eRF x_tr).2
        · simp [hR]
      rw [hm_fib]; ring
    rw [hsum_fy, Finset.sum_comm]
    have hpt_R : ∀ R_id : Word (Fin 4 → Fin P.q) b.1,
        (∑ f : SeedRaw, pSeedRaw f * (uRaw R_id *
          if (eRF x_tr).1 = f R_id then pFib (f R_id) (eRF x_tr).2 else 0)) =
        uRaw R_id * pFib (eRF x_tr).1 (eRF x_tr).2 * condRightDist γRaw R_id (eRF x_tr).1 := by
      intro R_id
      have hfactor : ∀ f : SeedRaw, pSeedRaw f * (uRaw R_id *
          if (eRF x_tr).1 = f R_id then pFib (f R_id) (eRF x_tr).2 else 0) =
          (uRaw R_id * pFib (eRF x_tr).1 (eRF x_tr).2) *
            (if f R_id = (eRF x_tr).1 then pSeedRaw f else 0) := fun f => by
        by_cases hf : f R_id = (eRF x_tr).1
        · simp [hf, hf.symm]; ring
        · simp [hf, Ne.symm hf]
      rw [Finset.sum_congr rfl (fun f _ => hfactor f), ← Finset.mul_sum]
      congr 1
      exact prod_pi_eval_marginal (fun _ => Word (Fin 4 → Fin P.q) b.1)
        (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id (eRF x_tr).1
    rw [Finset.sum_congr rfl (fun R_id _ => hpt_R R_id)]
    have hmul_sum : (∑ R_id : Word (Fin 4 → Fin P.q) b.1,
        uRaw R_id * pFib (eRF x_tr).1 (eRF x_tr).2 * condRightDist γRaw R_id (eRF x_tr).1) =
        pFib (eRF x_tr).1 (eRF x_tr).2 *
          ∑ R_id, uRaw R_id * condRightDist γRaw R_id (eRF x_tr).1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun R_id _ => by ring)
    have hu_eq_mr : uRaw = margRight γRaw := by
      ext R_id; exact (hraw_cpl.2.2.1 R_id).symm
    rw [hmul_sum, hu_eq_mr, hcondRaw.2 (eRF x_tr).1, hraw_cpl.2.1]
    by_cases hR0 : pRaw (eRF x_tr).1 = 0
    · have h0 : px x_tr = 0 := by
        have hsum : ∑ y', px (eRF.symm ((eRF x_tr).1, y')) = pRaw (eRF x_tr).1 := rfl
        rw [hR0] at hsum
        have hle : px (eRF.symm ((eRF x_tr).1, (eRF x_tr).2)) ≤ 0 :=
          le_trans (Finset.single_le_sum (fun y' _ => hpx_prob.1 _) (Finset.mem_univ _)) hsum.le
        simpa using le_antisymm hle (hpx_prob.1 _)
      rw [hR0, zero_mul, h0]
    · dsimp [pFib]; simp only [hR0, ↓reduceIte, condProb]
      have heq_p : (fun Ry => px (eRF.symm Ry)) ((eRF x_tr).1, (eRF x_tr).2) = px x_tr := by simp
      have hm_eq : margLeft (fun Ry => px (eRF.symm Ry)) (eRF x_tr).1 = pRaw (eRF x_tr).1 := rfl
      rw [heq_p, hm_eq, mul_div_cancel₀ _ hR0]
  have hγ1_right : ∀ f y_id, margRight γ_1role (f, y_id) =
      uRaw (eRF y_id).1 * pSeedRaw f * pIdealFib (f (eRF y_id).1) (eRF y_id).2 := by
    intro f y_id; unfold margRight
    rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (f (eRF y_id).1)]
    · have hpt : ∀ y_fib_tr, γ_1role (eRF.symm (f (eRF y_id).1, y_fib_tr), (f, y_id)) =
          uRaw (eRF y_id).1 * pSeedRaw f * γFib (f (eRF y_id).1) (y_fib_tr, (eRF y_id).2) :=
        fun y_fib_tr => by dsimp [γ_1role]; simp
      simp_rw [hpt, ← Finset.mul_sum]; congr 1
      exact congrFun (hfib_cpl.1 (f (eRF y_id).1)).2.2.2 (eRF y_id).2
    · intro R_tr _ hne; refine Finset.sum_eq_zero (fun y_fib_tr _ => by dsimp [γ_1role]; simp [hne])
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hγ1_edits : ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
      ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u := by
    have hpt_word : ∀ (x_tr y_id : Word P.M0 b.1) (i : Fin b.1),
        (if x_tr i ≠ y_id i then (1 : ℝ) else 0) ≤
        (if (eRF x_tr).1 i ≠ (eRF y_id).1 i then (1 : ℝ) else 0) +
        ∑ s : Fin (P.lSig + 1), (if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) ≠
          (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) then (1 : ℝ) else 0) := by
      intro x_tr y_id i
      by_cases hxy : x_tr i = y_id i
      · simp only [hxy, ne_eq, not_true_eq_false, ↓reduceIte]
        exact add_nonneg (by split_ifs <;> norm_num)
          (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
      · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
        by_contra hlt
        have hlt' : (if (eRF x_tr).1 i ≠ (eRF y_id).1 i then (1 : ℝ) else 0) +
            ∑ s : Fin (P.lSig + 1), (if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) ≠
              (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) then (1 : ℝ) else 0) < 1 :=
          lt_of_not_ge hlt
        have hnn_sum : 0 ≤ ∑ s : Fin (P.lSig + 1),
            (if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) ≠
              (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) then (1 : ℝ) else 0) :=
          Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
        have hR_eq : (eRF x_tr).1 i = (eRF y_id).1 i := by
          by_contra hne
          have h1 : (if (eRF x_tr).1 i ≠ (eRF y_id).1 i then (1 : ℝ) else 0) = 1 := by simp [hne]
          linarith
        have hS_eq : ∀ s : Fin (P.lSig + 1),
            (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) =
            (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) := fun s => by
          by_contra hne
          have h1 : (1 : ℝ) ≤ ∑ s' : Fin (P.lSig + 1),
              (if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s')) ≠
                (eRF y_id).2 (prodStepEquiv P b.1 (i, s')) then (1 : ℝ) else 0) :=
            (show (1 : ℝ) = if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) ≠
                (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) then (1 : ℝ) else 0 by simp [hne]) ▸
              Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ s)
          linarith [show 0 ≤ if (eRF x_tr).1 i ≠ (eRF y_id).1 i then (1 : ℝ) else 0 from by
            split_ifs <;> norm_num]
        have hx1 : x_tr = eRF.symm ((eRF x_tr).1, (eRF x_tr).2) := (eRF.symm_apply_apply x_tr).symm
        have hy1 : y_id = eRF.symm ((eRF y_id).1, (eRF y_id).2) := (eRF.symm_apply_apply y_id).symm
        have hm_raw : mainRaw P (x_tr i).1 = mainRaw P (y_id i).1 := by
          rw [hx1, hy1, rawFiberEquiv_symm_mainRaw, rawFiberEquiv_symm_mainRaw]; exact hR_eq
        have hm_sig : ∀ ℓ : Fin P.lSig, mainSig P (x_tr i).1 ℓ =
            mainSig P (y_id i).1 ℓ := fun ℓ => by
          have hs_lt : (prodStepEquiv P b.1 (i, ℓ.castSucc)).1 % (P.lSig + 1) < P.lSig := by
            dsimp [prodStepEquiv]
            rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (Nat.lt_succ_of_lt ℓ.2)]
            exact ℓ.2
          rw [hx1, hy1, rawFiberEquiv_symm_mainSig P b.1 _ _ i ℓ hs_lt,
            rawFiberEquiv_symm_mainSig P b.1 _ _ i ℓ hs_lt, hS_eq ℓ.castSucc]
        have hm_tag : mainTag P (x_tr i).1 = mainTag P (y_id i).1 := by
          have hns : ¬ (prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 % (P.lSig + 1) < P.lSig := by
            dsimp [prodStepEquiv]
            rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
            simp
          rw [hx1, hy1, rawFiberEquiv_symm_mainTag P b.1 _ _ i hns,
            rawFiberEquiv_symm_mainTag P b.1 _ _ i hns, hS_eq (Fin.last P.lSig)]
        have heq_m : x_tr i = y_id i := by
          rw [← mainIdxEncode_eta P (x_tr i), ← mainIdxEncode_eta P (y_id i), hm_raw,
            funext hm_sig, hm_tag]
        exact hxy heq_m
    have hsum1 : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0)) ≤
        (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
          ∑ i : Fin b.1, (if (eRF xy.1).1 i ≠ (eRF xy.2.2).1 i then (1 : ℝ) else 0)) +
        (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
          ∑ k : Fin (b.1 * (P.lSig + 1)),
            (if (eRF xy.1).2 k ≠ (eRF xy.2.2).2 k then (1 : ℝ) else 0)) := by
      have hrew_k : ∀ x_tr y_id : Word P.M0 b.1,
          (∑ i : Fin b.1, ∑ s : Fin (P.lSig + 1), (if (eRF x_tr).2 (prodStepEquiv P b.1 (i, s)) ≠
            (eRF y_id).2 (prodStepEquiv P b.1 (i, s)) then (1 : ℝ) else 0)) =
          ∑ k : Fin (b.1 * (P.lSig + 1)),
              (if (eRF x_tr).2 k ≠ (eRF y_id).2 k then (1 : ℝ) else 0) :=
        fun x_tr y_id => by rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type]
      calc
        _ ≤ ∑ xy, γ_1role xy * ((∑ i, (if (eRF xy.1).1 i ≠ (eRF xy.2.2).1 i then (1 : ℝ) else 0)) +
              ∑ k, (if (eRF xy.1).2 k ≠ (eRF xy.2.2).2 k then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum (fun xy _ => mul_le_mul_of_nonneg_left ?_ (hγ1_prob.1 xy))
            rw [← hrew_k, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun i _ => hpt_word xy.1 xy.2.2 i)
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib]
    have hraw_part : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ i : Fin b.1, (if (eRF xy.1).1 i ≠ (eRF xy.2.2).1 i then (1 : ℝ) else 0)) ≤
        2 * (b.1 : ℝ) * u := by
      have heq_raw : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
          ∑ i : Fin b.1, (if (eRF xy.1).1 i ≠ (eRF xy.2.2).1 i then (1 : ℝ) else 0)) =
          ∑ RR' : Word (Fin 4 → Fin P.q) b.1 × Word (Fin 4 → Fin P.q) b.1,
            γRaw RR' * ∑ i : Fin b.1, (if RR'.1 i ≠ RR'.2 i then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Equiv.sum_comp eRF.symm,
          Fintype.sum_prod_type]
        have hinner_R : ∀ R_tr y_fib_tr, (∑ f : SeedRaw, ∑ y_id : Word P.M0 b.1,
            γ_1role (eRF.symm (R_tr, y_fib_tr), (f, y_id)) *
              ∑ i : Fin b.1, (if (eRF (eRF.symm (R_tr, y_fib_tr))).1 i ≠ (eRF y_id).1 i
                then (1 : ℝ) else 0)) =
            ∑ R_id : Word (Fin 4 → Fin P.q) b.1,
              uRaw R_id * condRightDist γRaw R_id R_tr * pFib R_tr y_fib_tr *
                ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0) := by
          intro R_tr y_fib_tr
          rw [Finset.sum_comm, ← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun R_id _ => ?_)
          rw [Finset.sum_comm]
          have hf_step : ∀ f : SeedRaw, (∑ y_fib_id,
              γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
                ∑ i : Fin b.1, (if (eRF (eRF.symm (R_tr, y_fib_tr))).1 i ≠
                  (eRF (eRF.symm (R_id, y_fib_id))).1 i then (1 : ℝ) else 0)) =
              (if f R_id = R_tr then pSeedRaw f else 0) *
                (uRaw R_id * pFib R_tr y_fib_tr *
                  ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0)) := by
            intro f
            have he1 : (eRF (eRF.symm (R_tr, y_fib_tr))).1 = R_tr := rfl
            have he2 : ∀ y_fib_id, (eRF (eRF.symm (R_id, y_fib_id))).1 = R_id := fun _ => rfl
            simp_rw [he1, he2]
            by_cases hf : f R_id = R_tr
            · simp only [hf, ↓reduceIte, γ_1role, eRF.apply_symm_apply]
              have hm_f : ∑ y_fib_id, uRaw R_id * pSeedRaw f * γFib R_tr (y_fib_tr, y_fib_id) =
                  uRaw R_id * pSeedRaw f * pFib R_tr y_fib_tr := by
                rw [← Finset.mul_sum]; congr 1
                exact congrFun (hfib_cpl.1 R_tr).2.2.1 y_fib_tr
              rw [← Finset.sum_mul, hm_f]; ring
            · have hne : R_tr ≠ f R_id := Ne.symm hf
              simp only [hf, ↓reduceIte, zero_mul]
              exact Finset.sum_eq_zero (fun y_fib_id _ => by dsimp [γ_1role]; simp [hne])
          rw [Finset.sum_congr rfl (fun f _ => hf_step f), ← Finset.sum_mul,
            prod_pi_eval_marginal (fun _ => Word (Fin 4 → Fin P.q) b.1)
              (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id R_tr]
          ring
        simp_rw [hinner_R]
        rw [Finset.sum_comm]
        have hsum_yfib : ∀ R_tr R_id, (∑ y_fib_tr,
            uRaw R_id * condRightDist γRaw R_id R_tr * pFib R_tr y_fib_tr *
              ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0)) =
            γRaw (R_tr, R_id) * ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0) := by
          intro R_tr R_id
          have hmul : (∑ y_fib_tr, uRaw R_id * condRightDist γRaw R_id R_tr * pFib R_tr y_fib_tr *
              ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0)) =
              (∑ y_fib_tr, pFib R_tr y_fib_tr) * (uRaw R_id * condRightDist γRaw R_id R_tr *
                ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          rw [hmul, (hpFib_prob R_tr).2, one_mul]
          by_cases hu0 : margRight γRaw R_id = 0
          · have h0 : γRaw (R_tr, R_id) = 0 := by
              have hsum : ∑ R', γRaw (R', R_id) = margRight γRaw R_id := rfl
              rw [hu0] at hsum
              exact le_antisymm (le_trans (Finset.single_le_sum (fun R' _ => hraw_cpl.1.1 _)
                (Finset.mem_univ R_tr)) hsum.le) (hraw_cpl.1.1 _)
            have huR : uRaw R_id = 0 := by
              have := hraw_cpl.2.2.1 R_id; rw [hu0] at this; exact this
            rw [huR, h0]; ring
          · have hu_eq : uRaw R_id = margRight γRaw R_id := (hraw_cpl.2.2.1 R_id).symm
            rw [hu_eq]
            dsimp [condRightDist]; simp only [hu0, ↓reduceIte]
            rw [mul_div_cancel₀ _ hu0]
        have hswap_R : (∑ R_tr, ∑ y_fib_tr, ∑ R_id,
            uRaw R_id * condRightDist γRaw R_id R_tr * pFib R_tr y_fib_tr *
              ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0)) =
            ∑ R_tr, ∑ R_id, γRaw (R_tr, R_id) *
              ∑ i : Fin b.1, (if R_tr i ≠ R_id i then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun R_tr _ => ?_)
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun R_id _ => hsum_yfib R_tr R_id)
        rw [Finset.sum_comm]; exact hswap_R
      have hsq : 2 * (b.1 : ℝ) * ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) ≤
          (2 * (b.1 : ℝ) * u) ^ 2 := by nlinarith [hraw_def_le]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hrt
      exact le_trans heq_raw.le (le_trans hraw_cpl.2.2.2 hrt)
    have hfib_part : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ k : Fin (b.1 * (P.lSig + 1)),
          (if (eRF xy.1).2 k ≠ (eRF xy.2.2).2 k then (1 : ℝ) else 0)) ≤
        (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u := by
      have heq_fib : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
          ∑ k : Fin (b.1 * (P.lSig + 1)),
            (if (eRF xy.1).2 k ≠ (eRF xy.2.2).2 k then (1 : ℝ) else 0)) =
          ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
            ∑ yy', γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
              (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Equiv.sum_comp eRF.symm,
          Fintype.sum_prod_type]
        have hstep : ∀ R_tr y_fib_tr, (∑ f : SeedRaw, ∑ y_id : Word P.M0 b.1,
            γ_1role (eRF.symm (R_tr, y_fib_tr), (f, y_id)) * ∑ k,
              (if (eRF (eRF.symm (R_tr, y_fib_tr))).2 k ≠ (eRF y_id).2 k then (1 : ℝ) else 0)) =
            ∑ y_fib_id, γFib R_tr (y_fib_tr, y_fib_id) *
              (∑ R_id, uRaw R_id * condRightDist γRaw R_id R_tr) *
              ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0) := by
          intro R_tr y_fib_tr
          rw [Finset.sum_comm, ← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y_fib_id _ => ?_)
          rw [Finset.sum_comm]
          have hR_step : ∀ R_id, (∑ f : SeedRaw,
              γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
                ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0)) =
              (uRaw R_id * condRightDist γRaw R_id R_tr) *
                (γFib R_tr (y_fib_tr, y_fib_id) *
                  ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0)) := by
            intro R_id
            have hf_pt : ∀ f : SeedRaw,
                γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
                  ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0) =
                (if f R_id = R_tr then pSeedRaw f else 0) * (uRaw R_id *
                  γFib R_tr (y_fib_tr, y_fib_id) *
                  ∑ k, (if y_fib_tr k ≠ y_fib_id k then (1 : ℝ) else 0)) := by
              intro f; by_cases hf : f R_id = R_tr
              · simp only [hf, ↓reduceIte, γ_1role, eRF.apply_symm_apply]; ring
              · have hne : R_tr ≠ f R_id := Ne.symm hf
                dsimp [γ_1role]; simp [hf, hne]
            rw [Finset.sum_congr rfl (fun f _ => hf_pt f), ← Finset.sum_mul,
              prod_pi_eval_marginal (fun _ => Word (Fin 4 → Fin P.q) b.1)
                (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id R_tr]
            ring
          rw [Finset.sum_congr rfl (fun R_id _ => hR_step R_id), ← Finset.sum_mul]; ring
        simp_rw [hstep]
        have hu_eq_mr : uRaw = margRight γRaw := by ext R_id; exact (hraw_cpl.2.2.1 R_id).symm
        have hp_eq : ∀ R_tr, (∑ R_id, uRaw R_id * condRightDist γRaw R_id R_tr) = pRaw R_tr :=
          fun R_tr => by rw [hu_eq_mr, hcondRaw.2 R_tr, hraw_cpl.2.1]
        simp_rw [hp_eq]
        refine Finset.sum_congr rfl (fun R_tr _ => ?_)
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y_fib_tr _ => Finset.sum_congr rfl (fun y_fib_id _ => by
            ring))
      rw [heq_fib]; exact hfib_cpl.2.1
    linarith
  have hγ1_mask : ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
      ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
        (if S_mask (xy.2.1 (eRF xy.2.2).1) i then (1 : ℝ) else 0)| ≤
      4 * ((b.1 : ℝ) * u) := by
    have heq_m : (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
        ∑ i : Fin b.1, |permTestTheta P (pbuf xy.1 i) -
          (if S_mask (xy.2.1 (eRF xy.2.2).1) i then (1 : ℝ) else 0)|) =
        ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
          ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
            pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
              (if S_mask R i then (1 : ℝ) else 0)| := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Equiv.sum_comp eRF.symm,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun R_tr _ => ?_)
      have hrow : ∀ y_fib_tr, (∑ f : SeedRaw, ∑ y_id : Word P.M0 b.1,
          γ_1role (eRF.symm (R_tr, y_fib_tr), (f, y_id)) * ∑ i : Fin b.1,
            |permTestTheta P (pbuf (eRF.symm (R_tr, y_fib_tr)) i) -
              (if S_mask (f (eRF y_id).1) i then (1 : ℝ) else 0)|) =
          pRaw R_tr * pFib R_tr y_fib_tr * ∑ i : Fin b.1,
            |permTestTheta P (pbuf (eRF.symm (R_tr, y_fib_tr)) i) -
              (if S_mask R_tr i then (1 : ℝ) else 0)| := by
        intro y_fib_tr
        rw [Finset.sum_comm, ← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type, Finset.sum_comm]
        have hpt : ∀ f : SeedRaw, (∑ R_id, ∑ y_fib_id,
            γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) * ∑ i : Fin b.1,
              |permTestTheta P (pbuf (eRF.symm (R_tr, y_fib_tr)) i) -
                (if S_mask (f R_id) i then (1 : ℝ) else 0)|) =
            ∑ R_id, (if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id * pFib R_tr y_fib_tr *
              ∑ i : Fin b.1, |permTestTheta P (pbuf (eRF.symm (R_tr, y_fib_tr)) i) -
                (if S_mask R_tr i then (1 : ℝ) else 0)| := by
          intro f; refine Finset.sum_congr rfl (fun R_id _ => ?_)
          by_cases hf : f R_id = R_tr
          · simp only [hf, ↓reduceIte, γ_1role, eRF.apply_symm_apply]
            have hm1 : ∑ y_fib_id, uRaw R_id * pSeedRaw f * γFib R_tr (y_fib_tr, y_fib_id) =
                uRaw R_id * pSeedRaw f * pFib R_tr y_fib_tr := by
              rw [← Finset.mul_sum]; congr 1
              exact congrFun (hfib_cpl.1 R_tr).2.2.1 y_fib_tr
            rw [← Finset.sum_mul, hm1]; ring
          · have hne : R_tr ≠ f R_id := Ne.symm hf
            simp only [hf, ↓reduceIte, zero_mul]
            exact Finset.sum_eq_zero (fun _ _ => by dsimp [γ_1role]; simp [hne])
        rw [Finset.sum_congr rfl (fun f _ => hpt f), Finset.sum_comm]
        have hu_eq_mr : uRaw = margRight γRaw := by ext R_id; exact (hraw_cpl.2.2.1 R_id).symm
        have hp_sum : ∑ R_id, (∑ f : SeedRaw, if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id =
            pRaw R_tr := by
          have h1 : ∀ R_id, (∑ f : SeedRaw, if f R_id = R_tr then pSeedRaw f else 0) =
              condRightDist γRaw R_id R_tr := fun R_id =>
            prod_pi_eval_marginal (fun _ => Word (Fin 4 → Fin P.q) b.1)
              (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id R_tr
          simp_rw [h1, mul_comm _ (uRaw _), hu_eq_mr]
          rw [hcondRaw.2 R_tr, hraw_cpl.2.1]
        simp_rw [← Finset.sum_mul, ← hp_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun R_id _ => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring))
      simp_rw [hrow, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun y _ => by ring))
    rw [heq_m]
    have hbu : 4 * ((b.1 : ℝ) * s) ≤ 4 * ((b.1 : ℝ) * u) := by
      nlinarith [mul_nonneg hb_pos.le hu0.le]
    exact le_trans htheta_diff_le hbu
  -- §6.4: All-Latin q-role ensemble and deterministic active subset S
  let PermSpace := Fin b.1 → Fin 4 → Equiv.Perm (Fin P.q)
  let pPerm : PermSpace → ℝ := fun _ => 1 / ((Fintype.card PermSpace : ℕ) : ℝ)
  have hPerm_card_pos : 0 < Fintype.card PermSpace :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ => Equiv.refl _⟩
  have hpPerm : IsProbDist pPerm := ⟨fun _ => by positivity, by
    simp [pPerm, (Nat.cast_pos.mpr hPerm_card_pos).ne']⟩
  let fibPosMarg : Word (Fin 4 → Fin P.q) b.1 → Fin b.1 →
      ((Fin P.lSig → Fin P.q) × Fin P.T_tag) → ℝ := fun R_tr i st =>
    (∏ ℓ : Fin P.lSig,
      if S_mask R_tr i then
        gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
          (prodStepEquiv P b.1 (i, ℓ.castSucc))) (st.1 ℓ)
      else 1 / (P.q : ℝ)) * (1 / (P.T_tag : ℝ))
  have hfibPos_prob : ∀ R_tr i, IsProbDist (fibPosMarg R_tr i) := fun R_tr i => by
    have hp1 : IsProbDist (fun sig : Fin P.lSig → Fin P.q => ∏ ℓ : Fin P.lSig,
        if S_mask R_tr i then gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr)
          (pFib R_tr) (prodStepEquiv P b.1 (i, ℓ.castSucc))) (sig ℓ) else 1 / (P.q : ℝ)) := by
      refine prod_pi_isProbDist (fun _ => Fin P.q) _ (fun ℓ => ?_)
      by_cases hm : S_mask R_tr i
      · simp only [hm, ↓reduceIte]
        exact (gibbsSigCenterProb_prop P ℓ _ (p' := fun _ => 1 / (P.q : ℝ))
          ⟨fun _ => by positivity, by simp [hqR.ne']⟩).1
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ => by positivity, by simp [hqR.ne']⟩
    refine ⟨fun st => mul_nonneg (hp1.1 st.1) (by positivity), ?_⟩
    dsimp [fibPosMarg]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div,
      div_self (Nat.cast_pos.mpr P.T_tag_pos).ne', mul_one]
    exact hp1.2
  -- Equivalence between `pIdealFib R_tr y_fib` and `∏ i, fibPosMarg R_tr i ...`
  have hpIdeal_pos_eq : ∀ (R_tr : Word (Fin 4 → Fin P.q) b.1) (y_id : Word P.M0 b.1),
      pIdealFib R_tr (eRF y_id).2 = ∏ i : Fin b.1,
        fibPosMarg R_tr i (fun ℓ => mainSig P (y_id i).1 ℓ, mainTag P (y_id i).1) := by
    intro R_tr y_id
    dsimp [pIdealFib]
    rw [← Equiv.prod_comp (prodStepEquiv P b.1), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fin.prod_univ_castSucc]
    have htag_eq : idealFibStepMarg P b.1 (S_mask R_tr) (pFib R_tr)
        (prodStepEquiv P b.1 (i, Fin.last P.lSig))
        ((eRF y_id).2 (prodStepEquiv P b.1 (i, Fin.last P.lSig))) = 1 / (P.T_tag : ℝ) := by
      have hk_div : (prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 / (P.lSig + 1) = i.1 := by
        dsimp [prodStepEquiv]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 <
            P.lSig + 1),
          Nat.div_eq_of_lt (Fin.last P.lSig).2, zero_add]
      have hk_mod : (prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 % (P.lSig + 1) = P.lSig := by
        dsimp [prodStepEquiv]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (Fin.last P.lSig).2]
      dsimp [idealFibStepMarg]
      have hi' : (⟨(prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (prodStepEquiv P b.1 (i,
              Fin.last P.lSig)).2)⟩ :
          Fin b.1) = i := by ext; exact hk_div
      rw [hi', hk_mod]
      by_cases hm : S_mask R_tr i
      · simp [hm]
      · have hmf : S_mask R_tr i = false := Bool.eq_false_iff.mpr hm
        have hns : ¬ (prodStepEquiv P b.1 (i, Fin.last P.lSig)).1 % (P.lSig + 1) < P.lSig := by
          rw [hk_mod]; simp
        have hcard : Fintype.card (stepAlpha P b.1 (prodStepEquiv P b.1 (i, Fin.last P.lSig))) =
            P.T_tag := Fintype.card_congr (stepAlphaEquivTag P b.1 hns)
        simp [hmf, hcard]
    have hsig_eq : ∀ ℓ : Fin P.lSig, idealFibStepMarg P b.1 (S_mask R_tr) (pFib R_tr)
        (prodStepEquiv P b.1 (i, ℓ.castSucc))
        ((eRF y_id).2 (prodStepEquiv P b.1 (i, ℓ.castSucc))) =
        if S_mask R_tr i then gibbsSigCenterProb P ℓ (stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
          (prodStepEquiv P b.1 (i, ℓ.castSucc))) (mainSig P (y_id i).1 ℓ) else 1 / (P.q : ℝ) := by
      intro ℓ
      have hk_div : (prodStepEquiv P b.1 (i, ℓ.castSucc)).1 / (P.lSig + 1) = i.1 := by
        dsimp [prodStepEquiv]; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 <
            P.lSig + 1),
          Nat.div_eq_of_lt ℓ.castSucc.2, zero_add]
      have hk_mod : (prodStepEquiv P b.1 (i, ℓ.castSucc)).1 % (P.lSig + 1) = ℓ.1 := by
        dsimp [prodStepEquiv]; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (Nat.lt_succ_of_lt ℓ.2)]
      have hi' : (⟨(prodStepEquiv P b.1 (i, ℓ.castSucc)).1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (prodStepEquiv P b.1 (i, ℓ.castSucc)).2)⟩ :
          Fin b.1) = i := by ext; exact hk_div
      have hs_lt : (prodStepEquiv P b.1 (i, ℓ.castSucc)).1 % (P.lSig + 1) < P.lSig := by
        rw [hk_mod]; exact ℓ.2
      have hmsig : stepAlphaEquivSig P b.1 hs_lt ((eRF y_id).2 (prodStepEquiv P b.1 (i,
          ℓ.castSucc))) =
          mainSig P (y_id i).1 ℓ := by
        have hy := (eRF.symm_apply_apply y_id).symm
        have h1 := rawFiberEquiv_symm_mainSig P b.1 (eRF y_id).1 (eRF y_id).2 i ℓ hs_lt
        rw [← hy] at h1; exact h1.symm
      dsimp [idealFibStepMarg]
      rw [hi']
      by_cases hm : S_mask R_tr i
      · simp only [hm, ↓reduceIte, hs_lt, ↓reduceDIte, hmsig]
        have hℓ_eq : (⟨(prodStepEquiv P b.1 (i, ℓ.castSucc)).1 % (P.lSig + 1),
            hs_lt⟩ : Fin P.lSig) = ℓ := by
          ext; exact hk_mod
        rw [hℓ_eq]
      · have hmf : S_mask R_tr i = false := Bool.eq_false_iff.mpr hm
        have hcard : Fintype.card (stepAlpha P b.1 (prodStepEquiv P b.1 (i, ℓ.castSucc))) = P.q :=
          Fintype.card_congr (stepAlphaEquivSig P b.1 hs_lt)
        simp [hmf, hcard]
    simp_rw [hsig_eq, htag_eq]; rfl
  let PosChoice := ProbeNoiseSpace P × (Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag)
  let ηDef : ProbeNoiseSpace P := ⟨fun _ => none,
    ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 (by
      have h1 : P.q = 2 ^ P.kPow := rfl
      have h2 : P.kPow < P.q := Nat.lt_pow_self (by norm_num : 1 < 2)
      have h3 : P.kPow ≤ 16 * (P.B + 1) := by unfold CompilerParams.B; omega
      unfold CompilerParams.T_tag; exact le_trans (by rw [h1]) (Nat.pow_le_pow_right (by norm_num)
          h3))⟩,
     fun _ _ h => Fin.ext (Fin.mk.inj h)⟩⟩
  let freeDef : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag :=
    fun _ => (fun _ => ⟨0, hq⟩, ⟨0, P.T_tag_pos⟩)
  let p_mask : Fin b.1 → ℝ := fun i =>
    ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * (if S_mask R i then (1 : ℝ) else 0)
  have hp_mask_bnd : ∀ i, 0 ≤ p_mask i ∧ p_mask i ≤ 1 := fun i => by
    refine ⟨Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R) (by split_ifs <;> norm_num)),
      ?_⟩
    calc
      p_mask i ≤ ∑ R, pRaw R * 1 := Finset.sum_le_sum (fun R _ =>
        mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hpRaw_prob.1 R))
      _ = 1 := by simp [hpRaw_prob.2]
  have hH_px : shannonEntropy px =
      shannonEntropy pRaw + ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * shannonEntropy (pFib R) := by
    have h1 : shannonEntropy (fun Ry => px (eRF.symm Ry)) = shannonEntropy px :=
      shannonEntropy_equiv_invariant eRF.symm px
    rw [← h1, entropy_chain_rule hpx_rf]
    congr 1; refine Finset.sum_congr rfl (fun R _ => ?_)
    by_cases hR : pRaw R = 0
    · simp [hR]
    · simp [pFib, hR]
  have hp_mask_var : ∑ i : Fin b.1, p_mask i * (1 - p_mask i) ≤
      (b.1 : ℝ) * (permTestE0 P : ℝ) * u :=
    permTest_extract_mask_var T P hm hn hr b s u hu0 hsu1 px pbuf pRaw hpRaw_prob pFib S_mask
      hraw_nn hH_px γRaw hraw_cpl pIdealFib γFib hfib_cpl pSeedRaw hcondRaw hpSeedRaw uRaw
      (fun _ => rfl) γ_1role (fun _ _ _ => rfl) hγ1_mask fibPosMarg hfibPos_prob
      (fun _ _ _ => rfl) hpIdeal_pos_eq p_mask (fun _ => rfl)
  let A_set : Finset (Fin b.1) := Finset.univ.filter (fun i => 1 / 2 ≤ p_mask i)
  have hA_err : ∑ i ∈ A_set, (1 - p_mask i) ≤ 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by
    have hpt : ∀ i ∈ A_set, 1 - p_mask i ≤ 2 * (p_mask i * (1 - p_mask i)) := fun i hi => by
      have hp_ge : 1 / 2 ≤ p_mask i := (Finset.mem_filter.mp hi).2
      have h1 : 0 ≤ 1 - p_mask i := by linarith [(hp_mask_bnd i).2]
      nlinarith
    have hsub : ∑ i ∈ A_set, p_mask i * (1 - p_mask i) ≤
        ∑ i : Fin b.1, p_mask i * (1 - p_mask i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (hp_mask_bnd i).1 (by linarith [(hp_mask_bnd i).2]))
    calc
      ∑ i ∈ A_set, (1 - p_mask i) ≤ ∑ i ∈ A_set, 2 * (p_mask i * (1 - p_mask i)) :=
        Finset.sum_le_sum hpt
      _ = 2 * ∑ i ∈ A_set, p_mask i * (1 - p_mask i) := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ i : Fin b.1, p_mask i * (1 -
          p_mask i) := mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ ≤ 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) *
          u) := mul_le_mul_of_nonneg_left hp_mask_var (by norm_num)
  have hAc_err : ∑ i ∈ Finset.univ \ A_set, p_mask i ≤
      2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by
    have hpt : ∀ i ∈ Finset.univ \ A_set, p_mask i ≤ 2 * (p_mask i * (1 -
        p_mask i)) := fun i hi => by
      have hi' : ¬ 1 / 2 ≤ p_mask i := fun h =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hp_lt : p_mask i < 1 / 2 := lt_of_not_ge hi'
      nlinarith [(hp_mask_bnd i).1]
    have hsub : ∑ i ∈ Finset.univ \ A_set, p_mask i * (1 - p_mask i) ≤
        ∑ i : Fin b.1, p_mask i * (1 - p_mask i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (hp_mask_bnd i).1 (by linarith [(hp_mask_bnd i).2]))
    calc
      ∑ i ∈ Finset.univ \ A_set, p_mask i ≤
          ∑ i ∈ Finset.univ \ A_set, 2 * (p_mask i * (1 - p_mask i)) :=
        Finset.sum_le_sum hpt
      _ = 2 * ∑ i ∈ Finset.univ \ A_set, p_mask i * (1 - p_mask i) := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ i : Fin b.1, p_mask i * (1 -
          p_mask i) := mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ ≤ 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) *
          u) := mul_le_mul_of_nonneg_left hp_mask_var (by norm_num)
  have hS_tot_ge : 2 * c * (b.1 : ℝ) ≤ ∑ i : Fin b.1, p_mask i := by
    have hsum_eq : ∑ i : Fin b.1, p_mask i =
        ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
          (if S_mask R i then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun R _ => (Finset.mul_sum _ _ _).symm)
    have hrt_ge : (r0 : ℝ) / 2 ≤ (rt : ℝ) := by exact_mod_cast hrt1
    have hu_le1 : (5 + 4 * (permTestD1 P : ℝ)) * u ≤ (r0 : ℝ) / 4 := by
      have hpos : 0 < 5 + 4 * (permTestD1 P : ℝ) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hu_u0.1 hpos.le
      have hrew : (5 + 4 * (permTestD1 P : ℝ)) *
          ((r0 : ℝ) / (4 * (5 + 4 * (permTestD1 P : ℝ)))) = (r0 : ℝ) / 4 := by
        field_simp [hpos.ne']
      linarith
    have hc_eq : (b.1 : ℝ) * ((r0 : ℝ) / 4) / (permTestD1 P : ℝ) = 2 * c * (b.1 : ℝ) := by
      dsimp [c]; ring
    have hnum_ge : (r0 : ℝ) / 4 ≤ (rt : ℝ) - (5 + 4 * (permTestD1 P : ℝ)) * u := by linarith
    have hdiv_ge := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_ge hb_pos.le)
      hD1_pos.le
    rw [hsum_eq]; linarith [heq63.2]
  have hE0_u_le : 2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) ≤ c * (b.1 : ℝ) := by
    have hE0_pos : 0 < (permTestE0 P : ℝ) := by
      exact_mod_cast (show 0 < permTestE0 P from by unfold permTestE0; omega)
    have h1 := mul_le_mul_of_nonneg_left hu_u0.2 (by positivity :
      0 ≤ 2 * (b.1 : ℝ) * (permTestE0 P : ℝ))
    have hrew : 2 * (b.1 : ℝ) * (permTestE0 P : ℝ) *
        ((r0 : ℝ) / (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ))) = c * (b.1 : ℝ) := by
      dsimp [c]; field [hD1_pos.ne', hE0_pos.ne']
    linarith
  have hc_le_A : c * (b.1 : ℝ) ≤ (A_set.card : ℝ) := by
    have hsplit : ∑ i : Fin b.1, p_mask i =
        (∑ i ∈ A_set, p_mask i) + ∑ i ∈ Finset.univ \ A_set, p_mask i := by
      rw [← Finset.sum_sdiff (Finset.subset_univ A_set)]; ring
    have hA_le : ∑ i ∈ A_set, p_mask i ≤ (A_set.card : ℝ) := by
      calc
        ∑ i ∈ A_set, p_mask i ≤ ∑ _i ∈ A_set, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => (hp_mask_bnd i).2)
        _ = (A_set.card : ℝ) := by simp
    linarith
  have hA_pos : 0 < A_set.card := by
    have hposR : (0 : ℝ) < (A_set.card : ℝ) := lt_of_lt_of_le (mul_pos hc_pos hb_pos) hc_le_A
    exact_mod_cast hposR
  -- §6.5: Build ForcedCenterModel on `n_len = A_set.card` and lift any `IsValidProbeRawJoint`
  let n_len : ℕ := A_set.card
  let eA : Fin n_len ≃ A_set := (Fintype.equivFin A_set).symm
  let splice : Word (Fin 4 → Fin P.q) n_len → Word (Fin 4 → Fin P.q) b.1 →
      Word (Fin 4 → Fin P.q) b.1 := fun R_live R_pad i =>
    if hi : i ∈ A_set then R_live (eA.symm ⟨i, hi⟩) else R_pad i
  let M : ForcedCenterModel T P n_len :=
    { Seed := SeedRaw × Word (Fin 4 → Fin P.q) b.1
      pSeed := fun s => pSeedRaw s.1 * uRaw s.2
      hpSeed := ⟨fun s => mul_nonneg (hpSeedRaw.1 s.1) (huRaw_prob.1 s.2), by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, huRaw_prob.2, mul_one, hpSeedRaw.2]⟩
      C := fun R_live s j ℓ =>
        let R_tr := s.1 (splice R_live s.2)
        stepDetCenter P b.1 (S_mask R_tr) (pFib R_tr)
          (prodStepEquiv P b.1 ((eA j).1, ℓ.castSucc)) }
  refine ⟨n_len, hA_pos, hc_le_A, M, fun J hJ => ?_⟩
  let κ_J := (Fin P.q → Word (Fin 4 → Fin P.q) n_len) × (Fin P.q → M.Seed) × (Fin b.1 → PosChoice)
  let posProbJ : (Fin P.q → Word (Fin 4 → Fin P.q) n_len) → (Fin P.q → M.Seed) →
      Fin b.1 → PosChoice → ℝ := fun Rq sq i pc =>
    let R_tr : Fin P.q → Word (Fin 4 → Fin P.q) b.1 := fun r => (sq r).1 (splice (Rq r) (sq r).2)
    if (i ∈ A_set ∧ ∀ r, S_mask (R_tr r) i = true) ∧ J Rq ≠ 0 then
      probeNoiseProb P pc.1 * (if pc.2 = freeDef then (1 : ℝ) else 0)
    else
      (if pc.1 = ηDef then (1 : ℝ) else 0) * ∏ r : Fin P.q, fibPosMarg (R_tr r) i (pc.2 r)
  have hposProbJ : ∀ Rq sq i, IsProbDist (posProbJ Rq sq i) := fun Rq sq i => by
    let R_tr : Fin P.q → Word (Fin 4 → Fin P.q) b.1 := fun r => (sq r).1 (splice (Rq r) (sq r).2)
    have hp1 : IsProbDist (probeNoiseProb P) := (probeNoiseProb_props P _ _).1
    refine ⟨fun pc => ?_, ?_⟩
    · dsimp [posProbJ]; split_ifs
      · exact mul_nonneg (hp1.1 pc.1) (by split_ifs <;> norm_num)
      · exact mul_nonneg (by split_ifs <;> norm_num)
          (Finset.prod_nonneg (fun r _ => (hfibPos_prob _ i).1 _))
    · dsimp [posProbJ]; rw [Fintype.sum_prod_type]
      split_ifs
      · simp_rw [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
        exact hp1.2
      · simp_rw [← Finset.mul_sum]
        have hprod : ∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
            ∏ r : Fin P.q, fibPosMarg (R_tr r) i (f r) = 1 :=
          (prod_pi_isProbDist (fun _ => (Fin P.lSig → Fin P.q) × Fin P.T_tag)
            (fun r => fibPosMarg (R_tr r) i) (fun r => hfibPos_prob _ i)).2
        simp [hprod]
  let pJ : κ_J → ℝ := fun ⟨Rq, sq, pv⟩ =>
    J Rq * (∏ r : Fin P.q, M.pSeed (sq r)) * ∏ i : Fin b.1, posProbJ Rq sq i (pv i)
  have hpJ : IsProbDist pJ := by
    refine ⟨fun ⟨Rq, sq, pv⟩ => mul_nonneg (mul_nonneg (hJ.1.1 Rq)
        (Finset.prod_nonneg (fun r _ => M.hpSeed.1 _)))
        (Finset.prod_nonneg (fun i _ => (hposProbJ Rq sq i).1 _)), ?_⟩
    rw [Fintype.sum_prod_type]
    have h1 : ∀ Rq, (∑ x : (Fin P.q → M.Seed) × (Fin b.1 → PosChoice),
        pJ ⟨Rq, x.1, x.2⟩) = J Rq := fun Rq => by
      rw [Fintype.sum_prod_type]
      have h2 : ∀ sq, (∑ pv : Fin b.1 → PosChoice, pJ ⟨Rq, sq, pv⟩) =
          J Rq * ∏ r : Fin P.q, M.pSeed (sq r) := fun sq => by
        dsimp [pJ]; simp_rw [← Finset.mul_sum]
        rw [(prod_pi_isProbDist _ (posProbJ Rq sq) (hposProbJ Rq sq)).2, mul_one]
      rw [Finset.sum_congr rfl (fun sq _ => h2 sq), ← Finset.mul_sum,
        (prod_pi_isProbDist _ (fun _ => M.pSeed) (fun _ => M.hpSeed)).2, mul_one]
    rw [Finset.sum_congr rfl (fun Rq _ => h1 Rq), hJ.1.2]
  let projJ : κ_J → Fin P.q → Ω1 := fun ⟨Rq, sq, pv⟩ r =>
    let R_id := splice (Rq r) (sq r).2
    let R_tr := (sq r).1 R_id
    let y_id : Word P.M0 b.1 := fun i =>
      if hcond : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1 (splice (Rq r') (sq r').2)) i = true) ∧
          J Rq ≠ 0 then
        probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩))
          (fun ℓ r' => M.C (Rq r') (sq r') (eA.symm ⟨i, hcond.1.1⟩) ℓ) (pv i).1 r
      else
        mainIdxEncode P (R_id i) ((pv i).2 r).1 ((pv i).2 r).2
    (R_tr, y_id)
  have hmarg_J : ∀ (r : Fin P.q) (y : Ω1),
      (∑ α : κ_J, if projJ α r = y then pJ α else 0) = margRight γ_1role y := by
    intro r y
    let R_id0 := (eRF y.2).1
    let y_id0 : Fin b.1 → Fin P.M0 := y.2
    let f0 := y.1
    rw [hmarg_r_eq y]
    have hsplit_all : (∑ α : κ_J, if projJ α r = y then pJ α else 0) =
        (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len,
          ∑ sq : Fin P.q → M.Seed,
            if splice (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 R_id0 = f0 then
              J Rq * (∏ r', M.pSeed (sq r')) *
              pIdealFib f0 (eRF y_id0).2
            else 0) := by
      have hpi_sum_pv : ∀ (Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len) (sq : Fin P.q → M.Seed),
          splice (Rq r) (sq r).2 = R_id0 → (sq r).1 R_id0 = f0 →
          (∑ pv : Fin b.1 → PosChoice,
            (if (fun i => (projJ ⟨Rq, sq, pv⟩ r).2 i) = y_id0 then
              ∏ i : Fin b.1, posProbJ Rq sq i (pv i) else 0)) =
          pIdealFib f0 (eRF y_id0).2 := by
        intro Rq sq hRid hRf0
        have hiff_y : ∀ pv : Fin b.1 → PosChoice,
            ((fun i => (projJ ⟨Rq, sq, pv⟩ r).2 i) = y_id0) ↔
            (∀ i : Fin b.1, (projJ ⟨Rq, sq, pv⟩ r).2 i = y_id0 i) := fun pv => by
          constructor <;> intro h
          · intro i; exact congrFun h i
          · exact funext h
        have hprod_y : ∀ pv : Fin b.1 → PosChoice,
            (if (fun i => (projJ ⟨Rq, sq, pv⟩ r).2 i) = y_id0 then
              ∏ i : Fin b.1, posProbJ Rq sq i (pv i) else 0) =
            ∏ i : Fin b.1,
              (if (projJ ⟨Rq, sq, pv⟩ r).2 i = y_id0 i then
                posProbJ Rq sq i (pv i) else 0) := fun pv => by
          rw [hiff_y]
          by_cases hy : ∀ i, (projJ ⟨Rq, sq, pv⟩ r).2 i = y_id0 i
          · simp [hy]
          · simp only [hy, ↓reduceIte]
            have hex : ∃ i0, (projJ ⟨Rq, sq, pv⟩ r).2 i0 ≠ y_id0 i0 := by
              by_contra hall; apply hy; intro i; by_contra hne; exact hall ⟨i, hne⟩
            obtain ⟨i0, hi0⟩ := hex
            exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])).symm
        let single_y : Fin b.1 → PosChoice → Fin P.M0 := fun i pc =>
          if hcond : (i ∈ A_set ∧ ∀ r', S_mask ((sq r').1 (splice (Rq r') (sq r').2)) i = true) ∧
              J Rq ≠ 0 then
            probeNoiseTuple P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩))
              (fun ℓ r' => M.C (Rq r') (sq r') (eA.symm ⟨i, hcond.1.1⟩) ℓ) pc.1 r
          else
            mainIdxEncode P (R_id0 i) (pc.2 r).1 (pc.2 r).2
        have hsingle_eq : ∀ pv i, (projJ ⟨Rq, sq, pv⟩ r).2 i = single_y i (pv i) := fun pv i => by
          dsimp [projJ, single_y]; rw [hRid]
        simp_rw [hprod_y, hsingle_eq]
        rw [← Fintype.prod_sum, hpIdeal_pos_eq f0 y_id0]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hraw_y : mainRaw P (y_id0 i).1 = R_id0 i := by
          have hy0 := (eRF.symm_apply_apply y_id0).symm
          have h3 := rawFiberEquiv_symm_mainRaw P b.1 R_id0 (eRF y_id0).2 i
          rw [← hy0] at h3; exact h3.symm
        by_cases hcond : (i ∈ A_set ∧
            ∀ r', S_mask ((sq r').1 (splice (Rq r') (sq r').2)) i = true) ∧ J Rq ≠ 0
        · have hR_tr_f0 : (sq r).1 (splice (Rq r) (sq r).2) = f0 := by rw [hRid, hRf0]
          have hR_raw_eq : Rq r (eA.symm ⟨i, hcond.1.1⟩) = R_id0 i := by
            have := congrFun hRid i
            dsimp [splice] at this; simp only [hcond.1.1, ↓reduceDIte] at this; exact this
          have hC_eq : (fun ℓ => M.C (Rq r) (sq r) (eA.symm ⟨i, hcond.1.1⟩) ℓ) =
              fun ℓ => stepDetCenter P b.1 (S_mask f0) (pFib f0)
                (prodStepEquiv P b.1 (i, ℓ.castSucc)) := by
            ext ℓ; dsimp [M]; rw [hR_tr_f0]; simp
          have hp_sum := (probeNoiseProb_props P (fun r' => Rq r' (eA.symm ⟨i, hcond.1.1⟩))
            (fun ℓ r' => M.C (Rq r') (sq r') (eA.symm ⟨i, hcond.1.1⟩) ℓ)).2.2
            r (mainSig P (y_id0 i).1) (mainTag P (y_id0 i).1)
          have hC_r : (fun ℓ => M.C (Rq r) (sq r) (eA.symm ⟨i, hcond.1.1⟩) ℓ) =
              (fun ℓ => (fun ℓ' r' => M.C (Rq r') (sq r') (eA.symm ⟨i, hcond.1.1⟩) ℓ') ℓ r) := rfl
          have hsm : S_mask f0 i = true := by rw [← hR_tr_f0]; exact hcond.1.2 r
          have hsplit_pc : (∑ pc : PosChoice, if single_y i pc = y_id0 i then
              posProbJ Rq sq i pc else 0) =
              ∑ η : ProbeNoiseSpace P,
                if (fun ℓ => applyDisjointErr
                  (fun r' => M.C (Rq r') (sq r') (eA.symm ⟨i, hcond.1.1⟩) ℓ) (η.1 ℓ) r) =
                  mainSig P (y_id0 i).1 ∧ η.2 r = mainTag P (y_id0 i).1
                then probeNoiseProb P η else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun η _ => ?_)
            dsimp [single_y, posProbJ, probeNoiseTuple]
            simp only [hcond, ↓reduceIte, ↓reduceDIte]
            have hpt_f : ∀ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
                (if mainIdxEncode P (Rq r (eA.symm ⟨i, hcond.1.1⟩))
                    (fun ℓ => applyDisjointErr
                      (fun r' => M.C (Rq r') (sq r') (eA.symm ⟨i, hcond.1.1⟩) ℓ) (η.1 ℓ) r)
                    (η.2 r) = y_id0 i
                  then probeNoiseProb P η * (if f = freeDef then (1 : ℝ) else 0) else 0) =
                (if f = freeDef then 1 else 0) * (if mainIdxEncode P (R_id0 i)
                    (fun ℓ => applyDisjointErr
                      (fun r' => M.C (Rq r') (sq r') (eA.symm ⟨i, hcond.1.1⟩) ℓ) (η.1 ℓ) r)
                    (η.2 r) = y_id0 i then probeNoiseProb P η else 0) := fun f => by
              rw [hR_raw_eq]; split_ifs <;> ring
            simp_rw [hpt_f, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              one_mul]
            have hm_iff : mainIdxEncode P (R_id0 i)
                (fun ℓ => applyDisjointErr
                  (fun r' => M.C (Rq r') (sq r') (eA.symm ⟨i, hcond.1.1⟩) ℓ) (η.1 ℓ) r)
                (η.2 r) = y_id0 i ↔
                (fun ℓ => applyDisjointErr
                  (fun r' => M.C (Rq r') (sq r') (eA.symm ⟨i, hcond.1.1⟩) ℓ) (η.1 ℓ) r) =
                  mainSig P (y_id0 i).1 ∧ η.2 r = mainTag P (y_id0 i).1 := by
              constructor <;> intro h
              · constructor
                · ext ℓ; have := congrArg (fun m => mainSig P m.1 ℓ) h
                  simpa [mainSig_mainIdxEncode] using this
                · have := congrArg (fun m => mainTag P m.1) h
                  simpa [mainTag_mainIdxEncode] using this
              · rw [← mainIdxEncode_eta P (y_id0 i), hraw_y, h.1, h.2]
            simp only [hm_iff]
          rw [hsplit_pc, hp_sum]
          dsimp [fibPosMarg]; simp only [hsm, ↓reduceIte]; congr 1
          refine Finset.prod_congr rfl (fun ℓ _ => ?_)
          rw [congrFun hC_eq ℓ]
        · have hsplit_pc : (∑ pc : PosChoice, if single_y i pc = y_id0 i then
              posProbJ Rq sq i pc else 0) =
              ∑ st : (Fin P.lSig → Fin P.q) × Fin P.T_tag,
                if st = (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1) then
                  fibPosMarg ((sq r).1 (splice (Rq r) (sq r).2)) i st else 0 := by
            rw [Fintype.sum_prod_type]
            have hη : ∀ η : ProbeNoiseSpace P,
                (∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
                  if single_y i (η, f) = y_id0 i then posProbJ Rq sq i (η, f) else 0) =
                (if η = ηDef then (1 : ℝ) else 0) *
                  ∑ f : Fin P.q → (Fin P.lSig → Fin P.q) × Fin P.T_tag,
                    if f r = (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1) then
                      ∏ r' : Fin P.q,
                        fibPosMarg ((sq r').1 (splice (Rq r') (sq r').2)) i (f r') else 0 := by
              intro η
              refine Finset.sum_congr rfl (fun f _ => ?_)
              dsimp [single_y, posProbJ]
              simp only [hcond, ↓reduceIte, ↓reduceDIte]
              have hm_iff : mainIdxEncode P (R_id0 i) (f r).1 (f r).2 = y_id0 i ↔
                  f r = (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1) := by
                constructor <;> intro h
                · ext
                  · exact (mainSig_mainIdxEncode P _ _ _ _).symm.trans
                      (congrArg (fun m => mainSig P m.1 _) h)
                  · exact (mainTag_mainIdxEncode P _ _ _).symm.trans
                      (congrArg (fun m => mainTag P m.1) h)
                · rw [← mainIdxEncode_eta P (y_id0 i), hraw_y, h]; rfl
              rw [hm_iff]; split_ifs <;> ring
            simp_rw [hη, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              one_mul]
            have hm_f := prod_pi_eval_marginal
              (fun _ => (Fin P.lSig → Fin P.q) × Fin P.T_tag)
              (fun r' => fibPosMarg ((sq r').1 (splice (Rq r') (sq r').2)) i)
              (fun r' => hfibPos_prob _ i) r
              (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1)
            rw [Finset.sum_eq_single (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1)]
            · simp [hm_f]
            · intro st _ hne; simp [hne.symm]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          rw [hsplit_pc, Finset.sum_eq_single (mainSig P (y_id0 i).1, mainTag P (y_id0 i).1)]
          · simp only [↓reduceIte, hRid, hRf0]
          · intro st _ hne; simp [hne.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
      have hiff : ∀ (Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len) (sq : Fin P.q → M.Seed)
          (pv : Fin b.1 → PosChoice),
          projJ ⟨Rq, sq, pv⟩ r = y ↔
          splice (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 R_id0 = f0 ∧
            (fun i => (projJ ⟨Rq, sq, pv⟩ r).2 i) = y_id0 := by
        intro Rq sq pv; constructor <;> intro h
        · have hR : splice (Rq r) (sq r).2 = R_id0 := by
            ext i s
            have hm1 : (projJ ⟨Rq, sq, pv⟩ r).2 i = y_id0 i := congrFun (congrArg Prod.snd h) i
            have hm2 : mainRaw P (projJ ⟨Rq, sq, pv⟩ r).2 i s = splice (Rq r) (sq r).2 i s := by
              dsimp [projJ]; split_ifs with hcond
              · have := mainRaw_mainIdxEncode P (Rq r (eA.symm ⟨i, hcond.1.1⟩))
                  (fun ℓ => applyDisjointErr _ ((pv i).1.1 ℓ) r) ((pv i).1.2 r) s
                dsimp [probeNoiseTuple] at this ⊢
                rw [this]; dsimp [splice]; simp [hcond.1.1]
              · exact mainRaw_mainIdxEncode P _ _ _ s
            have hm3 : mainRaw P (y_id0 i) s = R_id0 i s := by
              have hy0 := (eRF.symm_apply_apply y_id0).symm
              have h3 := rawFiberEquiv_symm_mainRaw P b.1 R_id0 (eRF y_id0).2 i
              rw [← hy0] at h3; exact congrFun h3.symm s
            rw [← hm2, hm1, hm3]
          have hf : (sq r).1 R_id0 = f0 := by
            have := congrArg Prod.fst h; dsimp [projJ] at this; rw [← hR]; exact this
          exact ⟨hR, hf, funext (fun i => congrFun (congrArg Prod.snd h) i)⟩
        · ext
          · dsimp [projJ]; rw [h.1]; exact h.2.1
          · exact congrFun h.2.2 _
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hiff]
      refine Finset.sum_congr rfl (fun Rq _ => Finset.sum_congr rfl (fun sq _ => ?_))
      by_cases hrf : splice (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 R_id0 = f0
      · simp only [hrf, true_and, ↓reduceIte]
        have hrew_pv : (∑ pv : Fin b.1 → PosChoice,
            if (fun i => (projJ ⟨Rq, sq, pv⟩ r).2 i) = y_id0 then pJ ⟨Rq, sq, pv⟩ else 0) =
            J Rq * (∏ r', M.pSeed (sq r')) *
              ∑ pv : Fin b.1 → PosChoice, if (fun i => (projJ ⟨Rq, sq, pv⟩ r).2 i) = y_id0 then
                ∏ i : Fin b.1, posProbJ Rq sq i (pv i) else 0 := by
          dsimp [pJ]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun pv _ => by split_ifs <;> ring)
        rw [hrew_pv, hpi_sum_pv Rq sq hrf.1 hrf.2]
      · simp only [hrf, false_and, ↓reduceIte]
        exact Finset.sum_eq_zero (fun _ _ => rfl)
    rw [hsplit_all]
    have hfactor : ∀ (Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len) (sq : Fin P.q → M.Seed),
        (if splice (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 R_id0 = f0 then
          J Rq * (∏ r', M.pSeed (sq r')) * pIdealFib f0 (eRF y_id0).2 else 0) =
        J Rq * ((∏ r', M.pSeed (sq r')) *
          (if splice (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 R_id0 = f0 then 1 else 0)) *
          pIdealFib f0 (eRF y_id0).2 := fun Rq sq => by split_ifs <;> ring
    simp_rw [hfactor, ← Finset.sum_mul]
    congr 1
    have hsum_sq : ∀ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len,
        (∑ sq : Fin P.q → M.Seed, J Rq * ((∏ r', M.pSeed (sq r')) *
          (if splice (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 R_id0 = f0 then (1 : ℝ) else 0))) =
        J Rq * (if ∀ j : Fin n_len, Rq r j = R_id0 (eA j).1 then
          pSeedRaw f0 * (1 / ((P.q ^ (4 * (b.1 - n_len)) : ℕ) : ℝ)) else 0) := by
      intro Rq
      rw [← Finset.mul_sum]
      congr 1
      have hprod_sq : ∀ sq : Fin P.q → M.Seed,
          (∏ r', M.pSeed (sq r')) *
            (if splice (Rq r) (sq r).2 = R_id0 ∧ (sq r).1 R_id0 = f0 then (1 : ℝ) else 0) =
          ∏ r' : Fin P.q, if r' = r then
            M.pSeed (sq r') * (if splice (Rq r) (sq r').2 = R_id0 ∧ (sq r').1 R_id0 = f0
              then (1 : ℝ) else 0) else M.pSeed (sq r') := fun sq => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        simp only [↓reduceIte]
        have hrest : ∏ r' ∈ Finset.univ.erase r,
            (if r' = r then M.pSeed (sq r') * _ else M.pSeed (sq r')) =
            ∏ r' ∈ Finset.univ.erase r, M.pSeed (sq r') :=
          Finset.prod_congr rfl (fun r' hr' => by simp [(Finset.mem_erase.mp hr').1])
        rw [hrest, ← Finset.mul_prod_erase Finset.univ (fun r' => M.pSeed (sq r'))
          (Finset.mem_univ r)]
        ring
      rw [Finset.sum_congr rfl (fun sq _ => hprod_sq sq), ← Fintype.prod_sum]
      have hfac_r' : ∀ r' : Fin P.q, r' ≠ r → (∑ s : M.Seed,
          (if r' = r then M.pSeed s * _ else M.pSeed s)) = 1 := fun r' hr' => by
        simp only [hr', ↓reduceIte]; exact M.hpSeed.2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      have hrest1 : ∏ r' ∈ Finset.univ.erase r, _ = 1 :=
        Finset.prod_eq_one (fun r' hr' => hfac_r' r' (Finset.mem_erase.mp hr').1)
      simp only [↓reduceIte, hrest1, mul_one]
      rw [Fintype.sum_prod_type]
      have hseed_eq : ∀ f R_pad, M.pSeed (f, R_pad) *
          (if splice (Rq r) R_pad = R_id0 ∧ f R_id0 = f0 then (1 : ℝ) else 0) =
          (if f R_id0 = f0 then pSeedRaw f else 0) *
            (if splice (Rq r) R_pad = R_id0 then uRaw R_pad else 0) := fun f R_pad => by
        dsimp [M]
        by_cases h1 : splice (Rq r) R_pad = R_id0 <;> by_cases h2 : f R_id0 = f0 <;>
          simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte, mul_zero, zero_mul]
        ring
      simp_rw [hseed_eq, ← Finset.mul_sum, ← Finset.sum_mul,
        prod_pi_eval_marginal _ _ (fun _ => hcondRaw.1 _) R_id0 f0]
      congr 1
      by_cases hlive : ∀ j : Fin n_len, Rq r j = R_id0 (eA j).1
      · simp only [hlive, ↓reduceIte]
        have hspl_iff : ∀ R_pad : Word (Fin 4 → Fin P.q) b.1,
            splice (Rq r) R_pad = R_id0 ↔
            ∀ i : Fin b.1, i ∉ A_set → R_pad i = R_id0 i := fun R_pad => by
          constructor <;> intro h
          · intro i hi
            have := congrFun h i
            dsimp [splice] at this; simp only [hi, ↓reduceDIte] at this; exact this
          · ext i; dsimp [splice]; by_cases hi : i ∈ A_set
            · simp only [hi, ↓reduceDIte]; exact hlive (eA.symm ⟨i, hi⟩) |> fun hj => by
                have he : (eA (eA.symm ⟨i, hi⟩)).1 =
                    i := congrArg Subtype.val (eA.apply_symm_apply _)
                rw [hj, he]
            · simp only [hi, ↓reduceDIte]; exact h i hi
        have hu_prod : ∀ R_pad : Word (Fin 4 → Fin P.q) b.1,
            (if splice (Rq r) R_pad = R_id0 then uRaw R_pad else 0) =
            ∏ i : Fin b.1, if i ∈ A_set then 1 / ((P.q ^ 4 : ℕ) : ℝ)
              else (if R_pad i = R_id0 i then 1 / ((P.q ^ 4 : ℕ) : ℝ) else 0) := fun R_pad => by
          rw [hspl_iff]
          have hu_p : uRaw R_pad = ∏ _i : Fin b.1, (1 / ((P.q ^ 4 : ℕ) : ℝ)) := by
            dsimp [uRaw]; rw [Finset.prod_const, Finset.card_fin, one_div_pow, Nat.cast_pow,
              ← pow_mul, mul_comm 4 b.1]
          by_cases hp : ∀ i : Fin b.1, i ∉ A_set → R_pad i = R_id0 i
          · simp only [hp, ↓reduceIte, hu_p]
            refine Finset.prod_congr rfl (fun i _ => by split_ifs with hi <;> simp [hp i])
          · simp only [hp, ↓reduceIte]
            have hex : ∃ i0, i0 ∉ A_set ∧ R_pad i0 ≠ R_id0 i0 := by
              by_contra hall; apply hp; intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
            obtain ⟨i0, hi0, hne⟩ := hex
            exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0, hne])).symm
        rw [Finset.sum_congr rfl (fun R_pad _ => hu_prod R_pad), ← Fintype.prod_sum]
        have hfac_i : ∀ i : Fin b.1, (∑ x : Fin 4 → Fin P.q,
            if i ∈ A_set then 1 / ((P.q ^ 4 : ℕ) : ℝ)
            else (if x = R_id0 i then 1 / ((P.q ^ 4 : ℕ) : ℝ) else 0)) =
            if i ∈ A_set then (1 : ℝ) else 1 / ((P.q ^ 4 : ℕ) : ℝ) := fun i => by
          by_cases hi : i ∈ A_set
          · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_fun, Finset.card_fin,
              nsmul_eq_mul, mul_one_div, div_self (by positivity : ((P.q ^ 4 : ℕ) : ℝ) ≠ 0)]
          · simp [hi]
        simp_rw [hfac_i]
        rw [← Finset.prod_sdiff (Finset.subset_univ A_set)]
        have h1 : ∏ i ∈ A_set, (if i ∈ A_set then (1 : ℝ) else 1 / ((P.q ^ 4 : ℕ) : ℝ)) = 1 :=
          Finset.prod_eq_one (fun i hi => by simp [hi])
        have h2 : ∏ i ∈ Finset.univ \ A_set,
            (if i ∈ A_set then (1 : ℝ) else 1 / ((P.q ^ 4 : ℕ) : ℝ)) =
            1 / ((P.q ^ (4 * (b.1 - n_len)) : ℕ) : ℝ) := by
          have hpt : ∀ i ∈ Finset.univ \ A_set,
              (if i ∈ A_set then (1 : ℝ) else 1 / ((P.q ^ 4 : ℕ) : ℝ)) =
              1 / ((P.q ^ 4 : ℕ) : ℝ) := fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
          rw [Finset.prod_congr rfl hpt, Finset.prod_const,
              Finset.card_sdiff (Finset.subset_univ _),
            Finset.card_fin, one_div_pow, Nat.cast_pow, ← pow_mul]
          rfl
        rw [h2, h1, mul_one]
      · simp only [hlive, ↓reduceIte]
        have hex : ∃ j0, Rq r j0 ≠ R_id0 (eA j0).1 := by
          by_contra hall; apply hlive; intro j; by_contra hne; exact hall ⟨j, hne⟩
        obtain ⟨j0, hj0⟩ := hex
        refine Finset.sum_eq_zero (fun R_pad _ => ?_)
        have hne_s : splice (Rq r) R_pad ≠ R_id0 := fun h => hj0 (by
          have := congrFun h (eA j0).1
          dsimp [splice] at this
          simp only [(eA j0).2, ↓reduceDIte, Equiv.symm_apply_apply] at this
          exact this)
        simp [hne_s]
    simp_rw [hsum_sq]
    have hsplit_Rq : (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len,
        J Rq * (if ∀ j : Fin n_len, Rq r j = R_id0 (eA j).1 then
          pSeedRaw f0 * (1 / ((P.q ^ (4 * (b.1 - n_len)) : ℕ) : ℝ)) else 0)) =
        (∑ Rq, if Rq r = (fun j => R_id0 (eA j).1) then J Rq else 0) *
          (pSeedRaw f0 * (1 / ((P.q ^ (4 * (b.1 - n_len)) : ℕ) : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun Rq _ => ?_)
      have hiff_Rq : (∀ j : Fin n_len, Rq r j = R_id0 (eA j).1) ↔
          Rq r = (fun j => R_id0 (eA j).1) := ⟨fun h => funext h, fun h j => congrFun h j⟩
      rw [hiff_Rq]; split_ifs <;> ring
    rw [hsplit_Rq, hJ.2.1 r (fun j => R_id0 (eA j).1)]
    have hu_fac : (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
        (pSeedRaw f0 * (1 / ((P.q ^ (4 * (b.1 - n_len)) : ℕ) : ℝ))) =
        uRaw R_id0 * pSeedRaw f0 := by
      dsimp [uRaw]
      have hA_le : n_len ≤ b.1 := Finset.card_le_univ A_set |>.trans_eq (Fintype.card_fin b.1)
      have hpow_eq : P.q ^ (n_len * 4) * P.q ^ (4 * (b.1 - n_len)) = P.q ^ (b.1 * 4) := by
        rw [← pow_add]; congr 1; omega
      have hq_ne : (P.q : ℝ) ≠ 0 := hqR.ne'
      rw [mul_left_comm, one_div_mul_one_div, ← Nat.cast_mul, hpow_eq]
    rw [hu_fac]
    have hm_eq := prod_pi_eval_marginal (fun _ => Word (Fin 4 → Fin P.q) b.1)
      (fun R' => condRightDist γRaw R') (fun R' => hcondRaw.1 R') R_id0 f0
    rw [← hm_eq]
    have hu_mr : uRaw R_id0 = margRight γRaw R_id0 := (hraw_cpl.2.2.1 R_id0).symm
    rw [hu_mr]
    by_cases h0 : margRight γRaw R_id0 = 0
    · have hg0 : γRaw (f0, R_id0) = 0 := by
        have hs : ∑ R', γRaw (R', R_id0) = margRight γRaw R_id0 := rfl
        rw [h0] at hs
        exact le_antisymm (le_trans (Finset.single_le_sum (fun R' _ => hraw_cpl.1.1 _)
          (Finset.mem_univ f0)) hs.le) (hraw_cpl.1.1 _)
      simp [h0, hg0]
    · simp only [condRightDist, h0, ↓reduceIte]
      rw [mul_div_cancel₀ _ h0]
  -- Apply `qRole_lift_eq61_ensemble` to `pJ`!
  have hq61_J := qRole_lift_eq61_ensemble T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost hs_eq
    (fun fy => fy.2) (fun fy => S_mask (fy.1 (eRF fy.2).1)) γ_1role hγ1_prob hγ1_left
    pJ hpJ projJ hmarg_J
  dsimp only at hq61_J
  have hprobe_J_ge : ∀ α : κ_J, ∀ i : Fin b.1,
      let R_tr : Fin P.q → Word (Fin 4 → Fin P.q) b.1 :=
        fun r => (α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)
      let Sbar_i := (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask (R_tr r) i then (1 : ℝ) else 0)
      (if hi : i ∈ A_set then
        (if ∀ r, S_mask (R_tr r) i = true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0)
        else 0) -
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
      else -(2 * (P.B : ℝ)) * (if Sbar_i = 1 then (1 : ℝ) else 0)) ≤
      Sbar_i * (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
            (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
        permTestH0 P * min Sbar_i (1 - Sbar_i) := by
    intro α i R_tr Sbar_i
    have hcond_p := condRightDist_props hγ1_prob
    let p_α_i : Fin P.M0 → ℝ := fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
      ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x * (if x i = m then (1 : ℝ) else 0)
    have hp_α_i : IsProbDist p_α_i := by
      refine ⟨fun m => mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ =>
        Finset.sum_nonneg (fun x _ => mul_nonneg ((hcond_p.1 _).1 x) (by split_ifs <;>
            norm_num)))), ?_⟩
      dsimp [p_α_i]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hr1 : ∀ r, (∑ m : Fin P.M0, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projJ α r) x * (if x i = m then (1 : ℝ) else 0)) = 1 := by
        intro r; rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
        exact (hcond_p.1 _).2
      simp_rw [hr1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      exact one_div_mul_cancel hqR.ne'
    have hg_bnd := mainG_bounds T P hm hn hr hp_α_i
    have hCm := permTestCmain_bounds P
    have hRa_bnd := hD1_bnd.2.2.2.2
    have hg_sub_le : -(2 * (P.B : ℝ)) ≤ mainG T P p_α_i - permTestCmain P + permTestRa P := by
      linarith [hg_bnd.1, hCm.2.1, hRa_bnd.2.2.1]
    have hH0_gt : 2 * (P.B : ℝ) + 1 ≤ permTestH0 P / (P.q : ℝ) := by
      unfold permTestH0
      have hs0_ge : (2 ^ 14 * P.q * P.B : ℝ) ≤ (P.s0 : ℝ) := by
        exact_mod_cast (show 2 ^ 14 * P.q * P.B ≤ P.s0 from by unfold CompilerParams.s0; omega)
      rw [le_div_iff₀ hqR]
      have hB_nn : (0 : ℝ) ≤ (P.B : ℝ) := Nat.cast_nonneg _
      have hq32R : (32 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast hq32
      nlinarith
    have hS_bnd : 0 ≤ Sbar_i ∧ Sbar_i ≤ 1 := by
      have hnn : 0 ≤ ∑ r : Fin P.q, (if S_mask (R_tr r) i then (1 : ℝ) else 0) :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      have hle : ∑ r : Fin P.q, (if S_mask (R_tr r) i then (1 : ℝ) else 0) ≤ (P.q : ℝ) := by
        calc
          _ ≤ ∑ _r : Fin P.q, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
          _ = (P.q : ℝ) := by simp
      dsimp [Sbar_i]
      exact ⟨mul_nonneg (by positivity) hnn,
        by nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / (P.q : ℝ)),
          one_div_mul_cancel hqR.ne']⟩
    have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
    have hmin_nn : 0 ≤ permTestH0 P * min Sbar_i (1 - Sbar_i) :=
      mul_nonneg hH0_nn (le_min hS_bnd.1 (by linarith [hS_bnd.2]))
    have herr_nn : 0 ≤ 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
        condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun x _ =>
        mul_nonneg ((hcond_p.1 _).1 x) (by split_ifs <;> norm_num))))
    by_cases hi : i ∈ A_set
    · simp only [hi, ↓reduceDIte]
      by_cases hall_act : ∀ r, S_mask (R_tr r) i = true
      · have hS1 : Sbar_i = 1 := by
          dsimp [Sbar_i]; simp only [hall_act, ↓reduceIte, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hqR.ne'
        rw [hS1]; simp only [hall_act, ↓reduceIte, sub_self, min_zero, mul_zero, add_zero, one_mul]
        by_cases hJnz : J α.1 ≠ 0
        · simp only [hJnz, ↓reduceIte]
          let j : Fin n_len := eA.symm ⟨i, hi⟩
          let xs : Fin P.q → Fin P.M0 := fun r => (projJ α r).2 i
          have hxs_eq : xs = probeNoiseTuple P (fun r' => α.1 r' j)
              (fun ℓ r' => M.C (α.1 r') (α.2.1 r') j ℓ) (α.2.2 i).1 := by
            ext r; dsimp [xs, projJ]; simp [hi, hall_act, hJnz, j]
          have hpr := probeHeightQ_disjoint_err_lower T P hm hn hr (fun r' => α.1 r' j)
            (fun ℓ r' => M.C (α.1 r') (α.2.1 r') j ℓ)
            (fun s => hJ.2.2 α.1 hJnz j s)
          have hval := hpr.1 (α.2.2 i).1
          rw [← hxs_eq] at hval
          let qIdx : ℕ := P.M0 * P.M0 + tupleToNat P.M0 P.q xs
          have hM0_pos : 0 < P.M0 := by
            unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq _) P.T_tag_pos
          have hnat_eq : qIdx - P.M0 * P.M0 < P.M0 ^ P.q := by
            dsimp [qIdx]; rw [Nat.add_sub_cancel_left]; exact tupleToNat_lt hM0_pos P.q xs
          have hmain_ge : (probeHeightQ T P xs : ℝ) - 2 * (P.B : ℝ) * ∑ r : Fin P.q,
              ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
                (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) ≤ mainG T P p_α_i := by
            have haMain : ∃ r : Fin P.q, (mainG T P p_α_i ≤
                ∑ m : Fin P.M0, p_α_i m * (mainQuestionCostQ T P m.1 qIdx r.1 : ℝ)) := by
              have hq_pos : 0 < P.q := hq
              have := mainG_ge_q T P hm hn hr hp_α_i qIdx (by dsimp [qIdx]; omega)
              obtain ⟨r, hr_le⟩ := this
              exact ⟨r, hr_le⟩
            obtain ⟨aMain, haMain_le⟩ := haMain
            have hraw_eq : (fun r : Fin P.q => (xs r).1) = fun r =>
                (qIdx - P.M0 * P.M0) / P.M0 ^ r.1 % P.M0 := by
              have hsub : qIdx - P.M0 * P.M0 = tupleToNat P.M0 P.q xs := by dsimp [qIdx]; omega
              rw [hsub]; ext r; exact digitAt_tupleToNat hM0_pos P.q xs r
            have hcost_pt : mainQuestionCostQ T P (xs aMain).1 qIdx aMain.1 =
                (P.q : ℚ) * probeHeightQ T P xs := by
              unfold mainQuestionCostQ
              have hnlt : ¬ qIdx < P.M0 * P.M0 := by dsimp [qIdx]; omega
              simp only [hnlt, ↓reduceIte, hnat_eq, hval, aMain.2, ↓reduceDIte]
              have hxs_r : (fun r => (⟨(qIdx - P.M0 * P.M0) / P.M0 ^ r.1 % P.M0, by
                  exact Nat.mod_lt _ hM0_pos⟩ : Fin P.M0)) = xs := by
                ext r; exact (congrFun hraw_eq r).symm
              rw [hxs_r]
            have hterm_ge : p_α_i (xs aMain) *
                (mainQuestionCostQ T P (xs aMain).1 qIdx aMain.1 : ℝ) ≤
                ∑ m : Fin P.M0, p_α_i m * (mainQuestionCostQ T P m.1 qIdx aMain.1 : ℝ) :=
              Finset.single_le_sum (fun m _ => mul_nonneg (hp_α_i.1 m) (Rat.cast_nonneg.mpr
                ((mainQuestionCostQ_bounds_and_zero T P hm hn hr m.1 qIdx).1 aMain).1))
                (Finset.mem_univ (xs aMain))
            have hp_ge : (1 / (P.q : ℝ)) * ∑ x : Word P.M0 b.1,
                condRightDist γ_1role (projJ α aMain) x *
                  (if x i = xs aMain then (1 : ℝ) else 0) ≤ p_α_i (xs aMain) := by
              dsimp [p_α_i]
              exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun r _ => Finset.sum_nonneg
                (fun x _ => mul_nonneg ((hcond_p.1 _).1 x) (by split_ifs <;> norm_num)))
                (Finset.mem_univ aMain)) (by positivity)
            have hpr_pos := probeHeightQ_bounds T P hm hn hr xs
            have hpr0 : (0 : ℝ) < (probeHeightQ T P xs : ℝ) := Rat.cast_pos.mpr hpr_pos.1
            have hpr2B : (probeHeightQ T P xs : ℝ) < 2 * (P.B : ℝ) := by exact_mod_cast hpr_pos.2
            have hq_cancel : ((1 / (P.q : ℝ)) * ∑ x : Word P.M0 b.1,
                condRightDist γ_1role (projJ α aMain) x *
                  (if x i = xs aMain then (1 : ℝ) else 0)) *
                ((P.q : ℝ) * (probeHeightQ T P xs : ℝ)) =
                (probeHeightQ T P xs : ℝ) * ∑ x : Word P.M0 b.1,
                  condRightDist γ_1role (projJ α aMain) x *
                    (if x i = xs aMain then (1 : ℝ) else 0) := by
              field [hqR.ne']
            have hsum_eq1 : (∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α aMain) x *
                (if x i = xs aMain then (1 : ℝ) else 0)) =
                1 - ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α aMain) x *
                  (if x i ≠ xs aMain then (1 : ℝ) else 0) := by
              have hpt : ∀ x, condRightDist γ_1role (projJ α aMain) x *
                  (if x i = xs aMain then (1 : ℝ) else 0) =
                  condRightDist γ_1role (projJ α aMain) x -
                  condRightDist γ_1role (projJ α aMain) x *
                    (if x i ≠ xs aMain then (1 : ℝ) else 0) := fun x => by
                by_cases h : x i = xs aMain <;> simp [h]
              rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, (hcond_p.1 _).2]
            have herr_r_le : ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α aMain) x *
                (if x i ≠ (projJ α aMain).2 i then (1 : ℝ) else 0) ≤
                ∑ r : Fin P.q, ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
                  (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) :=
              Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun x _ => mul_nonneg
                ((hcond_p.1 _).1 x) (by split_ifs <;> norm_num))) (Finset.mem_univ aMain)
            have hxs_a : xs aMain = (projJ α aMain).2 i := rfl
            rw [hcost_pt] at hterm_ge; push_cast at hterm_ge
            have hmul_cost := mul_le_mul_of_nonneg_right hp_ge (by positivity :
              0 ≤ (P.q : ℝ) * (probeHeightQ T P xs : ℝ))
            rw [hq_cancel, hsum_eq1, ← hxs_a] at hmul_cost
            nlinarith [herr_r_le, hpr0, hpr2B]
          have hCm_eq : permTestCmain P - permTestRa P = (P.B : ℝ) + permTestDs P := by
            unfold permTestRa permTestCmain; ring
          linarith
        · simp only [hJnz, not_not, ↓reduceIte]; linarith [hg_sub_le, herr_nn]
      · simp only [hall_act, ↓reduceIte]
        by_cases hnone : ∀ r, S_mask (R_tr r) i = false
        · have hS0 : Sbar_i = 0 := by
            dsimp [Sbar_i]
            have h0 : ∑ r : Fin P.q, (if S_mask (R_tr r) i then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero (fun r _ => by simp [hnone r])
            rw [h0, mul_zero]
          rw [hS0, zero_sub, zero_mul, zero_add]
          exact le_trans (neg_nonpos.mpr herr_nn) (by rw [← hS0]; exact hmin_nn)
        · have hex_t : ∃ r, S_mask (R_tr r) i = true := by
            by_contra hall; apply hnone; intro r; by_cases ht : S_mask (R_tr r) i = true
            · exact (hall ⟨r, ht⟩).elim
            · exact Bool.eq_false_iff.mpr ht
          have hex_f : ∃ r, S_mask (R_tr r) i = false := by
            by_contra hall; apply hall_act; intro r; by_contra hf
            exact hall ⟨r, Bool.eq_false_iff.mpr hf⟩
          obtain ⟨rt', hrt'⟩ := hex_t; obtain ⟨rf', hrf'⟩ := hex_f
          have hmix_1 : 1 / (P.q : ℝ) ≤ Sbar_i ∧ Sbar_i ≤ 1 - 1 / (P.q : ℝ) := by
            have hge1 : (1 : ℝ) ≤ ∑ r : Fin P.q, if S_mask (R_tr r) i then (1 : ℝ) else 0 :=
              (show (1 : ℝ) = if S_mask (R_tr rt') i then 1 else 0 by simp [hrt']) ▸
                Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ rt')
            have hle_qm1 : (∑ r : Fin P.q, if S_mask (R_tr r) i then (1 : ℝ) else 0) ≤
                (P.q : ℝ) - 1 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rf')]
              have hf0 : (if S_mask (R_tr rf') i then (1 : ℝ) else 0) = 0 := by simp [hrf']
              have hrest : ∑ r ∈ Finset.univ.erase rf',
                  (if S_mask (R_tr r) i then (1 : ℝ) else 0) ≤ (P.q : ℝ) - 1 := by
                calc
                  _ ≤ ∑ _r ∈ Finset.univ.erase rf', (1 : ℝ) :=
                    Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
                  _ = ((P.q - 1 : ℕ) : ℝ) := by
                    simp [Finset.card_erase_of_mem (Finset.mem_univ rf')]
                  _ = (P.q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
              linarith
            dsimp [Sbar_i]; constructor
            · rw [one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hge1 (by positivity)
            · have hqinv : (1 / (P.q : ℝ)) * ((P.q : ℝ) - 1) = 1 - 1 / (P.q : ℝ) := by
                field_simp [hqR.ne']
              linarith [mul_le_mul_of_nonneg_left hle_qm1 (by positivity : 0 ≤ 1 / (P.q : ℝ))]
          have hmin_ge : 1 / (P.q : ℝ) ≤ min Sbar_i (1 - Sbar_i) :=
            le_min hmix_1.1 (by linarith [hmix_1.2])
          have hprod_ge : 2 * (P.B : ℝ) + 1 ≤ permTestH0 P * min Sbar_i (1 - Sbar_i) :=
            le_trans hH0_gt ((by ring : permTestH0 P * (1 / (P.q : ℝ)) = permTestH0 P / (P.q : ℝ)) ▸
              mul_le_mul_of_nonneg_left hmin_ge hH0_nn)
          have hterm1 : -(2 * (P.B : ℝ)) ≤ Sbar_i * (mainG T P p_α_i - permTestCmain P +
              permTestRa P) :=
            le_trans (by nlinarith [show (0 : ℝ) ≤ (P.B : ℝ) from Nat.cast_nonneg _])
              (mul_le_mul_of_nonneg_left hg_sub_le hS_bnd.1)
          linarith
    · simp only [hi, ↓reduceDIte]
      by_cases hS1 : Sbar_i = 1
      · simp only [hS1, ↓reduceIte, mul_one, one_mul, sub_self, min_zero, mul_zero, add_zero]
        exact hg_sub_le
      · simp only [hS1, ↓reduceIte, mul_zero]
        have hterm1 : -(2 * (P.B : ℝ)) * Sbar_i ≤
            Sbar_i * (mainG T P p_α_i - permTestCmain P + permTestRa P) :=
          le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hg_sub_le hS_bnd.1)
        by_cases hS0 : Sbar_i = 0
        · simp [hS0]
        · have hne0 : 0 < Sbar_i := lt_of_le_of_ne hS_bnd.1 (Ne.symm hS0)
          have hlt1 : Sbar_i < 1 := lt_of_le_of_ne hS_bnd.2 hS1
          have hge1 : 1 / (P.q : ℝ) ≤ Sbar_i := by
            by_contra hlt
            have h0 : ∀ r : Fin P.q, S_mask (R_tr r) i = false := fun r => by
              by_contra ht
              have h1 : S_mask (R_tr r) i = true := bool_eq_true_of_ne_false ht
              have hs1 : (1 : ℝ) ≤ ∑ r', if S_mask (R_tr r') i then (1 : ℝ) else 0 :=
                (show (1 : ℝ) = if S_mask (R_tr r) i then 1 else 0 by simp [h1]) ▸
                  Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r)
              have hle' : 1 / (P.q : ℝ) ≤ Sbar_i := by
                dsimp [Sbar_i]
                nlinarith [mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 1 / (P.q : ℝ))]
              exact hlt hle'
            have : Sbar_i = 0 := by
              dsimp [Sbar_i]
              simp only [Finset.sum_eq_zero (fun r _ => by simp [h0 r]), mul_zero]
            exact hS0 this
          have hle1 : Sbar_i ≤ 1 - 1 / (P.q : ℝ) := by
            by_contra hgt
            have h1 : ∀ r : Fin P.q, S_mask (R_tr r) i = true := fun r => by
              by_contra hf
              have h0 : S_mask (R_tr r) i = false := Bool.eq_false_iff.mpr hf
              have hle_qm1 : (∑ r', if S_mask (R_tr r') i then (1 : ℝ) else 0) ≤ (P.q : ℝ) - 1 := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
                have hf0 : (if S_mask (R_tr r) i then (1 : ℝ) else 0) = 0 := by simp [h0]
                have hrest : ∑ r' ∈ Finset.univ.erase r,
                    (if S_mask (R_tr r') i then (1 : ℝ) else 0) ≤ (P.q : ℝ) - 1 := by
                  calc
                    _ ≤ ∑ _r' ∈ Finset.univ.erase r, (1 : ℝ) :=
                      Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
                    _ = ((P.q - 1 : ℕ) : ℝ) := by
                      simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
                    _ = (P.q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
                linarith
              have hqinv : (1 / (P.q : ℝ)) * ((P.q : ℝ) - 1) = 1 - 1 / (P.q : ℝ) := by
                field_simp [hqR.ne']
              have hle' : Sbar_i ≤ 1 - 1 / (P.q : ℝ) := by
                dsimp [Sbar_i]
                linarith [mul_le_mul_of_nonneg_left hle_qm1 (by positivity : 0 ≤ 1 / (P.q : ℝ))]
              exact hgt hle'
            have : Sbar_i = 1 := by
              dsimp [Sbar_i]; simp only [h1, ↓reduceIte, Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hqR.ne'
            exact hS1 this
          have hmin_ge : 1 / (P.q : ℝ) ≤ min Sbar_i (1 - Sbar_i) := le_min hge1 (by linarith)
          have hprod_ge : 2 * (P.B : ℝ) + 1 ≤ permTestH0 P * min Sbar_i (1 - Sbar_i) :=
            le_trans hH0_gt ((by ring : permTestH0 P * (1 / (P.q : ℝ)) = permTestH0 P / (P.q : ℝ)) ▸
              mul_le_mul_of_nonneg_left hmin_ge hH0_nn)
          have hneg : -(2 * (P.B : ℝ)) ≤ -(2 * (P.B : ℝ)) * Sbar_i := by
            nlinarith [show (0 : ℝ) ≤ (P.B : ℝ) from Nat.cast_nonneg _]
          linarith
  -- Sum `hprobe_J_ge` over `α, i` and combine with `hq61_J`
  have hJ_sum_le := Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => hprobe_J_ge α i)) (hpJ.1 α))
  -- Evaluate `pJ` marginals for S_mask sum, err_J, and inactive mask error
  have hSbar_J_sum : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
      (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
        (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0)) =
      ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
        (if S_mask R i then (1 : ℝ) else 0) := by
    have h1 : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0)) =
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ α : κ_J, pJ α * ∑ i : Fin b.1,
          (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      simp_rw [← Finset.mul_sum]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hrew : ∀ i, S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i =
          S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i := fun i => by
        have hR : (eRF (projJ α r).2).1 = splice (α.1 r) (α.2.1 r).2 := by
          ext i' s'; dsimp [projJ]; split_ifs with hcond
          · have := mainRaw_mainIdxEncode P (α.1 r (eA.symm ⟨i', hcond.1.1⟩))
              (fun ℓ => applyDisjointErr _ ((α.2.2 i').1.1 ℓ) r) ((α.2.2 i').1.2 r) s'
            dsimp [probeNoiseTuple] at this ⊢; rw [this]; dsimp [splice]; simp [hcond.1.1]
          · exact mainRaw_mainIdxEncode P _ _ _ s'
        rw [hR]; rfl
      simp_rw [hrew]; ring
    have hrole : ∀ r : Fin P.q, (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
        (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0)) =
        ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
          (if S_mask R i then (1 : ℝ) else 0) := by
      intro r
      have hm_y : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
          (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0)) =
          ∑ y : Ω1, margRight γ_1role y * ∑ i : Fin b.1,
            (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := by
        have hpt : ∀ α : κ_J, pJ α * ∑ i : Fin b.1,
            (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0) =
            ∑ y : Ω1, (if projJ α r = y then pJ α else 0) * ∑ i : Fin b.1,
              (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := fun α => by
          rw [Finset.sum_eq_single (projJ α r)]
          · simp
          · intro y _ hy; simp [hy.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmarg_J r y])
      rw [hm_y]
      have hswap : (∑ y : Ω1, margRight γ_1role y * ∑ i : Fin b.1,
          (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0)) =
          ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy * ∑ i : Fin b.1,
            (if S_mask (xy.2.1 (eRF xy.2.2).1) i then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul]; rfl)
      rw [hswap, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
      have hu_eq_mr : uRaw = margRight γRaw := by ext R_id; exact (hraw_cpl.2.2.1 R_id).symm
      rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
      have hstep1 : ∀ R_id, (∑ y_fib_id, ∑ f : SeedRaw, ∑ R_tr, ∑ y_fib_tr,
          γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
            ∑ i : Fin b.1, (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
          ∑ R_tr, γRaw (R_tr, R_id) * ∑ i : Fin b.1, (if S_mask R_tr i then (1 : ℝ) else 0) := by
        intro R_id; rw [Finset.sum_comm]
        have hf_step : ∀ f : SeedRaw, (∑ y_fib_id, ∑ R_tr, ∑ y_fib_tr,
            γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
              ∑ i : Fin b.1, (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
            pSeedRaw f * uRaw R_id * ∑ i : Fin b.1, (if S_mask (f R_id) i then (1 : ℝ) else 0) := by
          intro f; rw [Finset.sum_comm]
          have hR_s : ∑ R_tr, ∑ y_fib_id, ∑ y_fib_tr,
              γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
              uRaw R_id * pSeedRaw f := by
            rw [Finset.sum_eq_single (f R_id)]
            · have hpt : ∀ y_fib_id, ∑ y_fib_tr,
                  γ_1role (eRF.symm (f R_id, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
                  uRaw R_id * pSeedRaw f * pIdealFib (f R_id) y_fib_id := fun y_fib_id => by
                have h2 : ∀ y_fib_tr, γ_1role (eRF.symm (f R_id, y_fib_tr),
                    (f, eRF.symm (R_id, y_fib_id))) =
                    uRaw R_id * pSeedRaw f * γFib (f R_id) (y_fib_tr,
                        y_fib_id) := fun y_fib_tr => by
                  dsimp [γ_1role]; simp
                simp_rw [h2, ← Finset.mul_sum]; congr 1
                exact congrFun (hfib_cpl.1 (f R_id)).2.2.2 y_fib_id
              simp_rw [hpt, ← Finset.mul_sum, (hfib_cpl.1 (f R_id)).2.1.2, mul_one]
            · intro R_tr _ hne; refine Finset.sum_eq_zero (fun _ _ =>
                Finset.sum_eq_zero (fun _ _ => by dsimp [γ_1role]; simp [hne]))
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          simp_rw [← Finset.sum_mul]; rw [hR_s]; ring
        rw [Finset.sum_congr rfl (fun f _ => hf_step f)]
        have hgrp : (∑ f : SeedRaw, pSeedRaw f * uRaw R_id *
            ∑ i : Fin b.1, (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
            ∑ R_tr, (∑ f : SeedRaw, if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
              ∑ i : Fin b.1, (if S_mask R_tr i then (1 : ℝ) else 0) := by
          have hpt : ∀ f, pSeedRaw f * uRaw R_id *
              ∑ i, (if S_mask (f R_id) i then (1 : ℝ) else 0) =
              ∑ R_tr, (if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
                ∑ i, (if S_mask R_tr i then (1 : ℝ) else 0) := fun f => by
            rw [Finset.sum_eq_single (f R_id)]
            · simp
            · intro R_tr _ hne; simp [hne.symm]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          rw [Finset.sum_congr rfl (fun f _ => hpt f), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun R_tr _ => by simp_rw [← Finset.sum_mul])
        rw [hgrp]; refine Finset.sum_congr rfl (fun R_tr _ => ?_)
        rw [prod_pi_eval_marginal _ _ (fun R' => hcondRaw.1 R') R_id R_tr, mul_comm _ (uRaw _),
          hu_eq_mr]
        by_cases hu0 : margRight γRaw R_id = 0
        · have h0 : γRaw (R_tr, R_id) = 0 := by
            have hs : ∑ R', γRaw (R', R_id) = margRight γRaw R_id := rfl
            rw [hu0] at hs
            exact le_antisymm (le_trans (Finset.single_le_sum (fun R' _ => hraw_cpl.1.1 _)
              (Finset.mem_univ R_tr)) hs.le) (hraw_cpl.1.1 _)
          rw [hu0, zero_mul, h0, zero_mul]
        · simp only [condRightDist, hu0, ↓reduceIte]; rw [mul_div_cancel₀ _ hu0]
      simp_rw [hstep1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun R_tr _ => by
        rw [← Finset.sum_mul]; congr 1; exact congrFun hraw_cpl.2.1 R_tr)
    rw [h1]; simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hqR.ne', one_mul]
  have herr_J_sum : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
      if i ∈ A_set then 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
        condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
      else 0) ≤ 2 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * ((P.lSig : ℝ) + 8) * u) := by
    have hle1 : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
        if i ∈ A_set then 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
        else 0) ≤
        ∑ α : κ_J, pJ α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) :=
      Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => Finset.sum_nonneg
            (fun x _ => mul_nonneg ((condRightDist_props hγ1_prob).1 _).1 x
              (by split_ifs <;> norm_num)))))) (hpJ.1 α))
    have heq : (∑ α : κ_J, pJ α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
        ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
          (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)) =
        2 * (P.B : ℝ) * (P.q : ℝ) * ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
          ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) := by
      have hs1 : (∑ α : κ_J, pJ α * ∑ i : Fin b.1, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
          ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
            (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)) =
          2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ α : κ_J, pJ α * ∑ i : Fin b.1,
            ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
              (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun α _ => ?_)
        simp_rw [← Finset.mul_sum]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring))
      have hrole : ∀ r : Fin P.q, (∑ α : κ_J, pJ α * ∑ i : Fin b.1, ∑ x : Word P.M0 b.1,
          condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)) =
          ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
            ∑ i : Fin b.1, (if xy.1 i ≠ xy.2.2 i then (1 : ℝ) else 0) := by
        intro r
        have hm : (∑ α : κ_J, pJ α * ∑ i : Fin b.1, ∑ x, condRightDist γ_1role (projJ α r) x *
            (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)) =
            ∑ y : Ω1, margRight γ_1role y * ∑ x, condRightDist γ_1role y x *
              ∑ i, (if x i ≠ y.2 i then (1 : ℝ) else 0) := by
          have hpt : ∀ α, pJ α * ∑ i, ∑ x, condRightDist γ_1role (projJ α r) x *
              (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0) =
              ∑ y : Ω1, (if projJ α r = y then pJ α else 0) * ∑ x, condRightDist γ_1role y x *
                ∑ i, (if x i ≠ y.2 i then (1 : ℝ) else 0) := fun α => by
            rw [Finset.sum_eq_single (projJ α r)]
            · simp only [↓reduceIte]; congr 1; exact Finset.sum_comm
            · intro y _ hy; simp [hy.symm]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmarg_J r y])
        rw [hm, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hy : margRight γ_1role y = 0
        · have h0 : γ_1role (x, y) = 0 := by
            have hs : ∑ x', γ_1role (x', y) = margRight γ_1role y := rfl
            rw [hy] at hs
            exact le_antisymm (le_trans (Finset.single_le_sum (fun x' _ => hγ1_prob.1 (x', y))
              (Finset.mem_univ x)) hs.le) (hγ1_prob.1 (x, y))
          rw [hy, zero_mul, h0, zero_mul]
        · simp only [condRightDist, hy, ↓reduceIte]; rw [← mul_assoc, mul_div_cancel₀ _ hy]
      rw [hs1]; simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    exact le_trans hle1 (heq ▸ mul_le_mul_of_nonneg_left hγ1_edits (by positivity))
  have hprobe_J_upper : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
      if i ∈ A_set then
        (if ∀ r, S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i = true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0)
        else 0)
      else 0) ≤ (b.1 : ℝ) * (permTestE0 P : ℝ) * u +
        2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) := by
    have hE0_le : 1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
        4 * (2 * (P.B : ℝ) + permTestH0 P) + 2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8) ≤
        (permTestE0 P : ℝ) := by
      unfold permTestE0 permTestH0
      have hdm := Nat.div_add_mod P.s0 8
      have hml := Nat.mod_lt P.s0 (by norm_num : 0 < 8)
      have hs0_le : (P.s0 : ℝ) ≤ 8 * ((P.s0 / 8 : ℕ) : ℝ) + 8 := by
        exact_mod_cast (by omega : P.s0 ≤ 8 * (P.s0 / 8) + 8)
      have hB1 : (1 : ℝ) ≤ (P.B : ℝ) := by
        exact_mod_cast (show 1 ≤ P.B from by unfold CompilerParams.B; omega)
      have hq32R : (32 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast hq32
      have hBq : (4 : ℝ) ≤ 2 * (P.B : ℝ) * (P.q : ℝ) := by nlinarith
      push_cast; nlinarith
    have hH_px : shannonEntropy px =
        shannonEntropy pRaw + ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R *
            shannonEntropy (pFib R) := by
      have h1 : shannonEntropy (fun Ry => px (eRF.symm Ry)) = shannonEntropy px :=
        shannonEntropy_equiv_invariant eRF.symm px
      rw [← h1, entropy_chain_rule hpx_rf]
      congr 1; refine Finset.sum_congr rfl (fun R _ => ?_)
      by_cases hR : pRaw R = 0
      · simp [hR]
      · simp [pFib, hR]
    have hSbar_rew' : ∀ α : κ_J, ∀ i : Fin b.1,
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0) =
        (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0) :=
      fun α i => by
        congr 1; refine Finset.sum_congr rfl (fun r _ => ?_)
        have hR : (eRF (projJ α r).2).1 = splice (α.1 r) (α.2.1 r).2 := by
          ext i' s'; dsimp [projJ]; split_ifs with hcond
          · have := mainRaw_mainIdxEncode P (α.1 r (eA.symm ⟨i', hcond.1.1⟩))
              (fun ℓ => applyDisjointErr _ ((α.2.2 i').1.1 ℓ) r) ((α.2.2 i').1.2 r) s'
            dsimp [probeNoiseTuple] at this ⊢; rw [this]; dsimp [splice]; simp [hcond.1.1]
          · exact mainRaw_mainIdxEncode P _ _ _ s'
        rw [hR]; rfl
    have hRHS_split : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
        (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0)) *
          (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
              (if x i = m then (1 : ℝ) else 0)) - permTestCmain P + permTestRa P) +
         permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0))
          (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0)))) =
        (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
          (((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0)) *
            (mainG T P (fun m => (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              ∑ x : Word P.M0 b.1, condRightDist γ_1role (projJ α r) x *
                (if x i = m then (1 : ℝ) else 0)) - permTestCmain P) +
           permTestH0 P * min ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0))
            (1 - (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0)))) +
        permTestRa P * ∑ R : Word (Fin 4 → Fin P.q) b.1, pRaw R * ∑ i : Fin b.1,
          (if S_mask R i then (1 : ℝ) else 0) := by
      rw [← hSbar_J_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hSbar_rew' α i]; ring
    have hAc_bound : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
        if i ∈ A_set then (0 : ℝ) else
          2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0) = 1
          then (1 : ℝ) else 0)) ≤
        2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) := by
      have h1 : ∀ α i, (if i ∈ A_set then (0 : ℝ) else
          2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0) = 1
          then (1 : ℝ) else 0)) ≤
          if i ∈ A_set then 0 else 2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0)) := by
        intro α i; split_ifs with hi hs
        · exact le_rfl
        · rw [hs]; exact mul_le_mul_of_nonneg_left le_rfl (by positivity)
        · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
      have hsum_le : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
          if i ∈ A_set then (0 : ℝ) else
            2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0) = 1
            then (1 : ℝ) else 0)) ≤
          2 * (P.B : ℝ) * ∑ i ∈ Finset.univ \ A_set, ∑ α : κ_J, pJ α *
            ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0)) := by
        have hstep1 := Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun i _ => h1 α i)) (hpJ.1 α))
        have hrhs_rew : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
            if i ∈ A_set then (0 : ℝ) else 2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0))) =
            2 * (P.B : ℝ) * ∑ i ∈ Finset.univ \ A_set, ∑ α : κ_J, pJ α *
              ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum, Finset.sum_comm]
          have hfilter : ∀ α : κ_J, (∑ i : Fin b.1, if i ∈ A_set then (0 : ℝ) else
              2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0))) =
              ∑ i ∈ Finset.univ \ A_set, 2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0)) := by
            intro α; rw [← Finset.sum_sdiff (Finset.subset_univ A_set)]
            have h0 : ∑ i ∈ A_set, (if i ∈ A_set then (0 : ℝ) else _) = 0 :=
              Finset.sum_eq_zero (fun i hi => by simp [hi])
            have hs : ∑ i ∈ Finset.univ \ A_set, (if i ∈ A_set then (0 : ℝ) else
                2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                  (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0))) =
                ∑ i ∈ Finset.univ \ A_set, 2 * (P.B : ℝ) * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
                  (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0)) :=
              Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_sdiff.mp hi).2])
            rw [hs, h0, add_zero]
          simp_rw [hfilter, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun α _ => by ring))
        exact le_trans hstep1 (le_of_eq hrhs_rew)
      have hmask_i : ∀ i : Fin b.1, (∑ α : κ_J, pJ α * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0))) =
          p_mask i := by
        intro i
        have h1 : (∑ α : κ_J, pJ α * ((1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0))) =
            (1 / (P.q : ℝ)) * ∑ r : Fin P.q, ∑ α : κ_J, pJ α *
              (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
          have hrew : S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i =
              S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i := by
            have hR : (eRF (projJ α r).2).1 = splice (α.1 r) (α.2.1 r).2 := by
              ext i' s'; dsimp [projJ]; split_ifs with hcond
              · have := mainRaw_mainIdxEncode P (α.1 r (eA.symm ⟨i', hcond.1.1⟩))
                  (fun ℓ => applyDisjointErr _ ((α.2.2 i').1.1 ℓ) r) ((α.2.2 i').1.2 r) s'
                dsimp [probeNoiseTuple] at this ⊢; rw [this]; dsimp [splice]; simp [hcond.1.1]
              · exact mainRaw_mainIdxEncode P _ _ _ s'
            rw [hR]; rfl
          rw [hrew]; ring
        have hrole_i : ∀ r : Fin P.q, (∑ α : κ_J, pJ α *
            (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0)) =
                p_mask i := by
          intro r
          have hm : (∑ α : κ_J, pJ α *
              (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0)) =
              ∑ y : Ω1, margRight γ_1role y *
                (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := by
            have hpt : ∀ α, pJ α *
                (if S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i then (1 : ℝ) else 0) =
                ∑ y : Ω1, (if projJ α r = y then pJ α else 0) *
                  (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := fun α => by
              rw [Finset.sum_eq_single (projJ α r)]
              · simp
              · intro y _ hy; simp [hy.symm]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmarg_J r y])
          rw [hm]
          have hswap : (∑ y : Ω1, margRight γ_1role y *
              (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0)) =
              ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
                (if S_mask (xy.2.1 (eRF xy.2.2).1) i then (1 : ℝ) else 0) := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul]; rfl)
          rw [hswap, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
          have hu_eq_mr : uRaw = margRight γRaw := by ext R_id; exact (hraw_cpl.2.2.1 R_id).symm
          rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
          simp_rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
          have hstep1 : ∀ R_id, (∑ y_fib_id, ∑ f : SeedRaw, ∑ R_tr, ∑ y_fib_tr,
              γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
                (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
              ∑ R_tr, γRaw (R_tr, R_id) * (if S_mask R_tr i then (1 : ℝ) else 0) := by
            intro R_id; rw [Finset.sum_comm]
            have hf_step : ∀ f : SeedRaw, (∑ y_fib_id, ∑ R_tr, ∑ y_fib_tr,
                γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
                  (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
                pSeedRaw f * uRaw R_id * (if S_mask (f R_id) i then (1 : ℝ) else 0) := by
              intro f; rw [Finset.sum_comm]
              have hR_s : ∑ R_tr, ∑ y_fib_id, ∑ y_fib_tr,
                  γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
                  uRaw R_id * pSeedRaw f := by
                rw [Finset.sum_eq_single (f R_id)]
                · have hpt : ∀ y_fib_id, ∑ y_fib_tr,
                      γ_1role (eRF.symm (f R_id, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
                      uRaw R_id * pSeedRaw f * pIdealFib (f R_id) y_fib_id := fun y_fib_id => by
                    have h2 : ∀ y_fib_tr, γ_1role (eRF.symm (f R_id, y_fib_tr),
                        (f, eRF.symm (R_id, y_fib_id))) =
                        uRaw R_id * pSeedRaw f * γFib (f R_id) (y_fib_tr, y_fib_id) :=
                      fun y_fib_tr => by dsimp [γ_1role]; simp
                    simp_rw [h2, ← Finset.mul_sum]; congr 1
                    exact congrFun (hfib_cpl.1 (f R_id)).2.2.2 y_fib_id
                  simp_rw [hpt, ← Finset.mul_sum, (hfib_cpl.1 (f R_id)).2.1.2, mul_one]
                · intro R_tr _ hne; refine Finset.sum_eq_zero (fun _ _ =>
                    Finset.sum_eq_zero (fun _ _ => by dsimp [γ_1role]; simp [hne]))
                · intro hk; exact (hk (Finset.mem_univ _)).elim
              simp_rw [← Finset.sum_mul]; rw [hR_s]; ring
            rw [Finset.sum_congr rfl (fun f _ => hf_step f)]
            have hgrp : (∑ f : SeedRaw, pSeedRaw f * uRaw R_id *
                (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
                ∑ R_tr, (∑ f : SeedRaw, if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
                  (if S_mask R_tr i then (1 : ℝ) else 0) := by
              have hpt : ∀ f, pSeedRaw f * uRaw R_id *
                  (if S_mask (f R_id) i then (1 : ℝ) else 0) =
                  ∑ R_tr, (if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
                    (if S_mask R_tr i then (1 : ℝ) else 0) := fun f => by
                rw [Finset.sum_eq_single (f R_id)]
                · simp
                · intro R_tr _ hne; simp [hne.symm]
                · intro hk; exact (hk (Finset.mem_univ _)).elim
              rw [Finset.sum_congr rfl (fun f _ => hpt f), Finset.sum_comm]
              refine Finset.sum_congr rfl (fun R_tr _ => by simp_rw [← Finset.sum_mul])
            rw [hgrp]; refine Finset.sum_congr rfl (fun R_tr _ => ?_)
            rw [prod_pi_eval_marginal _ _ (fun R' => hcondRaw.1 R') R_id R_tr, mul_comm _ (uRaw _),
              hu_eq_mr]
            by_cases hu0 : margRight γRaw R_id = 0
            · have h0 : γRaw (R_tr, R_id) = 0 := by
                have hs : ∑ R', γRaw (R', R_id) = margRight γRaw R_id := rfl
                rw [hu0] at hs
                exact le_antisymm (le_trans (Finset.single_le_sum (fun R' _ => hraw_cpl.1.1 _)
                  (Finset.mem_univ R_tr)) hs.le) (hraw_cpl.1.1 _)
              rw [hu0, zero_mul, h0, zero_mul]
            · simp only [condRightDist, hu0, ↓reduceIte]; rw [mul_div_cancel₀ _ hu0]
          simp_rw [hstep1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun R_tr _ => by
            rw [← Finset.sum_mul]; congr 1; exact congrFun hraw_cpl.2.1 R_tr)
        rw [h1]; simp_rw [hrole_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hqR.ne', one_mul]
      calc
        _ ≤ 2 * (P.B : ℝ) * ∑ i ∈ Finset.univ \ A_set, p_mask i := by
          refine le_trans hsum_le (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity))
          exact Finset.sum_congr rfl (fun i _ => hmask_i i)
        _ ≤ 2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left hAc_err (by positivity)
    have hLHS_decomp : (∑ α : κ_J, pJ α * ∑ i : Fin b.1,
        if hi : i ∈ A_set then
          (if ∀ r, S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i = true then
            (if J α.1 ≠ 0 then
              (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
            else 0)
          else 0) -
          2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
        else -(2 * (P.B : ℝ)) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
          (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0) = 1
          then (1 : ℝ) else 0)) =
        (∑ α : κ_J, pJ α * ∑ i : Fin b.1, if i ∈ A_set then
          (if ∀ r, S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i = true then
            (if J α.1 ≠ 0 then
              (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
            else 0)
          else 0) else 0) -
        (∑ α : κ_J, pJ α * ∑ i : Fin b.1, if i ∈ A_set then
          2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
          else 0) -
        (∑ α : κ_J, pJ α * ∑ i : Fin b.1, if i ∈ A_set then (0 : ℝ) else
          2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0) = 1
          then (1 : ℝ) else 0)) := by
      have hpt : ∀ α i, (if hi : i ∈ A_set then
          (if ∀ r, S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i = true then
            (if J α.1 ≠ 0 then
              (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
            else 0)
          else 0) -
          2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
            condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
          else -(2 * (P.B : ℝ)) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
            (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0) = 1
            then (1 : ℝ) else 0)) =
          (if i ∈ A_set then
            (if ∀ r, S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i = true then
              (if J α.1 ≠ 0 then
                (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
              else 0)
            else 0) else 0) -
          (if i ∈ A_set then
            2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ x : Word P.M0 b.1,
              condRightDist γ_1role (projJ α r) x * (if x i ≠ (projJ α r).2 i then (1 : ℝ) else 0)
            else 0) -
          (if i ∈ A_set then (0 : ℝ) else
            2 * (P.B : ℝ) * (if (1 / (P.q : ℝ)) * ∑ r : Fin P.q,
              (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0) = 1
            then (1 : ℝ) else 0)) := fun α i => by by_cases hi : i ∈ A_set <;> simp [hi]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    have hH0_nn : 0 ≤ permTestH0 P := by unfold permTestH0; positivity
    have h2BH0 : (2 * (P.B : ℝ) + permTestH0 P) *
        (∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy * ∑ i : Fin b.1,
          |permTestTheta P (pbuf xy.1 i) - (if S_mask (xy.2.1 (eRF xy.2.2).1) i then 1 else 0)|) ≤
        (2 * (P.B : ℝ) + permTestH0 P) * (4 * ((b.1 : ℝ) * u)) :=
      mul_le_mul_of_nonneg_left hγ1_mask (by positivity)
    have hE0_mul : (b.1 : ℝ) * (1 + (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) +
        4 * (2 * (P.B : ℝ) + permTestH0 P) +
        2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig : ℝ) + 8)) * u ≤
        (b.1 : ℝ) * (permTestE0 P : ℝ) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE0_le hb_pos.le) hu0.le
    have hfib_h := hfib_cpl.2.2
    linarith [hJ_sum_le, hLHS_decomp, hRHS_split, hq61_J, hH_px, hraw_nn, hfib_h, h2BH0,
      herr_J_sum, hAc_bound, hE0_mul, show (b.1 : ℝ) * s ≤ (b.1 : ℝ) * u from
        mul_le_mul_of_nonneg_left hsu1 hb_pos.le]
  -- Compare `probeEq44LHS T P n_len M J` with `hprobe_J_upper` + inactive failure penalty on
  -- `A_set`
  have hfail_A : (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, J Rq *
      ∑ sq : Fin P.q → M.Seed, (∏ r : Fin P.q, M.pSeed (sq r)) *
        ∑ i ∈ A_set, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
          (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = false then (1 : ℝ) else 0)) ≤
      4 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by
    have hswap1 : (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, J Rq *
        ∑ sq : Fin P.q → M.Seed, (∏ r : Fin P.q, M.pSeed (sq r)) *
          ∑ i ∈ A_set, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
            (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = false then (1 : ℝ) else 0)) =
        2 * (P.B : ℝ) * ∑ i ∈ A_set, ∑ r : Fin P.q,
          ∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, J Rq *
            ∑ sq : Fin P.q → M.Seed, (∏ r', M.pSeed (sq r')) *
              (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = false then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun Rq _ => ?_)
      rw [Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun sq _ => by ring)
    have hrole_i : ∀ (i : Fin b.1) (r : Fin P.q),
        (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, J Rq *
          ∑ sq : Fin P.q → M.Seed, (∏ r', M.pSeed (sq r')) *
            (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = false then (1 : ℝ) else 0)) =
        1 - p_mask i := by
      intro i r
      have h1 : ∀ Rq sq, (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i =
          false then (1 : ℝ) else 0) =
          1 - (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i then (1 : ℝ) else 0) := fun Rq sq =>
              by
        cases h : S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i <;> simp
      simp_rw [h1, mul_sub, mul_one, Finset.sum_sub_distrib,
        (prod_pi_isProbDist (fun _ => M.Seed) (fun _ => M.pSeed) (fun _ => M.hpSeed)).2,
        hJ.1.2]
      congr 1
      have hsum_eq1 : (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, J Rq *
          ∑ sq : Fin P.q → M.Seed, (∏ r', M.pSeed (sq r')) *
            (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i then (1 : ℝ) else 0)) =
          ∑ α : κ_J, pJ α * (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i
            then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun Rq _ => ?_)
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun sq _ => ?_)
        have hpi : ∑ pv : Fin b.1 → PosChoice, pJ ⟨Rq, sq, pv⟩ =
            J Rq * ∏ r', M.pSeed (sq r') := by
          dsimp [pJ]; simp_rw [← Finset.mul_sum]
          rw [(prod_pi_isProbDist _ (posProbJ Rq sq) (hposProbJ Rq sq)).2, mul_one]
        rw [← Finset.sum_mul, hpi]; ring
      rw [hsum_eq1]
      have hm_y : (∑ α : κ_J, pJ α *
          (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0)) =
          ∑ y : Ω1, margRight γ_1role y * (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := by
        have hrew : ∀ α : κ_J, S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i =
            S_mask ((projJ α r).1 (eRF (projJ α r).2).1) i := fun α => by
          have hR : (eRF (projJ α r).2).1 = splice (α.1 r) (α.2.1 r).2 := by
            ext i' s'; dsimp [projJ]; split_ifs with hcond
            · have := mainRaw_mainIdxEncode P (α.1 r (eA.symm ⟨i', hcond.1.1⟩))
                (fun ℓ => applyDisjointErr _ ((α.2.2 i').1.1 ℓ) r) ((α.2.2 i').1.2 r) s'
              dsimp [probeNoiseTuple] at this ⊢; rw [this]; dsimp [splice]; simp [hcond.1.1]
            · exact mainRaw_mainIdxEncode P _ _ _ s'
          rw [hR]; rfl
        have hpt : ∀ α : κ_J, pJ α *
            (if S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i then (1 : ℝ) else 0) =
            ∑ y : Ω1, (if projJ α r = y then pJ α else 0) *
              (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0) := fun α => by
          rw [Finset.sum_eq_single (projJ α r)]
          · simp [hrew α]
          · intro y _ hy; simp [hy.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun α _ => hpt α), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul, hmarg_J r y])
      rw [hm_y]
      have hswap : (∑ y : Ω1, margRight γ_1role y *
          (if S_mask (y.1 (eRF y.2).1) i then (1 : ℝ) else 0)) =
          ∑ xy : Word P.M0 b.1 × Ω1, γ_1role xy *
            (if S_mask (xy.2.1 (eRF xy.2.2).1) i then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => by rw [← Finset.sum_mul]; rfl)
      rw [hswap, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
      have hu_eq_mr : uRaw = margRight γRaw := by ext R_id; exact (hraw_cpl.2.2.1 R_id).symm
      rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
      have hstep1 : ∀ R_id, (∑ y_fib_id, ∑ f : SeedRaw, ∑ R_tr, ∑ y_fib_tr,
          γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
            (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
          ∑ R_tr, γRaw (R_tr, R_id) * (if S_mask R_tr i then (1 : ℝ) else 0) := by
        intro R_id; rw [Finset.sum_comm]
        have hf_step : ∀ f : SeedRaw, (∑ y_fib_id, ∑ R_tr, ∑ y_fib_tr,
            γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) *
              (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
            pSeedRaw f * uRaw R_id * (if S_mask (f R_id) i then (1 : ℝ) else 0) := by
          intro f; rw [Finset.sum_comm]
          have hR_s : ∑ R_tr, ∑ y_fib_id, ∑ y_fib_tr,
              γ_1role (eRF.symm (R_tr, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
              uRaw R_id * pSeedRaw f := by
            rw [Finset.sum_eq_single (f R_id)]
            · have hpt : ∀ y_fib_id, ∑ y_fib_tr,
                  γ_1role (eRF.symm (f R_id, y_fib_tr), (f, eRF.symm (R_id, y_fib_id))) =
                  uRaw R_id * pSeedRaw f * pIdealFib (f R_id) y_fib_id := fun y_fib_id => by
                have h2 : ∀ y_fib_tr, γ_1role (eRF.symm (f R_id, y_fib_tr),
                    (f, eRF.symm (R_id, y_fib_id))) =
                    uRaw R_id * pSeedRaw f * γFib (f R_id) (y_fib_tr,
                        y_fib_id) := fun y_fib_tr => by
                  dsimp [γ_1role]; simp
                simp_rw [h2, ← Finset.mul_sum]; congr 1
                exact congrFun (hfib_cpl.1 (f R_id)).2.2.2 y_fib_id
              simp_rw [hpt, ← Finset.mul_sum, (hfib_cpl.1 (f R_id)).2.1.2, mul_one]
            · intro R_tr _ hne; refine Finset.sum_eq_zero (fun _ _ =>
                Finset.sum_eq_zero (fun _ _ => by dsimp [γ_1role]; simp [hne]))
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          simp_rw [← Finset.sum_mul]; rw [hR_s]; ring
        rw [Finset.sum_congr rfl (fun f _ => hf_step f)]
        have hgrp : (∑ f : SeedRaw, pSeedRaw f * uRaw R_id *
            (if S_mask (f R_id) i then (1 : ℝ) else 0)) =
            ∑ R_tr, (∑ f : SeedRaw, if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
              (if S_mask R_tr i then (1 : ℝ) else 0) := by
          have hpt : ∀ f, pSeedRaw f * uRaw R_id * (if S_mask (f R_id) i then (1 : ℝ) else 0) =
              ∑ R_tr, (if f R_id = R_tr then pSeedRaw f else 0) * uRaw R_id *
                (if S_mask R_tr i then (1 : ℝ) else 0) := fun f => by
            rw [Finset.sum_eq_single (f R_id)]
            · simp
            · intro R_tr _ hne; simp [hne.symm]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          rw [Finset.sum_congr rfl (fun f _ => hpt f), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun R_tr _ => by simp_rw [← Finset.sum_mul])
        rw [hgrp]; refine Finset.sum_congr rfl (fun R_tr _ => ?_)
        rw [prod_pi_eval_marginal _ _ (fun R' => hcondRaw.1 R') R_id R_tr, mul_comm _ (uRaw _),
          hu_eq_mr]
        by_cases hu0 : margRight γRaw R_id = 0
        · have h0 : γRaw (R_tr, R_id) = 0 := by
            have hs : ∑ R', γRaw (R', R_id) = margRight γRaw R_id := rfl
            rw [hu0] at hs
            exact le_antisymm (le_trans (Finset.single_le_sum (fun R' _ => hraw_cpl.1.1 _)
              (Finset.mem_univ R_tr)) hs.le) (hraw_cpl.1.1 _)
          rw [hu0, zero_mul, h0, zero_mul]
        · simp only [condRightDist, hu0, ↓reduceIte]; rw [mul_div_cancel₀ _ hu0]
      simp_rw [hstep1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun R_tr _ => by
        rw [← Finset.sum_mul]; congr 1; exact congrFun hraw_cpl.2.1 R_tr)
    rw [hswap1]
    simp_rw [hrole_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    have hmul : 2 * (P.B : ℝ) * ((∑ i ∈ A_set, (1 - p_mask i)) * (P.q : ℝ)) ≤
        2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) * (P.q : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_err hqR.le) (by positivity)
    linarith
  have heq44_le : probeEq44LHS T P n_len M J ≤
      (∑ α : κ_J, pJ α * ∑ i : Fin b.1, if i ∈ A_set then
        (if ∀ r, S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i = true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) else 0) else 0) +
      (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, J Rq *
        ∑ sq : Fin P.q → M.Seed, (∏ r : Fin P.q, M.pSeed (sq r)) *
          ∑ i ∈ A_set, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
            (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = false then (1 : ℝ) else 0)) := by
    have hpt_j : ∀ Rq (hJnz : J Rq ≠ 0) sq (i : Fin b.1) (hi : i ∈ A_set),
        (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
            (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) η) : ℝ) -
            ((P.B : ℝ) + permTestDs P))) ≤
        (∑ pv : Fin b.1 → PosChoice, (∏ k : Fin b.1, posProbJ Rq sq k (pv k)) *
          if ∀ r, S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = true then
            (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
              ((P.B : ℝ) + permTestDs P)
          else 0) +
        2 * (P.B : ℝ) * ∑ r : Fin P.q,
          (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = false then (1 : ℝ) else 0) := by
      intro Rq hJnz sq i hi
      by_cases hall : ∀ r, S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = true
      · have h0 : ∑ r : Fin P.q,
            (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = false then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero (fun r _ => by simp [hall r])
        rw [h0, mul_zero, add_zero]
        have hsplit_pv : (∑ pv : Fin b.1 → PosChoice, (∏ k : Fin b.1, posProbJ Rq sq k (pv k)) *
            ((probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
              ((P.B : ℝ) + permTestDs P))) =
            ∑ pc0 : PosChoice, posProbJ Rq sq i pc0 *
              ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
                (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) pc0.1) : ℝ) -
                ((P.B : ℝ) + permTestDs P)) := by
          have hm := prod_pi_eval_marginal (fun _ => PosChoice) (posProbJ Rq sq)
            (hposProbJ Rq sq) i
          have hpt : ∀ pv, (∏ k : Fin b.1, posProbJ Rq sq k (pv k)) *
              ((probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
                ((P.B : ℝ) + permTestDs P)) =
              ∑ pc0 : PosChoice, (if pv i = pc0 then ∏ k, posProbJ Rq sq k (pv k) else 0) *
                ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
                  (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) pc0.1) : ℝ) -
                  ((P.B : ℝ) + permTestDs P)) := fun pv => by
            have hxs : (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) =
                probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
                  (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) (pv i).1 := by
              ext r; dsimp [projJ]; simp [hi, hall, hJnz]
            rw [hxs, Finset.sum_eq_single (pv i)]
            · simp
            · intro pc0 _ hne; simp [hne.symm]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          rw [Finset.sum_congr rfl (fun pv _ => hpt pv), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun pc0 _ => by rw [← Finset.sum_mul, hm pc0])
        simp_rw [hall, ↓reduceIte]
        rw [hsplit_pv, Fintype.sum_prod_type]
        refine le_of_eq (Finset.sum_congr rfl (fun η _ => ?_))
        dsimp [posProbJ]; simp only [hi, hall, hJnz, true_and, ne_eq, not_false_eq_true, ↓reduceIte]
        simp_rw [Finset.mul_sum, mul_assoc, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, mul_one]
      · have hex : ∃ r0, S_mask ((sq r0).1 (splice (Rq r0) (sq r0).2)) i = false := by
          by_contra hno; apply hall; intro r; by_contra hf
          exact hno ⟨r, Bool.eq_false_iff.mpr hf⟩
        obtain ⟨r0, hr0_f⟩ := hex
        have hge2B : 2 * (P.B : ℝ) ≤ 2 * (P.B : ℝ) * ∑ r : Fin P.q,
            (if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = false then (1 : ℝ) else 0) := by
          have h1 : (1 : ℝ) ≤ ∑ r : Fin P.q,
              if S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = false then (1 : ℝ) else 0 :=
            (show (1 : ℝ) = if S_mask ((sq r0).1 (splice (Rq r0) (sq r0).2)) i = false
              then 1 else 0 by simp [hr0_f]) ▸
              Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r0)
          nlinarith [show (0 : ℝ) ≤ 2 * (P.B : ℝ) from by positivity]
        have hprob_le : (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
              (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) η) : ℝ) -
              ((P.B : ℝ) + permTestDs P))) ≤ 2 * (P.B : ℝ) := by
          have hp_prob := (probeNoiseProb_props P (fun r => Rq r (eA.symm ⟨i, hi⟩))
            (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ)).1
          calc
            _ ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (2 * (P.B : ℝ)) := by
              refine Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left ?_ (hp_prob.1 η))
              have hpb := probeHeightQ_bounds T P hm hn hr
                (probeNoiseTuple P (fun r => Rq r (eA.symm ⟨i, hi⟩))
                  (fun ℓ r => M.C (Rq r) (sq r) (eA.symm ⟨i, hi⟩) ℓ) η)
              have h2B : (probeHeightQ T P _ : ℝ) < 2 * (P.B : ℝ) := by exact_mod_cast hpb.2
              have hB_nn : (0 : ℝ) ≤ (P.B : ℝ) := Nat.cast_nonneg _
              linarith [hD1_bnd.2.2.2.1.1]
            _ = 2 * (P.B : ℝ) := by rw [← Finset.sum_mul, hp_prob.2, one_mul]
        simp only [hall, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
        exact le_trans hprob_le hge2B
    have hrhs_rew : (∑ α : κ_J, pJ α * ∑ i : Fin b.1, if i ∈ A_set then
        (if ∀ r, S_mask ((α.2.1 r).1 (splice (α.1 r) (α.2.1 r).2)) i = true then
          (if J α.1 ≠ 0 then
            (probeHeightQ T P (fun r => (projJ α r).2 i) : ℝ) - ((P.B : ℝ) + permTestDs P)
          else 0) else 0) else 0) =
        ∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, J Rq *
          ∑ sq : Fin P.q → M.Seed, (∏ r : Fin P.q, M.pSeed (sq r)) *
            ∑ i ∈ A_set, ∑ pv : Fin b.1 → PosChoice, (∏ k, posProbJ Rq sq k (pv k)) *
              if ∀ r, S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = true then
                (if J Rq ≠ 0 then
                  (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
                    ((P.B : ℝ) + permTestDs P)
                else 0) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun Rq _ => ?_)
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun sq _ => ?_)
      dsimp [pJ]; simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      have h0 : ∀ pv, (∑ i : Fin b.1, if i ∈ A_set then _ else (0 : ℝ)) =
          ∑ i ∈ A_set, if ∀ r, S_mask ((sq r).1 (splice (Rq r) (sq r).2)) i = true then
            (if J Rq ≠ 0 then (probeHeightQ T P (fun r => (projJ ⟨Rq, sq, pv⟩ r).2 i) : ℝ) -
              ((P.B : ℝ) + permTestDs P) else 0) else 0 := fun pv => by
        rw [← Finset.sum_sdiff (Finset.subset_univ A_set)]
        have hs1 : ∑ i ∈ Finset.univ \ A_set, (if i ∈ A_set then _ else (0 : ℝ)) = 0 :=
          Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_sdiff.mp hi).2])
        rw [hs1, zero_add]; exact Finset.sum_congr rfl (fun i hi => by simp [hi])
      simp_rw [h0, Finset.mul_sum]; exact Finset.sum_comm
    unfold probeEq44LHS; rw [hrhs_rew, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun Rq _ => ?_)
    by_cases hJnz : J Rq = 0
    · simp only [hJnz, zero_mul, add_zero, le_rfl]
    · rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hJ.1.1 Rq)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun sq _ => ?_)
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun r _ => M.hpSeed.1 _))
      rw [← Finset.sum_add_distrib, ← Finset.sum_attach A_set, ← Equiv.sum_comp eA]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have h1 := hpt_j Rq hJnz sq (eA j).1 (eA j).2
      simpa [hJnz] using h1
  have hE2_eq : (permTestE2 P : ℝ) = (permTestE0 P : ℝ) * (1 + 8 * (P.B : ℝ) +
      4 * (P.B : ℝ) * (P.q : ℝ)) := by
    unfold permTestE2; push_cast; ring
  have hb_le : (b.1 : ℝ) ≤ (n_len : ℝ) / c := (le_div_iff₀ hc_pos).mpr (by linarith [hc_le_A])
  have hE2_nn : 0 ≤ (permTestE2 P : ℝ) := Nat.cast_nonneg _
  have hE2_mul : (permTestE2 P : ℝ) * (b.1 : ℝ) * u ≤ (n_len : ℝ) * ((permTestE2 P : ℝ) / c) *
      u := by
    have h1 := mul_le_mul_of_nonneg_left hb_le hE2_nn
    have h2 := mul_le_mul_of_nonneg_right h1 hu0.le
    have hrew1 : (permTestE2 P : ℝ) * ((n_len : ℝ) / c) * u = (n_len : ℝ) * ((permTestE2 P : ℝ) /
        c) * u := by
      ring
    linarith
  have hB_nn : (0 : ℝ) ≤ (P.B : ℝ) := Nat.cast_nonneg _
  have hE0_nn : (0 : ℝ) ≤ (permTestE0 P : ℝ) := Nat.cast_nonneg _
  have h4_le_8 : 2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u)) ≤
      8 * (P.B : ℝ) * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by
    nlinarith [mul_nonneg hB_nn (mul_nonneg (mul_nonneg hb_pos.le hE0_nn) hu0.le)]
  have hfin : probeEq44LHS T P n_len M J ≤ (permTestE2 P : ℝ) * (b.1 : ℝ) * u := by
    have hcomb : probeEq44LHS T P n_len M J ≤
        ((b.1 : ℝ) * (permTestE0 P : ℝ) * u +
          2 * (P.B : ℝ) * (2 * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u))) +
        4 * (P.B : ℝ) * (P.q : ℝ) * ((b.1 : ℝ) * (permTestE0 P : ℝ) * u) := by
      linarith [heq44_le, hprobe_J_upper, hfail_A]
    rw [hE2_eq]; nlinarith
  exact le_trans hfin hE2_mul

/-! ### Module 6E: §5.2-§5.5 Rigidity, `permTest_soundness`, `permTest_equality_iff`,
    `permTest_gap_transfer` -/

private lemma permTest_binary_power_zero_row (N : ℕ) (c : ℕ → ℤ)
    (hc : ∀ k < N, c k = -1 ∨ c k = 0 ∨ c k = 1)
    (hsum : ∑ k ∈ Finset.range N, ((2 ^ k : ℕ) : ℝ) * (c k : ℝ) = 0) :
    ∀ k < N, c k = 0 := by
  have hsumZ : ∑ k ∈ Finset.range N, (2 : ℤ) ^ k * c k = 0 := by exact_mod_cast hsum
  clear hsum
  induction N with
  | zero => intro k hk; omega
  | succ m ih =>
    have hsplit : ∑ k ∈ Finset.range (m + 1), (2 : ℤ) ^ k * c k =
        (∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k) + (2 : ℤ) ^ m * c m :=
      Finset.sum_range_succ _ m
    rw [hsplit] at hsumZ
    have htail_bnd : |∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k| ≤ (2 : ℤ) ^ m - 1 := by
      have h1 : |∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k| ≤
          ∑ k ∈ Finset.range m, |(2 : ℤ) ^ k * c k| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ k ∈ Finset.range m, |(2 : ℤ) ^ k * c k| ≤
          ∑ k ∈ Finset.range m, (2 : ℤ) ^ k := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hk' := Finset.mem_range.mp hk
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) k)]
        have hck : |c k| ≤ 1 := by
          rcases hc k (by omega) with h | h | h <;> simp [h]
        nlinarith [show (0 : ℤ) ≤ (2 : ℤ) ^ k from pow_nonneg (by norm_num) k]
      have hgeom : ∑ k ∈ Finset.range m, (2 : ℤ) ^ k = (2 : ℤ) ^ m - 1 := by
        clear h1 h2 hsumZ hc ih
        induction m with
        | zero => simp
        | succ n ihn => rw [Finset.sum_range_succ, ihn]; ring
      linarith
    have hcm0 : c m = 0 := by
      by_contra hne
      have hcm_abs : |c m| = 1 := by
        rcases hc m (by omega) with h | h | h
        · simp [h]
        · exact (hne h).elim
        · simp [h]
      have hpow_eq : |(2 : ℤ) ^ m * c m| = (2 : ℤ) ^ m := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) m), hcm_abs, mul_one]
      have heq_neg : (2 : ℤ) ^ m * c m = - ∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k := by omega
      have habs : |(2 : ℤ) ^ m * c m| = |∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k| := by
        rw [heq_neg, abs_neg]
      linarith
    have hrem : ∑ k ∈ Finset.range m, (2 : ℤ) ^ k * c k = 0 := by
      rw [hcm0, mul_zero, add_zero] at hsumZ; exact hsumZ
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih (fun j hj => hc j (by omega)) hrem k hlt
    · exact hcm0

private lemma permTest_repair_slots (P : CompilerParams) {n_len : ℕ} (hn : 0 < n_len)
    (p_slot : Fin n_len → Fin P.lSig → Fin n_len × Fin 4) :
    let L_load : Fin 4 → Fin n_len → ℕ := fun r j =>
      ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, if p_slot i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0
    let T_target : Fin 4 → ℕ := fun r =>
      ∑ ℓ : Fin P.lSig, if sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0
    let P_plus : ℕ := ∑ r : Fin 4, ∑ j : Fin n_len, (T_target r - L_load r j)
    ∃ π_op : Fin P.lSig → Equiv.Perm (Fin n_len),
      (Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
        p_slot iℓ.1 iℓ.2 ≠ (π_op iℓ.2 iℓ.1, sigRawSlot P iℓ.2))).card ≤
        P.lSig * P.Gprod * P_plus := by
  intro L_load T_target P_plus
  have hplus_symm : ∀ (m : ℕ) (curr : Fin n_len → Fin P.lSig → Fin n_len × Fin 4),
      let L_rem : Fin 4 → Fin n_len → ℕ := fun r j =>
        ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0
      let T_rem : Fin 4 → ℕ := fun r =>
        ∑ ℓ : Fin P.lSig, if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ =
            r then CompilerParams.wSig ℓ.1 else 0
      (∑ r : Fin 4, ∑ j : Fin n_len, (T_rem r - L_rem r j)) =
      ∑ r : Fin 4, ∑ j : Fin n_len, (L_rem r j - T_rem r) := by
    intro m curr L_rem T_rem
    have hL_tot : ∑ r : Fin 4, ∑ j : Fin n_len, L_rem r j =
        ∑ _i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - m then CompilerParams.wSig ℓ.1 else 0 := by
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin n_len, ∑ r : Fin 4, L_rem r j =
          ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ (curr i ℓ).1 = j then CompilerParams.wSig ℓ.1 else 0 := by
        intro j; simp only [L_rem]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun ℓ _ => ?_)
        rw [Finset.sum_eq_single (curr i ℓ).2]
        · by_cases h1 : ℓ.1 < P.lSig - m <;> by_cases h2 : (curr i ℓ).1 = j <;>
            simp [h1, h2, Prod.ext_iff]
        · intro r _ hne
          have hne' : curr i ℓ ≠ (j, r) := fun h => hne (congrArg Prod.snd h).symm
          simp [hne']
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      simp_rw [h1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      rw [Finset.sum_eq_single (curr i ℓ).1]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hT_tot : ∑ r : Fin 4, ∑ _j : Fin n_len, T_rem r =
        ∑ _i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - m then CompilerParams.wSig ℓ.1 else 0 := by
      simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1; simp only [T_rem]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      rw [Finset.sum_eq_single (sigRawSlot P ℓ)]
      · simp
      · intro r _ hne; simp [hne.symm]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hZ : (∑ r : Fin 4, ∑ j : Fin n_len, ((T_rem r : ℤ) - (L_rem r j : ℤ))) = 0 := by
      simp_rw [Finset.sum_sub_distrib, ← Nat.cast_sum]
      rw [hT_tot, hL_tot, sub_self]
    have hpt : ∀ r j, (T_rem r : ℤ) - (L_rem r j : ℤ) =
        ((T_rem r - L_rem r j : ℕ) : ℤ) - ((L_rem r j - T_rem r : ℕ) : ℤ) := fun r j => by
      omega
    have hsumZ : (∑ r : Fin 4, ∑ j : Fin n_len, ((T_rem r - L_rem r j : ℕ) : ℤ)) =
        ∑ r : Fin 4, ∑ j : Fin n_len, ((L_rem r j - T_rem r : ℕ) : ℤ) := by
      have h1 : (∑ r : Fin 4, ∑ j : Fin n_len,
          (((T_rem r - L_rem r j : ℕ) : ℤ) - ((L_rem r j - T_rem r : ℕ) : ℤ))) = 0 := by
        simpa [hpt] using hZ
      simp_rw [Finset.sum_sub_distrib] at h1
      omega
    exact_mod_cast hsumZ
  have hstep_ind : ∀ m : ℕ, m ≤ P.lSig →
      ∃ curr : Fin n_len → Fin P.lSig → Fin n_len × Fin 4,
        (∀ ℓ : Fin P.lSig, P.lSig - m ≤ ℓ.1 →
          (∀ i, (curr i ℓ).2 = sigRawSlot P ℓ) ∧ Function.Injective (fun i => (curr i ℓ).1)) ∧
        (∑ r : Fin 4, ∑ j : Fin n_len,
          ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) -
           (∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0))) ≤
          (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus ∧
        (Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
          curr iℓ.1 iℓ.2 ≠ p_slot iℓ.1 iℓ.2)).card ≤
          m * (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨p_slot, fun ℓ hℓ => by exfalso; exact absurd (Nat.lt_of_le_of_lt hℓ ℓ.2) (by omega),
        ?_, by simp⟩
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, one_mul]
      have hs := hplus_symm 0 p_slot
      have hL_eq : ∀ r j, (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig ∧ p_slot i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) =
              L_load r j := by
        intro r j; refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ℓ _ => by
          simp [ℓ.2]))
      have hT_eq : ∀ r, (∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) =
              T_target r := by
        intro r; refine Finset.sum_congr rfl (fun ℓ _ => by simp [ℓ.2])
      dsimp only at hs
      simp only [Nat.sub_zero] at hs
      simp_rw [hL_eq, hT_eq] at hs ⊢
      exact hs.symm.le
    | succ m ih =>
      intro hm_le
      obtain ⟨curr, hcurr_inj, hcurr_P, hcurr_diff⟩ := ih (Nat.le_of_succ_le hm_le)
      let ℓ0 : Fin P.lSig := ⟨P.lSig - (m + 1), by omega⟩
      let r0 : Fin 4 := sigRawSlot P ℓ0
      let w : ℕ := CompilerParams.wSig ℓ0.1
      let goodJ : Finset (Fin n_len) := Finset.univ.filter (fun j => ∃ i, curr i ℓ0 = (j, r0))
      let keptI : Finset (Fin n_len) := goodJ.image (fun j =>
        Classical.choose ((Finset.mem_filter.mp (goodJ.mem_coe.mpr (by
          -- wait: image takes `j ∈ goodJ`, use `Finset.attach` for clean proof
          exact ‹_›))).2))
      -- Cleaner: use `chooseWit` via `Option` or `if h : ∃ i, curr i ℓ0 = (j, r0) then
      -- Classical.choose h else 0`
      let pickI : Fin n_len → Fin n_len := fun j =>
        if h : ∃ i, curr i ℓ0 = (j, r0) then Classical.choose h else ⟨0, hn⟩
      have hpick_spec : ∀ j ∈ goodJ, curr (pickI j) ℓ0 = (j, r0) := fun j hj => by
        have ex := (Finset.mem_filter.mp hj).2
        dsimp [pickI]; simp only [ex, ↓reduceDIte]
        exact Classical.choose_spec ex
      have hpick_inj : Set.InjOn pickI (goodJ : Set (Fin n_len)) := by
        intro j1 hj1 j2 hj2 heq
        have h1 := hpick_spec j1 hj1; have h2 := hpick_spec j2 hj2
        rw [heq] at h1; exact congrArg Prod.fst (h1.symm.trans h2)
      let keptI : Finset (Fin n_len) := goodJ.image pickI
      have hkept_card : keptI.card = goodJ.card := Finset.card_image_of_injOn hpick_inj
      let badI : Finset (Fin n_len) := Finset.univ \ keptI
      let omitJ : Finset (Fin n_len) := Finset.univ \ goodJ
      have hcard_bo : badI.card = omitJ.card := by
        have hk_sub : keptI ⊆ Finset.univ := Finset.subset_univ _
        have hg_sub : goodJ ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff hk_sub, Finset.card_sdiff hg_sub, hkept_card]
      have hcard_type : Fintype.card badI = Fintype.card omitJ := by
        simp only [Fintype.card_coe]; exact hcard_bo
      let ePair : badI ≃ omitJ := Fintype.equivOfCardEq hcard_type
      let nextCurr : Fin n_len → Fin P.lSig → Fin n_len × Fin 4 := fun i ℓ =>
        if h : ℓ = ℓ0 ∧ i ∈ badI then ((ePair ⟨i, h.2⟩).1, r0) else curr i ℓ
      have hnext_inj : ∀ ℓ : Fin P.lSig, P.lSig - (m + 1) ≤ ℓ.1 →
          (∀ i, (nextCurr i ℓ).2 = sigRawSlot P ℓ) ∧
          Function.Injective (fun i => (nextCurr i ℓ).1) := by
        intro ℓ hℓ
        by_cases hℓ0 : ℓ = ℓ0
        · subst hℓ0
          constructor
          · intro i; dsimp [nextCurr]; by_cases hi : i ∈ badI
            · simp [hi]
            · simp only [hi, and_false, ↓reduceDIte]
              have hk : i ∈ keptI := by
                by_contra hnk; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
              exact congrArg Prod.snd (hpick_spec j hj)
          · intro i1 i2 heq
            dsimp [nextCurr] at heq
            by_cases h1 : i1 ∈ badI <;> by_cases h2 : i2 ∈ badI
            · simp only [h1, h2, true_and, ↓reduceDIte] at heq
              exact congrArg Subtype.val (ePair.injective (Subtype.ext heq))
            · simp only [h1, h2, true_and, and_false, ↓reduceDIte] at heq
              have hk2 : i2 ∈ keptI := by
                by_contra hnk; exact h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
              obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp hk2
              have hc2 := congrArg Prod.fst (hpick_spec j2 hj2)
              rw [← heq] at hc2
              have hmem := (ePair ⟨i1, h1⟩).2
              exact absurd ((Finset.mem_sdiff.mp hmem).2) (hc2 ▸ hj2)
            · simp only [h1, h2, true_and, and_false, ↓reduceDIte] at heq
              have hk1 : i1 ∈ keptI := by
                by_contra hnk; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
              obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hk1
              have hc1 := congrArg Prod.fst (hpick_spec j1 hj1)
              rw [heq] at hc1
              have hmem := (ePair ⟨i2, h2⟩).2
              exact absurd ((Finset.mem_sdiff.mp hmem).2) (hc1 ▸ hj1)
            · simp only [h1, h2, and_false, ↓reduceDIte] at heq
              have hk1 : i1 ∈ keptI := by
                by_contra hnk; exact h1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
              have hk2 : i2 ∈ keptI := by
                by_contra hnk; exact h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
              obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hk1
              obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp hk2
              have hc1 := hpick_spec j1 hj1; have hc2 := hpick_spec j2 hj2
              have hj_eq : j1 = j2 := (congrArg Prod.fst hc1).symm.trans
                (heq.trans (congrArg Prod.fst hc2))
              subst hj_eq; rfl
        · have hlt : P.lSig - m ≤ ℓ.1 := by
            have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h => hℓ0 (Fin.ext h)
            omega
          have hne_0 : ∀ i, nextCurr i ℓ = curr i ℓ := fun i => by simp [nextCurr, hℓ0]
          simp_rw [hne_0]; exact hcurr_inj ℓ hlt
      have hT_lt_w : ∀ r : Fin 4, (∑ ℓ : Fin P.lSig,
          if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) ≤
          w - 1 := fun r => by
        have h1 : (∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) ≤
            ∑ ℓ ∈ Finset.range ℓ0.1, 2 ^ ℓ := by
          have hsub : (∑ ℓ : Fin P.lSig,
              if ℓ.1 < ℓ0.1 ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) ≤
              ∑ ℓ : Fin P.lSig, if ℓ.1 < ℓ0.1 then 2 ^ ℓ.1 else 0 :=
            Finset.sum_le_sum (fun ℓ _ => by
              unfold CompilerParams.wSig; split_ifs <;> omega)
          have hsplit_fin : (∑ ℓ : Fin P.lSig, if ℓ.1 < ℓ0.1 then 2 ^ ℓ.1 else 0) =
              ∑ k ∈ Finset.range ℓ0.1, 2 ^ k := by
            rw [Fin.sum_univ_eq_sum_range]
            have hsplit2 := (Finset.sum_range_add (fun k => if k < ℓ0.1 then 2 ^ k else 0)
              ℓ0.1 (P.lSig - ℓ0.1))
            have hadd : ℓ0.1 + (P.lSig - ℓ0.1) = P.lSig := by omega
            rw [hadd] at hsplit2; rw [hsplit2]
            have hzero : ∑ x ∈ Finset.range (P.lSig - ℓ0.1),
                (if ℓ0.1 + x < ℓ0.1 then 2 ^ (ℓ0.1 + x) else 0) = 0 :=
              Finset.sum_eq_zero (fun x _ => by simp)
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl (fun k hk => by simp [Finset.mem_range.mp hk])
          exact le_trans hsub hsplit_fin.le
        have hgeom : ∑ k ∈ Finset.range ℓ0.1, 2 ^ k = w - 1 := by
          dsimp [w, CompilerParams.wSig]
          clear h1 hnext_inj hcurr_inj hcurr_P hcurr_diff
          induction ℓ0.1 with
          | zero => simp
          | succ n ihn => rw [Finset.sum_range_succ,
              ihn]; have := Nat.one_le_two_pow (n := n); omega
        exact le_trans h1 hgeom.le
      have hbad_le : badI.card ≤ ∑ r : Fin 4, ∑ j : Fin n_len,
          ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) -
           (∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0)) := by
        have hpart : badI.card = ∑ r : Fin 4, ∑ j : Fin n_len,
            (Finset.univ.filter (fun i => i ∈ badI ∧ curr i ℓ0 = (j, r))).card := by
          have h1 : ∀ r : Fin 4, (∑ j : Fin n_len,
              (Finset.univ.filter (fun i => i ∈ badI ∧ curr i ℓ0 = (j, r))).card) =
              (Finset.univ.filter (fun i => i ∈ badI ∧ (curr i ℓ0).2 = r)).card := by
            intro r
            rw [← Finset.card_biUnion (fun j1 _ j2 _ hne => by
              rw [Finset.disjoint_left]; intro i hi1 hi2
              have e1 := (Finset.mem_filter.mp hi1).2.2
              have e2 := (Finset.mem_filter.mp hi2).2.2
              exact hne (congrArg Prod.fst (e1.symm.trans e2)))]
            congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
              true_and]
            constructor
            · rintro ⟨j, hi, heq⟩; exact ⟨hi, congrArg Prod.snd heq⟩
            · rintro ⟨hi, hr⟩; exact ⟨(curr i ℓ0).1, hi, Prod.ext rfl hr⟩
          simp_rw [h1]
          rw [← Finset.card_biUnion (fun r1 _ r2 _ hne => by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            exact hne ((Finset.mem_filter.mp hi1).2.2.symm.trans (Finset.mem_filter.mp hi2).2.2))]
          congr 1; ext i; simp
        rw [hpart]
        refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun j _ => ?_))
        let C := Finset.univ.filter (fun i => i ∈ badI ∧ curr i ℓ0 = (j, r))
        change C.card ≤ _
        by_cases hC0 : C.card = 0
        · simp [hC0]
        · have hw1 : 1 ≤ w := by dsimp [w, CompilerParams.wSig]; exact Nat.one_le_two_pow
          by_cases hr0 : r = r0
          · subst hr0
            have hex_kept : pickI j ∈ keptI ∧ curr (pickI j) ℓ0 = (j, r0) := by
              have hex : j ∈ goodJ := by
                obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hC0)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (Finset.mem_filter.mp hi).2.2⟩
              exact ⟨Finset.mem_image_of_mem _ hex, hpick_spec j hex⟩
            have hdisj : pickI j ∉ C := fun hm =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).2.1).2 hex_kept.1
            have hL_ge : (C.card + 1) * w ≤ ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then CompilerParams.wSig ℓ.1 else 0 := by
              have hsub : insert (pickI j) C ⊆
                  Finset.univ.filter (fun i => curr i ℓ0 = (j, r0)) := by
                intro i hi; rcases Finset.mem_insert.mp hi with rfl | hc
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex_kept.2⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.2⟩
              have hsum1 : (C.card + 1) * w ≤ ∑ i ∈ Finset.univ.filter (fun i =>
                  curr i ℓ0 = (j, r0)), CompilerParams.wSig ℓ0.1 := by
                rw [Finset.sum_const, smul_eq_mul, ← Finset.card_insert_of_notMem hdisj]
                exact Nat.mul_le_mul_right w (Finset.card_le_card hsub)
              refine le_trans hsum1 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Nat.zero_le _) |>.trans' ?_)
              refine Finset.sum_le_sum (fun i _ => ?_)
              by_cases hi : curr i ℓ0 = (j, r0)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, ↓reduceIte]
                have hℓ_lt : ℓ0.1 < P.lSig - m := by omega
                have h1 : (if ℓ0.1 < P.lSig - m ∧ curr i ℓ0 = (j, r0) then w else 0) = w := by
                  simp [hℓ_lt, hi]
                exact h1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ0)
              · simp [Finset.mem_filter, hi]
            have hT_le : (∑ ℓ : Fin P.lSig,
                if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r0 then CompilerParams.wSig ℓ.1 else 0) ≤
                2 * w - 1 := by
              have hsplit : (∑ ℓ : Fin P.lSig,
                  if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r0 then CompilerParams.wSig ℓ.1 else 0) =
                  (∑ ℓ : Fin P.lSig,
                    if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r0 then
                      CompilerParams.wSig ℓ.1 else 0) + w := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
                have hℓ_eq : (if ℓ0.1 < P.lSig - m ∧ sigRawSlot P ℓ0 = r0 then
                    CompilerParams.wSig ℓ0.1 else 0) = w := by
                  have hlt : ℓ0.1 < P.lSig - m := by omega
                  simp [hlt, r0, w]
                have hrest : ∑ ℓ ∈ Finset.univ.erase ℓ0,
                    (if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r0 then
                      CompilerParams.wSig ℓ.1 else 0) =
                    ∑ ℓ : Fin P.lSig,
                      if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r0 then
                        CompilerParams.wSig ℓ.1 else 0 := by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
                  have hz : (if ℓ0.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ0 = r0 then
                      CompilerParams.wSig ℓ0.1 else 0) = 0 := by simp [ℓ0]
                  rw [hz, zero_add]
                  refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
                  have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h =>
                    (Finset.mem_erase.mp hℓ).1 (Fin.ext h)
                  have hiff : ℓ.1 < P.lSig - m ↔ ℓ.1 < P.lSig - (m + 1) := by omega
                  simp [hiff]
                rw [hℓ_eq, hrest, add_comm]
              rw [hsplit]; have := hT_lt_w r0; omega
            have hC1 : 1 ≤ C.card := Nat.pos_of_ne_zero hC0
            nlinarith
          · have hL_ge : C.card * w ≤ ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0 := by
              have hsum1 : C.card * w = ∑ _i ∈ C, w := by simp
              rw [hsum1]
              refine le_trans (Finset.sum_le_sum (fun i hi => ?_))
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun _ _ _ => Nat.zero_le _))
              have hic := (Finset.mem_filter.mp hi).2.2
              have hlt : ℓ0.1 < P.lSig - m := by omega
              have h1 : (if ℓ0.1 < P.lSig - m ∧ curr i ℓ0 = (j, r) then w else 0) = w := by
                simp [hlt, hic]
              exact h1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ0)
            have hT_le : (∑ ℓ : Fin P.lSig,
                if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) ≤
                w - 1 := by
              have hrew : (∑ ℓ : Fin P.lSig,
                  if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0) =
                  ∑ ℓ : Fin P.lSig,
                    if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then
                      CompilerParams.wSig ℓ.1 else 0 := by
                refine Finset.sum_congr rfl (fun ℓ _ => ?_)
                by_cases hℓ0' : ℓ = ℓ0
                · subst hℓ0'; have : sigRawSlot P ℓ0 ≠ r := Ne.symm hr0; simp [this]
                · have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h => hℓ0' (Fin.ext h)
                  have hiff : ℓ.1 < P.lSig - m ↔ ℓ.1 < P.lSig - (m + 1) := by omega
                  simp [hiff]
              rw [hrew]; exact hT_lt_w r
            have hC1 : 1 ≤ C.card := Nat.pos_of_ne_zero hC0
            nlinarith
      have hnext_P : (∑ r : Fin 4, ∑ j : Fin n_len,
          ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - (m + 1) ∧ nextCurr i ℓ = (j, r) then
              CompilerParams.wSig ℓ.1 else 0) -
           (∑ ℓ : Fin P.lSig,
            if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then
              CompilerParams.wSig ℓ.1 else 0))) ≤
          (∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig, (1 + CompilerParams.wSig t)) * P_plus := by
        have hL_next : ∀ i (ℓ : Fin P.lSig), ℓ.1 < P.lSig - (m + 1) → nextCurr i ℓ = curr i ℓ :=
          fun i ℓ hℓ => by
            have hne : ℓ ≠ ℓ0 := fun h => by subst h; simp at hℓ
            simp [nextCurr, hne]
        have hpt_le : ∀ r : Fin 4, ∀ j : Fin n_len,
            ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - (m + 1) ∧ nextCurr i ℓ = (j, r) then
                CompilerParams.wSig ℓ.1 else 0) -
             (∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then
                CompilerParams.wSig ℓ.1 else 0)) ≤
            ((∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0) -
             (∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0)) +
            if r = r0 ∧ j ∈ omitJ then w else 0 := by
          intro r j
          have hL_eq_curr : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
              if ℓ.1 < P.lSig - (m + 1) ∧ nextCurr i ℓ = (j, r) then
                CompilerParams.wSig ℓ.1 else 0) =
              ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r) then
                  CompilerParams.wSig ℓ.1 else 0 := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ℓ _ => ?_))
            by_cases hℓ : ℓ.1 < P.lSig - (m + 1)
            · simp [hℓ, hL_next i ℓ hℓ]
            · simp [hℓ]
          rw [hL_eq_curr]
          by_cases hr0 : r = r0
          · subst hr0
            have hT_sub : (∑ ℓ : Fin P.lSig,
                if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r0 then CompilerParams.wSig ℓ.1 else 0) =
                (∑ ℓ : Fin P.lSig,
                  if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r0 then
                    CompilerParams.wSig ℓ.1 else 0) + w := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
              have hℓ_eq : (if ℓ0.1 < P.lSig - m ∧ sigRawSlot P ℓ0 = r0 then
                  CompilerParams.wSig ℓ0.1 else 0) = w := by
                have hlt : ℓ0.1 < P.lSig - m := by omega
                simp [hlt, r0, w]
              have hrest : ∑ ℓ ∈ Finset.univ.erase ℓ0,
                  (if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r0 then
                    CompilerParams.wSig ℓ.1 else 0) =
                  ∑ ℓ : Fin P.lSig,
                    if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r0 then
                      CompilerParams.wSig ℓ.1 else 0 := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
                have hz : (if ℓ0.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ0 = r0 then
                    CompilerParams.wSig ℓ0.1 else 0) = 0 := by simp [ℓ0]
                rw [hz, zero_add]
                refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
                have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h =>
                  (Finset.mem_erase.mp hℓ).1 (Fin.ext h)
                have hiff : ℓ.1 < P.lSig - m ↔ ℓ.1 < P.lSig - (m + 1) := by omega
                simp [hiff]
              rw [hℓ_eq, hrest, add_comm]
            by_cases hj : j ∈ goodJ
            · have hjn : j ∉ omitJ := fun h => (Finset.mem_sdiff.mp h).2 hj
              simp only [hjn, and_false, ↓reduceIte, add_zero]
              obtain ⟨i0, hi0⟩ := (Finset.mem_filter.mp hj).2
              have hL_ge : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                  if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then CompilerParams.wSig ℓ.1 else 0) ≥
                  (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                    if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r0) then
                      CompilerParams.wSig ℓ.1 else 0) + w := by
                have hsplit_i : ∀ i : Fin n_len, (∑ ℓ : Fin P.lSig,
                    if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then
                      CompilerParams.wSig ℓ.1 else 0) =
                    (∑ ℓ : Fin P.lSig,
                      if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r0) then
                        CompilerParams.wSig ℓ.1 else 0) +
                    (if curr i ℓ0 = (j, r0) then w else 0) := fun i => by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
                  have h1 : (if ℓ0.1 < P.lSig - m ∧ curr i ℓ0 = (j, r0) then
                      CompilerParams.wSig ℓ0.1 else 0) = if curr i ℓ0 = (j, r0) then w else 0 := by
                    have hlt : ℓ0.1 < P.lSig - m := by omega
                    simp [hlt, w]
                  have h2 : ∑ ℓ ∈ Finset.univ.erase ℓ0,
                      (if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then
                        CompilerParams.wSig ℓ.1 else 0) =
                      ∑ ℓ : Fin P.lSig,
                        if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r0) then
                          CompilerParams.wSig ℓ.1 else 0 := by
                    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ0)]
                    have hz : (if ℓ0.1 < P.lSig - (m + 1) ∧ curr i ℓ0 = (j, r0) then
                        CompilerParams.wSig ℓ0.1 else 0) = 0 := by simp [ℓ0]
                    rw [hz, zero_add]
                    refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
                    have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h =>
                      (Finset.mem_erase.mp hℓ).1 (Fin.ext h)
                    have hiff : ℓ.1 < P.lSig - m ↔ ℓ.1 < P.lSig - (m + 1) := by omega
                    simp [hiff]
                  rw [h1, h2, add_comm]
                simp_rw [hsplit_i, Finset.sum_add_distrib]
                have hw_i0 : w ≤ ∑ i : Fin n_len, if curr i ℓ0 = (j, r0) then w else 0 :=
                  (show w = if curr i0 ℓ0 = (j, r0) then w else 0 by simp [hi0]) ▸
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
                omega
              omega
            · have hjo : j ∈ omitJ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
              simp only [hjo, and_self, ↓reduceIte]
              have hL_le : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                  if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r0) then
                    CompilerParams.wSig ℓ.1 else 0) ≤
                  ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                    if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r0) then
                      CompilerParams.wSig ℓ.1 else 0 :=
                Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun ℓ _ => by
                  split_ifs <;> omega))
              omega
          · have hjo : ¬ (r = r0 ∧ j ∈ omitJ) := fun h => hr0 h.1
            simp only [hjo, ↓reduceIte, add_zero]
            have hT_eq : (∑ ℓ : Fin P.lSig,
                if ℓ.1 < P.lSig - (m + 1) ∧ sigRawSlot P ℓ = r then
                  CompilerParams.wSig ℓ.1 else 0) =
                ∑ ℓ : Fin P.lSig,
                  if ℓ.1 < P.lSig - m ∧ sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0 := by
              refine Finset.sum_congr rfl (fun ℓ _ => ?_)
              by_cases hℓ0' : ℓ = ℓ0
              · subst hℓ0'; have : sigRawSlot P ℓ0 ≠ r := Ne.symm hr0; simp [this]
              · have hne : ℓ.1 ≠ P.lSig - (m + 1) := fun h => hℓ0' (Fin.ext h)
                have hiff : ℓ.1 < P.lSig - (m + 1) ↔ ℓ.1 < P.lSig - m := by omega
                simp [hiff]
            have hL_le : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                if ℓ.1 < P.lSig - (m + 1) ∧ curr i ℓ = (j, r) then
                  CompilerParams.wSig ℓ.1 else 0) ≤
                ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                  if ℓ.1 < P.lSig - m ∧ curr i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0 :=
              Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun ℓ _ => by
                split_ifs <;> omega))
            rw [hT_eq]; omega
        have hsum_pt := Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun j _ => hpt_le r j))
        simp_rw [Finset.sum_add_distrib] at hsum_pt
        have hw_sum : (∑ r : Fin 4, ∑ j : Fin n_len, if r = r0 ∧ j ∈ omitJ then w else 0) =
            w * omitJ.card := by
          have h1 : ∀ r : Fin 4, (∑ j : Fin n_len, if r = r0 ∧ j ∈ omitJ then w else 0) =
              if r = r0 then w * omitJ.card else 0 := fun r => by
            by_cases hr : r = r0
            · subst hr; simp only [true_and, ↓reduceIte]
              rw [← Finset.sum_filter]; simp [mul_comm]
            · simp [hr]
          simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hIco : Finset.Ico (P.lSig - (m + 1)) P.lSig =
            insert ℓ0.1 (Finset.Ico (P.lSig - m) P.lSig) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : ℓ0.1 ∉ Finset.Ico (P.lSig - m) P.lSig := by
          simp only [Finset.mem_Ico]; omega
        have hprod_eq : ∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig, (1 + CompilerParams.wSig t) =
            (1 + w) * ∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t) := by
          rw [hIco, Finset.prod_insert hnot]
        rw [hw_sum, ← hcard_bo] at hsum_pt
        have hbad_cur := le_trans hbad_le hcurr_P
        rw [hprod_eq]; nlinarith
      have hnext_diff : (Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
          nextCurr iℓ.1 iℓ.2 ≠ p_slot iℓ.1 iℓ.2)).card ≤
          (m + 1) * (∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig,
            (1 + CompilerParams.wSig t)) * P_plus := by
        let D_old := Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
          curr iℓ.1 iℓ.2 ≠ p_slot iℓ.1 iℓ.2)
        let D_new := badI.image (fun i => (i, ℓ0))
        have hsub : Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
            nextCurr iℓ.1 iℓ.2 ≠ p_slot iℓ.1 iℓ.2) ⊆ D_old ∪ D_new := by
          intro iℓ hiℓ
          have hne := (Finset.mem_filter.mp hiℓ).2
          by_cases hchg : nextCurr iℓ.1 iℓ.2 = curr iℓ.1 iℓ.2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hchg ▸ hne⟩)
          · have hcond : iℓ.2 = ℓ0 ∧ iℓ.1 ∈ badI := by
              by_contra hnc; apply hchg; simp [nextCurr, hnc]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨iℓ.1, hcond.2, Prod.ext rfl hcond.1.symm⟩)
        have hDnew : D_new.card ≤ badI.card := Finset.card_image_le
        have hIco : Finset.Ico (P.lSig - (m + 1)) P.lSig =
            insert ℓ0.1 (Finset.Ico (P.lSig - m) P.lSig) := by
          ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : ℓ0.1 ∉ Finset.Ico (P.lSig - m) P.lSig := by
          simp only [Finset.mem_Ico]; omega
        have hprod_le : (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) ≤
            ∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig, (1 + CompilerParams.wSig t) := by
          rw [hIco, Finset.prod_insert hnot]
          exact Nat.le_mul_of_pos_left _ (by positivity)
        have hbad_cur := le_trans hbad_le hcurr_P
        calc
          _ ≤ (D_old ∪ D_new).card := Finset.card_le_card hsub
          _ ≤ D_old.card + D_new.card := Finset.card_union_le _ _
          _ ≤ m * (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus +
              (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig, (1 + CompilerParams.wSig t)) * P_plus := by
                omega
          _ = (m + 1) * (∏ t ∈ Finset.Ico (P.lSig - m) P.lSig,
                (1 + CompilerParams.wSig t)) * P_plus := by ring
          _ ≤ (m + 1) * (∏ t ∈ Finset.Ico (P.lSig - (m + 1)) P.lSig,
                (1 + CompilerParams.wSig t)) * P_plus := by
                nlinarith
      exact ⟨nextCurr, hnext_inj, hnext_P, hnext_diff⟩
  obtain ⟨curr, hcurr_inj, _, hcurr_diff⟩ := hstep_ind P.lSig le_rfl
  rw [Nat.sub_self, Finset.Ico_zero_eq_range] at hcurr_diff
  have hG_eq : ∏ t ∈ Finset.range P.lSig, (1 + CompilerParams.wSig t) = P.Gprod := rfl
  rw [hG_eq] at hcurr_diff
  have hperm : ∀ ℓ : Fin P.lSig, ∃ π : Equiv.Perm (Fin n_len),
      ∀ i, curr i ℓ = (π i, sigRawSlot P ℓ) := fun ℓ => by
    have h1 := hcurr_inj ℓ (Nat.zero_le _)
    have hbij : Function.Bijective (fun i : Fin n_len => (curr i ℓ).1) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨h1.2, rfl⟩
    refine ⟨Equiv.ofBijective _ hbij, fun i => Prod.ext rfl (h1.1 i).symm⟩
  choose π_op hπ_op using hperm
  refine ⟨π_op, le_trans (Finset.card_le_card (fun iℓ hiℓ => ?_)) hcurr_diff⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiℓ ⊢
  rw [← hπ_op iℓ.2 iℓ.1] at hiℓ; exact hiℓ.symm

noncomputable def maskSlotDist (q : ℕ) (b : Bool) (tup : Fin q → Fin q) : ℝ :=
  if b then
    (∑ π : Equiv.Perm (Fin q), if (fun r => π r) = tup then (1 : ℝ) else 0) /
      (Fintype.card (Equiv.Perm (Fin q)) : ℝ)
  else
    (∑ c : Fin q, if (fun _ => c) = tup then (1 : ℝ) else 0) / (q : ℝ)

private lemma maskSlotDist_props {q : ℕ} (hq : 0 < q) (b : Bool) :
    IsProbDist (maskSlotDist q b) ∧
    (∀ r x : Fin q, (∑ tup : Fin q → Fin q, if tup r = x then maskSlotDist q b tup else 0) =
      1 / (q : ℝ)) ∧
    (∀ tup, maskSlotDist q b tup ≠ 0 →
      if b then isLatinTuple q tup = true else isPureTuple q hq tup = true) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hc_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin q)) : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨Equiv.refl _⟩)
  have hprob : IsProbDist (maskSlotDist q b) := by
    refine ⟨fun tup => by unfold maskSlotDist; split_ifs <;> positivity, ?_⟩
    unfold maskSlotDist; split_ifs
    · simp_rw [finset_sum_div]; rw [Finset.sum_comm]
      have h1 : ∀ π : Equiv.Perm (Fin q), (∑ tup : Fin q → Fin q,
          if (fun r => π r) = tup then (1 : ℝ) else 0) /
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ) =
          1 / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := fun π => by
        rw [Finset.sum_eq_single (fun r => π r)]
        · simp
        · intro tup _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      have h2 : (∑ tup : Fin q → Fin q, ∑ π : Equiv.Perm (Fin q),
          (if (fun r => π r) = tup then (1 : ℝ) else 0) /
            (Fintype.card (Equiv.Perm (Fin q)) : ℝ)) =
          ∑ π : Equiv.Perm (Fin q), (∑ tup : Fin q → Fin q,
            if (fun r => π r) = tup then (1 : ℝ) else 0) /
            (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun π _ => (finset_sum_div _ _ _).symm)
      rw [h2]; simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
        div_self hc_pos.ne']
    · have h2 : (∑ tup : Fin q → Fin q, (∑ c : Fin q,
          if (fun _ => c) = tup then (1 : ℝ) else 0) / (q : ℝ)) =
          ∑ c : Fin q, (∑ tup : Fin q → Fin q,
            if (fun _ => c) = tup then (1 : ℝ) else 0) / (q : ℝ) := by
        simp_rw [finset_sum_div]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun c _ => (finset_sum_div _ _ _).symm)
      have h1 : ∀ c : Fin q, (∑ tup : Fin q → Fin q,
          if (fun _ => c) = tup then (1 : ℝ) else 0) / (q : ℝ) = 1 / (q : ℝ) := fun c => by
        rw [Finset.sum_eq_single (fun _ => c)]
        · simp
        · intro tup _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [h2]; simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div,
        div_self hqR.ne']
  refine ⟨hprob, ?_, ?_⟩
  · intro r x; unfold maskSlotDist; split_ifs
    · have hrew : (∑ tup : Fin q → Fin q, if tup r = x then
          (∑ π : Equiv.Perm (Fin q), if (fun r' => π r') = tup then (1 : ℝ) else 0) /
            (Fintype.card (Equiv.Perm (Fin q)) : ℝ) else 0) =
          (∑ π : Equiv.Perm (Fin q), if π r = x then (1 : ℝ) else 0) /
            (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by
        simp_rw [finset_sum_div]
        have hpt : ∀ tup : Fin q → Fin q, (if tup r = x then ∑ π : Equiv.Perm (Fin q),
            (if (fun r' => π r') = tup then (1 : ℝ) else 0) /
              (Fintype.card (Equiv.Perm (Fin q)) : ℝ) else 0) =
            ∑ π : Equiv.Perm (Fin q), if (fun r' => π r') = tup ∧ π r = x then
              1 / (Fintype.card (Equiv.Perm (Fin q)) : ℝ) else 0 := fun tup => by
          by_cases htx : tup r = x
          · simp only [htx, ↓reduceIte]; refine Finset.sum_congr rfl (fun π _ => ?_)
            by_cases hp : (fun r' => π r') = tup
            · have hpr : π r = x := by rw [← htx]; exact congrFun hp r
              simp [hp, hpr]
            · simp [hp]
          · simp only [htx, ↓reduceIte]; refine (Finset.sum_eq_zero (fun π _ => ?_)).symm
            have hno : ¬ ((fun r' => π r') = tup ∧ π r = x) := fun h => htx (by
              rw [← h.2]; exact (congrFun h.1 r).symm)
            simp [hno]
        rw [Finset.sum_congr rfl (fun tup _ => hpt tup), Finset.sum_comm]
        rw [finset_sum_div]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        rw [Finset.sum_eq_single (fun r' => π r')]
        · by_cases hx : π r = x <;> simp [hx]
        · intro tup _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [hrew]
      have hconst : ∀ y : Fin q, (∑ π : Equiv.Perm (Fin q), if π r = y then (1 : ℝ) else 0) =
          ∑ π : Equiv.Perm (Fin q), if π r = x then (1 : ℝ) else 0 := fun y => by
        let eS : Equiv.Perm (Fin q) ≃ Equiv.Perm (Fin q) :=
          { toFun := fun π => π.trans (Equiv.swap y x)
            invFun := fun π => π.trans (Equiv.swap y x)
            left_inv := fun π => by ext z; simp
            right_inv := fun π => by ext z; simp }
        rw [← Fintype.sum_equiv eS _ _ (fun π => by
          have h : (eS π r = x) ↔ (π r = y) := by
            dsimp [eS]; rw [Equiv.trans_apply, Equiv.swap_apply_eq_iff, Equiv.swap_comm,
              Equiv.swap_apply_left]
          simp [h])]
      have hsum1 : ∑ y : Fin q, ∑ π : Equiv.Perm (Fin q), if π r = y then (1 : ℝ) else 0 =
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ) := by rw [Finset.sum_comm]; simp
      rw [Finset.sum_congr rfl (fun y _ => hconst y), Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul] at hsum1
      rw [div_eq_div_iff hc_pos.ne' hqR.ne', one_mul]; exact hsum1
    · have hpt : ∀ tup : Fin q → Fin q, (if tup r = x then
          (∑ c : Fin q, if (fun _ => c) = tup then (1 : ℝ) else 0) / (q : ℝ) else 0) =
          if tup = (fun _ => x) then 1 / (q : ℝ) else 0 := fun tup => by
        by_cases ht : tup = (fun _ => x)
        · subst ht; simp [Finset.sum_ite_eq']
        · simp only [ht, ↓reduceIte]; by_cases hrx : tup r = x
          · simp only [hrx, ↓reduceIte]
            have h0 : ∑ c : Fin q, (if (fun _ => c) = tup then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero (fun c _ => by
                by_cases hct : (fun _ => c) = tup
                · exfalso; apply ht; rw [← hct]; have := congrFun hct r; dsimp at this; rw [this]
                      at hrx
                  ext _; exact hrx
                · simp [hct])
            rw [h0, zero_div]
          · simp [hrx]
      rw [Finset.sum_congr rfl (fun tup _ => hpt tup), Finset.sum_ite_eq']
      simp
  · intro tup hne; unfold maskSlotDist at hne; split_ifs at hne with hb
    · simp only [hb, ↓reduceIte]; unfold isLatinTuple; rw [decide_eq_true_eq]
      by_contra hno
      have h0 : ∑ π : Equiv.Perm (Fin q), (if (fun r => π r) = tup then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun π _ => by
          by_cases h : (fun r => π r) = tup
          · exfalso; apply hno; intro x; exact ⟨π.symm x, by rw [← h]; simp⟩
          · simp [h])
      rw [h0, zero_div] at hne; exact hne rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; unfold isPureTuple; rw [decide_eq_true_eq]
      by_contra hno
      have h0 : ∑ c : Fin q, (if (fun _ => c) = tup then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun c _ => by
          by_cases h : (fun _ => c) = tup
          · exfalso; apply hno; intro r; rw [← h]
          · simp [h])
      rw [h0, zero_div] at hne; exact hne rfl

noncomputable def permTestJMask (P : CompilerParams) {n_len : ℕ}
    (z : Fin n_len → Fin 4 → Bool) (Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len) : ℝ :=
  ∏ i : Fin n_len, ∏ s : Fin 4, maskSlotDist P.q (z i s) (fun r => Rq r i s)

private lemma permTestJMask_valid (P : CompilerParams) {n_len : ℕ}
    (z : Fin n_len → Fin 4 → Bool) :
    IsValidProbeRawJoint P n_len (permTestJMask P z) := by
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  let eSlot : (Fin n_len → Fin 4 → (Fin P.q → Fin P.q)) ≃
      (Fin P.q → Word (Fin 4 → Fin P.q) n_len) :=
    { toFun := fun g r i s => g i s r
      invFun := fun Rq i s r => Rq r i s
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hp_is : ∀ i s, IsProbDist (maskSlotDist P.q (z i s)) := fun i s =>
    (maskSlotDist_props hq (z i s)).1
  have hpi : IsProbDist (fun g : Fin n_len → Fin 4 → (Fin P.q → Fin P.q) =>
      ∏ i : Fin n_len, ∏ s : Fin 4, maskSlotDist P.q (z i s) (g i s)) :=
    prod_pi_isProbDist (fun _ => Fin 4 → (Fin P.q → Fin P.q))
      (fun i f => ∏ s : Fin 4, maskSlotDist P.q (z i s) (f s))
      (fun i => prod_pi_isProbDist (fun _ => Fin P.q → Fin P.q)
        (fun s => maskSlotDist P.q (z i s)) (fun s => hp_is i s))
  refine ⟨⟨fun Rq => hpi.1 (eSlot.symm Rq),
      (Fintype.sum_equiv eSlot.symm _ _ (fun _ => rfl)).trans hpi.2⟩, ?_, ?_⟩
  · intro r R
    rw [← Equiv.sum_comp eSlot]
    have hpt : ∀ g : Fin n_len → Fin 4 → (Fin P.q → Fin P.q),
        (if eSlot g r = R then permTestJMask P z (eSlot g) else 0) =
        ∏ i : Fin n_len, ∏ s : Fin 4,
          if g i s r = R i s then maskSlotDist P.q (z i s) (g i s) else 0 := fun g => by
      have hiff : eSlot g r = R ↔ ∀ i : Fin n_len, ∀ s : Fin 4, g i s r = R i s :=
        ⟨fun h i s => congrFun (congrFun h i) s, fun h => funext (fun i => funext (fun s => h i s))⟩
      rw [hiff]
      by_cases hg : ∀ i s, g i s r = R i s
      · simp only [hg, ↓reduceIte]; refine Finset.prod_congr rfl (fun i _ =>
          Finset.prod_congr rfl (fun s _ => by simp [hg i s]))
      · simp only [hg, ↓reduceIte]
        have hex : ∃ i0 s0, g i0 s0 r ≠ R i0 s0 := by
          by_contra hno; apply hg; intro i s; by_contra hne; exact hno ⟨i, s, hne⟩
        obtain ⟨i0, s0, hne⟩ := hex
        symm; refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        exact Finset.prod_eq_zero (Finset.mem_univ s0) (by simp [hne])
    rw [Finset.sum_congr rfl (fun g _ => hpt g), ← Fintype.prod_sum]
    have hfac_i : ∀ i : Fin n_len, (∑ f : Fin 4 → (Fin P.q → Fin P.q), ∏ s : Fin 4,
        if f s r = R i s then maskSlotDist P.q (z i s) (f s) else 0) =
        (1 / (P.q : ℝ)) ^ 4 := fun i => by
      rw [← Fintype.prod_sum]
      have hfac_s : ∀ s : Fin 4, (∑ tup : Fin P.q → Fin P.q,
          if tup r = R i s then maskSlotDist P.q (z i s) tup else 0) = 1 / (P.q : ℝ) :=
        fun s => (maskSlotDist_props hq (z i s)).2.1 r (R i s)
      simp_rw [hfac_s, Finset.prod_const, Finset.card_fin]
    simp_rw [hfac_i, Finset.prod_const, Finset.card_fin, ← pow_mul, one_div_pow, Nat.cast_pow]
  · intro Rq hnz i s
    have hs_nz : maskSlotDist P.q (z i s) (fun r => Rq r i s) ≠ 0 := by
      intro h0; apply hnz; unfold permTestJMask
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact Finset.prod_eq_zero (Finset.mem_univ s) h0
    have hp := (maskSlotDist_props hq (z i s)).2.2 (fun r => Rq r i s) hs_nz
    cases hzs : z i s <;> simp only [hzs, ↓reduceIte, Bool.false_eq_true] at hp
    · exact Or.inl hp
    · exact Or.inr hp

private lemma permTest_sig_step_eval (P : CompilerParams) (ℓ : Fin P.lSig)
    (C_ℓ raw_ℓ : Fin P.q → Fin P.q)
    (hraw : isPureTuple P.q (lt_of_lt_of_le (by norm_num) P.q_ge_32) raw_ℓ = true ∨
      isLatinTuple P.q raw_ℓ = true) :
    let hq := lt_of_lt_of_le (by norm_num) P.q_ge_32
    let t_sig : ℝ := (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
      (V_empQ P.q raw_ℓ : ℝ) - permTestDeltaL P ℓ
    (isLatinTuple P.q raw_ℓ = true →
      0 ≤ t_sig ∧ (isLatinTuple P.q C_ℓ = true → t_sig = 0) ∧
      (isLatinTuple P.q C_ℓ = false → 1 / (2 * (P.q : ℝ)) ≤ t_sig)) ∧
    (isPureTuple P.q hq raw_ℓ = true → isPureTuple P.q hq C_ℓ = true → t_sig = 0) := by
  intro hq t_sig
  have hq32 := P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  have hdisj := disjointErrSigDist_props P ℓ
  have hdp := permTestDeltaL_props P ℓ
  have hVC := V_empQ_pure_latin_and_err hq32 C_ℓ
  have hVR := V_empQ_pure_latin_and_err hq32 raw_ℓ
  have hcard_alt : Fintype.card { a : Fin P.q // a.1 ≠ 0 } = P.q - 1 := by
    rw [Fintype.card_subtype, (show Finset.univ.filter (fun a : Fin P.q => a.1 ≠ 0) =
      Finset.univ.erase ⟨0, hq⟩ from by ext a; simp [Fin.ext_iff]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hsome_sum : ∀ (f : Fin P.q → { a : Fin P.q // a.1 ≠ 0 } → ℝ),
      (∑ x : Fin P.q × { a : Fin P.q // a.1 ≠ 0 },
        (permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)) * f x.1 x.2) =
      (permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)) *
        ∑ r : Fin P.q, ∑ alt : { a : Fin P.q // a.1 ≠ 0 }, f r alt := by
    intro f; rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => (Finset.mul_sum _ _ _).symm)
  have hqm1_pos : (0 : ℝ) < ((P.q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P.q - 1)
  have hsum_split : (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
      (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) =
      (1 - (P.q : ℝ) * permTestDeltaL P ℓ) * (V_empQ P.q C_ℓ : ℝ) +
      (permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)) * ∑ r : Fin P.q,
        ∑ alt : { a : Fin P.q // a.1 ≠ 0 },
          (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) := by
    rw [Fintype.sum_option]; dsimp [disjointErrSigDist, applyDisjointErr]
    rw [hsome_sum]
  have halt_ne : ∀ (r : Fin P.q) (alt : { a : Fin P.q // a.1 ≠ 0 }), C_ℓ r + alt.1 ≠ C_ℓ r := by
    intro r alt h; apply alt.2
    have h1 : alt.1 = 0 := add_left_cancel (h.trans (add_zero (C_ℓ r)).symm)
    simp [h1]
  have hlat_C : isLatinTuple P.q C_ℓ = true →
      (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) - permTestDeltaL P ℓ = -(1 / (P.q : ℝ)) := by
    intro hC
    rw [hsum_split]
    have hV0 : (V_empQ P.q C_ℓ : ℝ) = -(1 : ℝ) / (P.q : ℝ) := by exact_mod_cast (hVC.2.1 hC).1
    have hVs : ∀ r alt, (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) =
        0 := fun r alt => by
      have := ((hVC.2.2.2 r (C_ℓ r + alt.1)).2.2 hC (halt_ne r alt)).1
      exact_mod_cast this
    simp_rw [hVs, Finset.sum_const_zero, mul_zero, add_zero, hV0]
    field [hqR.ne']
  have hlat_nonC : isLatinTuple P.q C_ℓ = false →
      -(1 / (P.q : ℝ)) + 1 / (2 * (P.q : ℝ)) ≤
        (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) - permTestDeltaL P ℓ := by
    intro hC
    rw [hsum_split]
    have hV0 : 0 ≤ (V_empQ P.q C_ℓ : ℝ) := by exact_mod_cast hVC.2.2.1 hC
    have hVs : ∀ r alt, (V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ) ≤
        (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) := fun r alt => by
      exact_mod_cast ((hVC.2.2.2 r (C_ℓ r + alt.1)).1).1
    have hsum_ge : (P.q : ℝ) * ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) ≤
        ∑ r : Fin P.q, ∑ alt : { a : Fin P.q // a.1 ≠ 0 },
          (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) := by
      have h1 : ∀ r, ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) ≤
          ∑ alt : { a : Fin P.q // a.1 ≠ 0 },
            (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) := fun r => by
        calc
          _ = ∑ _alt : { a : Fin P.q // a.1 ≠ 0 }, ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) := by
                simp [hcard_alt]
          _ ≤ _ := Finset.sum_le_sum (fun alt _ => hVs r alt)
      calc
        (P.q : ℝ) * ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ))
            = ∑ _r : Fin P.q, ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ)) := by
                simp [mul_assoc]
        _ ≤ _ := Finset.sum_le_sum (fun r _ => h1 r)
    have hmul_ge := mul_le_mul_of_nonneg_left hsum_ge (div_nonneg hdp.1.le hqm1_pos.le)
    have hrew1 : (permTestDeltaL P ℓ / ((P.q - 1 : ℕ) : ℝ)) *
        ((P.q : ℝ) * ((P.q - 1 : ℕ) : ℝ) * ((V_empQ P.q C_ℓ : ℝ) - 1 / (P.q : ℝ))) =
        (P.q : ℝ) * permTestDeltaL P ℓ * (V_empQ P.q C_ℓ : ℝ) - permTestDeltaL P ℓ := by
      field [hqm1_pos.ne', hqR.ne']
    rw [hrew1] at hmul_ge
    have hq_d := hdp.2.1
    have hq_d2 : 2 * permTestDeltaL P ℓ ≤ 1 / (2 * (P.q : ℝ)) := by
      have h1 : (P.q : ℝ) * (4 * permTestDeltaL P ℓ) < 1 := by linarith
      rw [le_div_iff₀ (by positivity : 0 < 2 * (P.q : ℝ))]
      linarith
    linarith
  constructor
  · intro hR
    have hVR_eq : (V_empQ P.q raw_ℓ : ℝ) = -(1 : ℝ) / (P.q : ℝ) := by
      exact_mod_cast (hVR.2.1 hR).1
    refine ⟨?_, fun hC => ?_, fun hC => ?_⟩
    · by_cases hC : isLatinTuple P.q C_ℓ = true
      · rw [show t_sig = (∑ idx, disjointErrSigDist P ℓ idx *
            (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
            permTestDeltaL P ℓ - (V_empQ P.q raw_ℓ : ℝ) from by ring, hlat_C hC,
                hVR_eq]; ring_nf; exact le_rfl
      · have hCf : isLatinTuple P.q C_ℓ = false := Bool.eq_false_iff.mpr hC
        have h1 := hlat_nonC hCf
        have hpos : 0 ≤ 1 / (2 * (P.q : ℝ)) := by positivity
        dsimp [t_sig]; linarith
    · dsimp [t_sig]; rw [show (∑ idx, disjointErrSigDist P ℓ idx *
          (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
          (V_empQ P.q raw_ℓ : ℝ) - permTestDeltaL P ℓ =
          ((∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
            permTestDeltaL P ℓ) - (V_empQ P.q raw_ℓ : ℝ) from by ring, hlat_C hC, hVR_eq]; ring
    · have h1 := hlat_nonC hC
      dsimp [t_sig]; linarith
  · intro hR hC
    have hVR0 : (V_empQ P.q raw_ℓ : ℝ) = 0 := by exact_mod_cast (hVR.1 hR).1
    have hVC0 : (V_empQ P.q C_ℓ : ℝ) = 0 := by exact_mod_cast (hVC.1 hC).1
    have hVs : ∀ r alt, (V_empQ P.q (fun r' => if r' = r then C_ℓ r + alt.1 else C_ℓ r') : ℝ) =
        1 / (P.q : ℝ) := fun r alt => by
      exact_mod_cast ((hVC.2.2.2 r (C_ℓ r + alt.1)).2.1 hC (halt_ne r alt)).1
    dsimp [t_sig]; rw [hsum_split, hVR0, hVC0]
    simp_rw [hVs, Finset.sum_const, hcard_alt, Finset.card_fin, nsmul_eq_mul]
    field [hqR.ne', hqm1_pos.ne']

private noncomputable def ptPUnitDist : PUnit → ℝ := fun _ => 1

private lemma ptHpUnit : IsProbDist ptPUnitDist :=
  ⟨fun _ => zero_le_one, by simp [ptPUnitDist]⟩

private lemma permTest_swap_same (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (n_len : ℕ)
    {S_t : Type} [Fintype S_t] [Nonempty S_t] (pS : S_t → ℝ) (hpS : IsProbDist pS)
    (C_a C_b : Word (Fin 4 → Fin P.q) n_len → S_t → Fin n_len → Fin P.lSig → Fin P.q)
    (J : (Fin P.q → Word (Fin 4 → Fin P.q) n_len) → ℝ)
    (hJ : IsValidProbeRawJoint P n_len J) :
    let M_a : ForcedCenterModel T P n_len := ⟨S_t, pS, hpS, C_a⟩
    let M_b : ForcedCenterModel T P n_len := ⟨S_t, pS, hpS, C_b⟩
    probeEq44LHS T P n_len M_b J ≤ probeEq44LHS T P n_len M_a J +
      2 * (P.B : ℝ) * (P.q : ℝ) * ∑ i : Fin n_len,
        ∑ R : Word (Fin 4 → Fin P.q) n_len, ∑ s : S_t,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * pS s *
            (if (fun ℓ => C_a R s i ℓ) ≠ (fun ℓ => C_b R s i ℓ) then (1 : ℝ) else 0) := by
  classical
  intro M_a M_b
  have hdiff_pt : ∀ Rq (hJnz : J Rq ≠ 0) sq (i : Fin n_len),
      (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C_b (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) ≤
      (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
        ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
          (fun ℓ r => C_a (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) +
      2 * (P.B : ℝ) * ∑ r : Fin P.q,
        (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
          then (1 : ℝ) else 0) := by
    intro Rq hJnz sq i
    by_cases hsame : ∀ r, (fun ℓ => C_a (Rq r) (sq r) i ℓ) = (fun ℓ => C_b (Rq r) (sq r) i ℓ)
    · have hC : (fun ℓ r => C_b (Rq r) (sq r) i ℓ) = (fun ℓ r => C_a (Rq r) (sq r) i ℓ) := by
        ext ℓ r; exact (congrFun (hsame r) ℓ).symm
      have h0 : ∑ r : Fin P.q, (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠
          (fun ℓ => C_b (Rq r) (sq r) i ℓ) then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero (fun r _ => by simp [hsame r])
      rw [hC, h0, mul_zero, add_zero]
    · have hex : ∃ r0, (fun ℓ => C_a (Rq r0) (sq r0) i ℓ) ≠
          (fun ℓ => C_b (Rq r0) (sq r0) i ℓ) := by
        by_contra hno; apply hsame; intro r; by_contra hne; exact hno ⟨r, hne⟩
      obtain ⟨r0, hr0⟩ := hex
      have hge1 : 2 * (P.B : ℝ) ≤ 2 * (P.B : ℝ) * ∑ r : Fin P.q,
          (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
            then (1 : ℝ) else 0) := by
        have h1 : (1 : ℝ) ≤ ∑ r : Fin P.q,
            if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
              then (1 : ℝ) else 0 :=
          (show (1 : ℝ) = if (fun ℓ => C_a (Rq r0) (sq r0) i ℓ) ≠
              (fun ℓ => C_b (Rq r0) (sq r0) i ℓ) then 1 else 0 by simp [hr0]) ▸
            Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r0)
        nlinarith [show (0 : ℝ) ≤ 2 * (P.B : ℝ) from by positivity]
      have hpn_b := (probeNoiseProb_props P (fun r => Rq r i)
        (fun ℓ r => C_b (Rq r) (sq r) i ℓ)).1
      have hsub : (∑ η, probeNoiseProb P η *
          ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C_b (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) -
          (∑ η, probeNoiseProb P η *
          ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C_a (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) ≤
          2 * (P.B : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        calc
          _ ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (2 * (P.B : ℝ)) := by
            refine Finset.sum_le_sum (fun η _ => ?_)
            rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ (hpn_b.1 η)
            have hpb := probeHeightQ_bounds T P hm hn hr
              (probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C_b (Rq r) (sq r) i ℓ) η)
            have hpa := probeHeightQ_bounds T P hm hn hr
              (probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C_a (Rq r) (sq r) i ℓ) η)
            have hb2 : (probeHeightQ T P _ : ℝ) < 2 * (P.B : ℝ) := by exact_mod_cast hpb.2
            have ha0 : (0 : ℝ) < (probeHeightQ T P _ : ℝ) := Rat.cast_pos.mpr hpa.1
            linarith
          _ = 2 * (P.B : ℝ) := by rw [← Finset.sum_mul, hpn_b.2, one_mul]
      linarith
  have hsum_all : probeEq44LHS T P n_len M_b J ≤ probeEq44LHS T P n_len M_a J +
      ∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, J Rq *
        ∑ sq : Fin P.q → S_t, (∏ r : Fin P.q, pS (sq r)) *
          ∑ i : Fin n_len, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
            (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
              then (1 : ℝ) else 0) := by
    unfold probeEq44LHS; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun Rq _ => ?_)
    by_cases hJnz : J Rq = 0
    · simp [hJnz]
    · rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hJ.1.1 Rq)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun sq _ => ?_)
      rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg (fun r _ => hpS.1 _))
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => hdiff_pt Rq hJnz sq i)
  have herr_eq : (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, J Rq *
      ∑ sq : Fin P.q → S_t, (∏ r : Fin P.q, pS (sq r)) *
        ∑ i : Fin n_len, 2 * (P.B : ℝ) * ∑ r : Fin P.q,
          (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
            then (1 : ℝ) else 0)) =
      2 * (P.B : ℝ) * (P.q : ℝ) * ∑ i : Fin n_len,
        ∑ R : Word (Fin 4 → Fin P.q) n_len, ∑ s : S_t,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * pS s *
          (if (fun ℓ => C_a R s i ℓ) ≠ (fun ℓ => C_b R s i ℓ) then (1 : ℝ) else 0) := by
    have hswap1 : (∑ Rq, J Rq * ∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) * ∑ i : Fin n_len,
        2 * (P.B : ℝ) * ∑ r : Fin P.q,
          (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
            then (1 : ℝ) else 0)) =
        2 * (P.B : ℝ) * ∑ r : Fin P.q, ∑ i : Fin n_len,
          ∑ Rq, J Rq * ∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
            (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
              then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun Rq _ => ?_)
      rw [Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun sq _ => by ring)
    have hrole : ∀ r i, (∑ Rq, J Rq * ∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
        (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
          then (1 : ℝ) else 0)) =
        ∑ R : Word (Fin 4 → Fin P.q) n_len, ∑ s : S_t,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * pS s *
          (if (fun ℓ => C_a R s i ℓ) ≠ (fun ℓ => C_b R s i ℓ) then (1 : ℝ) else 0) := by
      intro r i
      have hm_sq : ∀ Rq, (∑ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
          (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
            then (1 : ℝ) else 0)) =
          ∑ s : S_t, pS s * (if (fun ℓ => C_a (Rq r) s i ℓ) ≠
            (fun ℓ => C_b (Rq r) s i ℓ) then (1 : ℝ) else 0) := fun Rq => by
        have hpt : ∀ sq : Fin P.q → S_t, (∏ r', pS (sq r')) *
            (if (fun ℓ => C_a (Rq r) (sq r) i ℓ) ≠ (fun ℓ => C_b (Rq r) (sq r) i ℓ)
              then (1 : ℝ) else 0) =
            ∑ s : S_t, (if sq r = s then ∏ r', pS (sq r') else 0) *
              (if (fun ℓ => C_a (Rq r) s i ℓ) ≠ (fun ℓ => C_b (Rq r) s i ℓ)
                then (1 : ℝ) else 0) := fun sq => by
          rw [Finset.sum_eq_single (sq r)]
          · simp
          · intro s _ hne; simp [hne.symm]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun sq _ => hpt sq), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [← Finset.sum_mul, prod_pi_eval_marginal (fun _ => S_t) (fun _ => pS)
          (fun _ => hpS) r s]
      simp_rw [hm_sq]
      have hpt_Rq : ∀ Rq, J Rq * ∑ s : S_t, pS s *
          (if (fun ℓ => C_a (Rq r) s i ℓ) ≠ (fun ℓ => C_b (Rq r) s i ℓ)
            then (1 : ℝ) else 0) =
          ∑ R : Word (Fin 4 → Fin P.q) n_len, (if Rq r = R then J Rq else 0) *
            ∑ s : S_t, pS s * (if (fun ℓ => C_a R s i ℓ) ≠
              (fun ℓ => C_b R s i ℓ) then (1 : ℝ) else 0) := fun Rq => by
        rw [Finset.sum_eq_single (Rq r)]
        · simp
        · intro R _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl (fun Rq _ => hpt_Rq Rq), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun R _ => ?_)
      rw [← Finset.sum_mul, hJ.2.1 r R, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => by ring)
    rw [hswap1]; simp_rw [hrole, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [← herr_eq]; exact hsum_all
-- Pure/Latin invariance of `isNearPrototypeQ` and `F_empQ` under `applyDisjointErr`

private lemma permTest_near_PL (P : CompilerParams) (hq : 0 < P.q)
    (C_ℓ : Fin P.q → Fin P.q) (idx : DisjointErrIdx P.q)
    (hPL : isPureTuple P.q hq C_ℓ = true ∨ isLatinTuple P.q C_ℓ = true) :
    isNearPrototypeQ P.q (applyDisjointErr C_ℓ idx) = true ∧
    F_empQ P.q (applyDisjointErr C_ℓ idx) = if isLatinTuple P.q C_ℓ then 1 else 0 := by
  have hq32 := P.q_ge_32
  have hV := V_empQ_pure_latin_and_err hq32 C_ℓ
  cases idx with
  | none =>
    dsimp [applyDisjointErr]
    rcases hPL with hp | hl
    · have h1 := hV.1 hp
      have hnl : isLatinTuple P.q C_ℓ = false := by
        by_contra hlt; have hl'' := hV.2.1 (by simpa using hlt)
        linarith [h1.2.2, hl''.2.2]
      simp [h1.2.1, h1.2.2, hnl]
    · have h2 := hV.2.1 hl; simp [hl, h2.2.1, h2.2.2]
  | some ra =>
    dsimp [applyDisjointErr]
    have hne : C_ℓ ra.1 + ra.2.1 ≠ C_ℓ ra.1 := fun h => ra.2.2 (by
      have h1 : ra.2.1 = 0 := add_left_cancel (h.trans (add_zero (C_ℓ ra.1)).symm)
      simp [h1])
    rcases hPL with hp | hl
    · have h1 := (hV.2.2.2 ra.1 (C_ℓ ra.1 + ra.2.1)).2.1 hp hne
      have hnl : isLatinTuple P.q C_ℓ = false := by
        by_contra hlt; have hl'' := hV.2.1 (by simpa using hlt)
        linarith [(hV.1 hp).2.2, hl''.2.2]
      simp [h1.2.1, h1.2.2, hnl]
    · have h2 := (hV.2.2.2 ra.1 (C_ℓ ra.1 + ra.2.1)).2.2 hl hne
      simp [hl, h2.2.1, h2.2.2]

private lemma permTest_read1 (P : CompilerParams)
    (v : Fin 3 → ℚ) (s : Fin (3 * (P.nOps - 1) + 1) → ℚ)
    (u : ℕ) (hu : u < P.nOps) (k : Fin 3) :
    (if u = 0 then v k
      else if h : 3 * (u - 1) + k.1 < 3 * (P.nOps - 1) + 1 then
        s ⟨3 * (u - 1) + k.1, h⟩ else 0) =
    (if h : 1 ≤ u then s ⟨3 * (u - 1) + k.1, by
      have : u - 1 ≤ P.nOps - 2 := by omega
      have : k.1 ≤ 2 := by omega
      omega⟩ else v k) := by
  split_ifs with h0 h1 h2
  · omega
  · rfl
  · rfl
  · exfalso; apply h1; have : 1 ≤ u := by omega
    have : u - 1 ≤ P.nOps - 2 := by omega
    have : k.1 ≤ 2 := by omega
    omega
  · exfalso; omega
  · rfl

private lemma permTest_det_sig_eval (T : PermTest) (P : CompilerParams) (hq : 0 < P.q)
    (n_len : ℕ) (p : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (σ : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q)) (z : Fin n_len → Fin 4 → Bool)
    (Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len) (hJnz : permTestJMask P z Rq ≠ 0)
    (i : Fin n_len) (ℓ : Fin P.lSig) :
    let C_ℓ : Fin P.q → Fin P.q := fun r => σ i ℓ (Rq r (p i ℓ).1 (p i ℓ).2)
    let raw_ℓ : Fin P.q → Fin P.q := fun r => Rq r i (sigRawSlot P ℓ)
    (isPureTuple P.q hq C_ℓ = true ∨ isLatinTuple P.q C_ℓ = true) ∧
    isLatinTuple P.q C_ℓ = z (p i ℓ).1 (p i ℓ).2 ∧
    (P.aSig ℓ.1 : ℝ) * ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) - (V_empQ P.q raw_ℓ : ℝ) -
        permTestDeltaL P ℓ) =
      64 * (CompilerParams.wSig ℓ.1 : ℝ) *
        ((if z i (sigRawSlot P ℓ) then (1 : ℝ) else 0) -
          (if z (p i ℓ).1 (p i ℓ).2 then (1 : ℝ) else 0)) := by
  have hq32 := P.q_ge_32
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  intro C_ℓ raw_ℓ
  have hz_nz : ∀ i' s',
      maskSlotDist P.q (z i' s') (fun r => Rq r i' s') ≠ 0 := fun i' s' h0 => by
    apply hJnz; unfold permTestJMask
    exact Finset.prod_eq_zero (Finset.mem_univ i') (Finset.prod_eq_zero (Finset.mem_univ s') h0)
  have hz_src := (maskSlotDist_props hq (z (p i ℓ).1 (p i ℓ).2)).2.2 _
    (hz_nz (p i ℓ).1 (p i ℓ).2)
  have hz_raw := (maskSlotDist_props hq (z i (sigRawSlot P ℓ))).2.2 _
    (hz_nz i (sigRawSlot P ℓ))
  have hV_src := V_empQ_pure_latin_and_err hq32 (fun r => Rq r (p i ℓ).1 (p i ℓ).2)
  have hV_raw := V_empQ_pure_latin_and_err hq32 raw_ℓ
  have hC_isLat : isLatinTuple P.q C_ℓ = true ↔
      isLatinTuple P.q (fun r => Rq r (p i ℓ).1 (p i ℓ).2) = true := by
    unfold isLatinTuple; simp only [decide_eq_true_eq]; constructor <;> intro hs x
    · obtain ⟨r, hr⟩ := hs (σ i ℓ x); exact ⟨r, (σ i ℓ).injective hr⟩
    · obtain ⟨r, hr⟩ := hs ((σ i ℓ).symm x); exact ⟨r, by dsimp [C_ℓ]; rw [hr]; simp⟩
  have hC_isPure : isPureTuple P.q hq C_ℓ = true ↔
      isPureTuple P.q hq (fun r => Rq r (p i ℓ).1 (p i ℓ).2) = true := by
    unfold isPureTuple; simp only [decide_eq_true_eq]; constructor <;> intro hp r
    · exact (σ i ℓ).injective (hp r)
    · dsimp [C_ℓ]; rw [hp r]
  have hPL_C : isPureTuple P.q hq C_ℓ = true ∨ isLatinTuple P.q C_ℓ = true := by
    cases hzp : z (p i ℓ).1 (p i ℓ).2 <;> simp only [hzp, ↓reduceIte,
        Bool.false_eq_true] at hz_src
    · exact Or.inl (hC_isPure.mpr hz_src)
    · exact Or.inr (hC_isLat.mpr hz_src)
  have hLat_b : isLatinTuple P.q C_ℓ = z (p i ℓ).1 (p i ℓ).2 := by
    cases hzp : z (p i ℓ).1 (p i ℓ).2 <;> simp only [hzp, ↓reduceIte,
        Bool.false_eq_true] at hz_src
    · by_contra hnt
      have ht : isLatinTuple P.q C_ℓ = true := by
        cases h : isLatinTuple P.q C_ℓ
        · exact absurd (h.trans hzp.symm) hnt
        · rfl
      have hp := hC_isPure.mpr hz_src
      have hVC := V_empQ_pure_latin_and_err hq32 C_ℓ
      linarith [(hVC.1 hp).2.2, (hVC.2.1 ht).2.2]
    · exact hC_isLat.mpr hz_src
  refine ⟨hPL_C, hLat_b, ?_⟩
  have ha_eq : (P.aSig ℓ.1 : ℝ) = 64 * (P.q : ℝ) * (CompilerParams.wSig ℓ.1 : ℝ) := by
    unfold CompilerParams.aSig; push_cast; ring
  have hev := permTest_sig_step_eval P ℓ C_ℓ raw_ℓ
    (by cases hzr : z i (sigRawSlot P ℓ) <;> simp only [hzr, ↓reduceIte,
        Bool.false_eq_true] at hz_raw; exact Or.inl hz_raw; exact Or.inr hz_raw)
  cases hzp : z (p i ℓ).1 (p i ℓ).2 <;> cases hzr : z i (sigRawSlot P ℓ) <;>
    simp only [hzp, hzr, ↓reduceIte, Bool.false_eq_true] at hz_src hz_raw
  · have hC_p := hC_isPure.mpr hz_src
    rw [hev.2 hz_raw hC_p, mul_zero]; ring
  · have hC_p := hC_isPure.mpr hz_src
    have hsum_0 : (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) - permTestDeltaL P ℓ = 0 := by
      have h2 := hev.2 hz_src hC_p
      have hV0 : (V_empQ P.q (fun r => Rq r (p i ℓ).1 (p i ℓ).2) : ℝ) = 0 := by
        exact_mod_cast (hV_src.1 hz_src).1
      -- wait: `hev` used `raw_ℓ`, use `V_empQ_pure_latin_and_err` directly for pure `C_ℓ`!
      have hpr_self := permTest_sig_step_eval P ℓ C_ℓ C_ℓ (Or.inl hC_p)
      have hVC0 : (V_empQ P.q C_ℓ : ℝ) = 0 := by
        exact_mod_cast ((V_empQ_pure_latin_and_err hq32 C_ℓ).1 hC_p).1
      have h0' := hpr_self.2 hC_p hC_p
      linarith
    have hVR_lat : (V_empQ P.q raw_ℓ : ℝ) = -(1 : ℝ) / (P.q : ℝ) := by
      exact_mod_cast (hV_raw.2.1 hz_raw).1
    rw [show (∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
        (V_empQ P.q raw_ℓ : ℝ) - permTestDeltaL P ℓ =
        ((∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
          permTestDeltaL P ℓ) - (V_empQ P.q raw_ℓ : ℝ) from by ring, hsum_0, hVR_lat, ha_eq]
    field [hqR.ne']
  · have hC_l := hC_isLat.mpr hz_src
    have hsum_lat : (∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) - permTestDeltaL P ℓ = -(1 /
            (P.q : ℝ)) := by
      have hpr_self := (permTest_sig_step_eval P ℓ C_ℓ C_ℓ (Or.inr hC_l)).1 hC_l
      have hVCl : (V_empQ P.q C_ℓ : ℝ) = -(1 : ℝ) / (P.q : ℝ) := by
        exact_mod_cast ((V_empQ_pure_latin_and_err hq32 C_ℓ).2.1 hC_l).1
      linarith [hpr_self.2.1 hC_l]
    have hVR0 : (V_empQ P.q raw_ℓ : ℝ) = 0 := by exact_mod_cast (hV_raw.1 hz_raw).1
    rw [show (∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
        (V_empQ P.q raw_ℓ : ℝ) - permTestDeltaL P ℓ =
        ((∑ idx, disjointErrSigDist P ℓ idx * (V_empQ P.q (applyDisjointErr C_ℓ idx) : ℝ)) -
          permTestDeltaL P ℓ) - (V_empQ P.q raw_ℓ : ℝ) from by ring, hsum_lat, hVR0, ha_eq]
    field [hqR.ne']
  · have hC_l := hC_isLat.mpr hz_src
    rw [(hev.1 hz_raw).2.1 hC_l, mul_zero]; ring

private lemma permTest_aff_inj (P : CompilerParams) (hq : 0 < P.q) (j γ : ℕ) :
    Function.Injective
      (fun t : Fin P.q => (⟨affineMarker P.q j γ t.1, Nat.mod_lt _ hq⟩ : Fin P.q)) := by
  intro t1 t2 heq
  have hmod : affineMarker P.q j γ t1.1 = affineMarker P.q j γ t2.1 := congrArg Fin.val heq
  unfold affineMarker at hmod
  have hmeq : ((2 * j + 1 : ℤ) * (t1.1 : ℤ) + γ) ≡
      ((2 * j + 1 : ℤ) * (t2.1 : ℤ) + γ) [ZMOD (P.q : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast hmod
  have hdvd : (P.q : ℤ) ∣ ((2 * j + 1 : ℤ) * ((t1.1 : ℤ) - (t2.1 : ℤ))) := by
    have := Int.ModEq.dvd (hmeq.sub_right γ)
    simpa [mul_sub, sub_self] using this
  have hcop : Nat.Coprime (2 * j + 1) P.q := by
    unfold CompilerParams.q
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (by exact ⟨j, by omega⟩))
  have hdvd_nat : P.q ∣ (2 * j + 1) * Int.natAbs ((t1.1 : ℤ) - (t2.1 : ℤ)) := by
    rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdvd
  have hdvd_t := hcop.dvd_of_dvd_mul_left hdvd_nat
  have hlt : Int.natAbs ((t1.1 : ℤ) - (t2.1 : ℤ)) < P.q := by omega
  have h0 : Int.natAbs ((t1.1 : ℤ) - (t2.1 : ℤ)) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_t hlt
  ext; omega

private lemma permTest_M2_signal0 (T : PermTest) (P : CompilerParams) (hq : 0 < P.q)
    (n_len : ℕ) (p_fn : Fin n_len → Fin P.lSig → Fin n_len × Fin 4)
    (σ_fn : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (π_fn : Fin P.lSig → Equiv.Perm (Fin n_len))
    (hp_eq : ∀ i ℓ, p_fn i ℓ = (π_fn ℓ i, sigRawSlot P ℓ))
    (z : Fin n_len → Fin 4 → Bool) (Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len)
    (hJnz : permTestJMask P z Rq ≠ 0) :
    (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
      ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
        (V_empQ P.q (applyDisjointErr (fun r => σ_fn i ℓ (Rq r (p_fn i ℓ).1 (p_fn i ℓ).2))
          idx) : ℝ)) -
       (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) = 0 := by
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  have hpt : ∀ i ℓ, (P.aSig ℓ.1 : ℝ) * _ = 64 * (CompilerParams.wSig ℓ.1 : ℝ) *
      ((if z i (sigRawSlot P ℓ) then (1 : ℝ) else 0) -
        (if z (π_fn ℓ i) (sigRawSlot P ℓ) then (1 : ℝ) else 0)) := fun i ℓ => by
    have h1 := (hdet_sig_eval p_fn σ_fn z Rq hJnz i ℓ).2.2
    rw [hp_eq i ℓ] at h1; exact h1
  simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, Finset.sum_comm]
  refine Finset.sum_eq_zero (fun ℓ _ => ?_)
  have hbi := (Equiv.sum_comp (π_fn ℓ) (fun i =>
    64 * (CompilerParams.wSig ℓ.1 : ℝ) *
      (if z i (sigRawSlot P ℓ) then (1 : ℝ) else 0))).symm
  dsimp at hbi; rw [hbi, sub_self]

private lemma permTest_aff_unique (P : CompilerParams) (hq : 0 < P.q)
    (j1 j2 γ1 γ2 : ℕ) (hj1 : j1 < 9 ^ P.mWords) (hj2 : j2 < 9 ^ P.mWords) (hne : j1 ≠ j2) :
    (Finset.univ.filter (fun t : Fin P.q =>
      affineMarker P.q j1 γ1 t.1 = affineMarker P.q j2 γ2 t.1)).card ≤ P.q / 2 := by
  have h9_lt : 9 ^ P.mWords < P.q / 2 := by
    have h := P.q_ge_two_nine; omega
  have heven : 2 ∣ P.q := by
    unfold CompilerParams.q
    obtain ⟨k, hk⟩ : ∃ k, P.kPow = k + 1 := ⟨P.kPow - 1, by have := P.five_le_kPow; omega⟩
    rw [hk, pow_succ]; exact dvd_mul_left 2 _
  exact two_mul_sub_eq_mod_count_le P.q j1 j2 γ1 γ2 hq heven hne
    (lt_trans hj1 h9_lt) (lt_trans hj2 h9_lt)
private lemma permTest_soundness_step3_Bm (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (m2 : ℕ) (e0 : ℝ) (he0_nn : 0 ≤ e0)
    (π_op : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ1 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3)
    (hM2_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨PUnit, ptPUnitDist, ptHpUnit,
        fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))⟩ J ≤
        (n_len : ℝ) * (m2 : ℝ) * e0) :
    ((Finset.univ.filter (fun i : Fin n_len => π_op mIdx i ≠ i)).card : ℝ) ≤
      2 * (n_len : ℝ) * (m2 : ℝ) * (P.epsInv : ℝ) * e0 := by
  classical
  have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
  have heps_pos : 0 < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
  have hepsInv_pos : 0 < (P.epsInv : ℝ) := by exact_mod_cast P.epsInv_pos
  have heps_inv : (P.eps : ℝ) * (P.epsInv : ℝ) = 1 := by
    unfold CompilerParams.eps; push_cast; exact one_div_mul_cancel hepsInv_pos.ne'
  have hK_ge1 : (1 : ℝ) ≤ (P.K : ℝ) := by exact_mod_cast P.K_pos
  have hnear_PL := permTest_near_PL P hq
  have hread1 := permTest_read1 P
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  have haff_inj := permTest_aff_inj P hq
  have hM2_signal0 := permTest_M2_signal0 T P hq n_len
  let C2 : Word (Fin 4 → Fin P.q) n_len → PUnit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))
  let B_m_moved := Finset.univ.filter (fun i : Fin n_len => π_op mIdx i ≠ i)
  have hBm_card : (B_m_moved.card : ℝ) ≤ 2 * (n_len : ℝ) * (m2 : ℝ) * (P.epsInv : ℝ) * e0 := by
    -- Average over `zt : Fin n_len → Bool` with `z i s = if s = 3 then zt i else false`
    let pZt : (Fin n_len → Bool) → ℝ := fun _ => 1 / ((2 ^ n_len : ℕ) : ℝ)
    have hpZt : IsProbDist pZt := ⟨fun _ => by positivity, by simp [pZt]⟩
    have hzt_pt : ∀ zt : Fin n_len → Bool,
        (P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved,
          (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) ≤ (n_len : ℝ) * (m2 : ℝ) * e0 := by
      intro zt
      let z : Fin n_len → Fin 4 → Bool := fun i s => if s = 3 then zt i else false
      have hz_valid := permTestJMask_valid P z
      have hM2_z := hM2_probe (permTestJMask P z) hz_valid
      have hpt_Rq : ∀ Rq (hJnz : permTestJMask P z Rq ≠ 0),
          (P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved,
            (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) ≤
          ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C2 (Rq r) PUnit.unit i ℓ) η) : ℝ) -
              ((P.B : ℝ) + permTestDs P)) := by
        intro Rq hJnz
        have hraw_v := hz_valid.2.2 Rq hJnz
        have hsig0 := hM2_signal0 (fun i ℓ => (π_op ℓ i, sigRawSlot P ℓ)) σ1 π_op
          (fun _ _ => rfl) z Rq hJnz
        have hprob_sum : (∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C2 (Rq r) PUnit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
            (P.eps : ℝ) * ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C2 (Rq r) PUnit.unit i ℓ) η) : ℝ) := by
          simp_rw [(probeHeightQ_disjoint_err_lower T P hm hn hr (fun r => Rq r i)
            (fun ℓ r => C2 (Rq r) PUnit.unit i ℓ) (hraw_v _)).2.1, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          rw [hsig0, zero_add]
        rw [hprob_sum]; refine mul_le_mul_of_nonneg_left ?_ heps_pos.le
        have hpsi_i : ∀ i : Fin n_len,
            (if i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) ≤
            ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C2 (Rq r) PUnit.unit i ℓ) η) : ℝ) := by
          intro i
          have hpn := (probeNoiseProb_props P (fun r => Rq r i)
            (fun ℓ r => C2 (Rq r) PUnit.unit i ℓ)).1
          have hpt_η : ∀ η : ProbeNoiseSpace P,
              (if i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) ≤
              (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C2 (Rq r) PUnit.unit i ℓ) η) : ℝ) := by
            intro η
            unfold probePsiQ
            set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C2 (Rq r) PUnit.unit i ℓ) η
            have hnear : ∀ ℓ : Fin P.lSig,
                isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
                F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) =
                  if z (π_op ℓ i) (sigRawSlot P ℓ) then 1 else 0 := fun ℓ => by
              have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
                  applyDisjointErr (fun r => C2 (Rq r) PUnit.unit i ℓ) (η.1 ℓ) := by
                ext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
              have hdet := hdet_sig_eval (fun i ℓ => (π_op ℓ i, sigRawSlot P ℓ)) σ1 z Rq hJnz i ℓ
              rw [hsig_eq]
              have hpl := hnear_PL _ (η.1 ℓ) hdet.1
              rw [hdet.2.1] at hpl; exact hpl
            have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
                isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
              rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
            have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
              intro s; ext r; exact mainRaw_mainIdxEncode P _ _ _ s
            have hz_raw012 : ∀ k : Fin 3,
                F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩) = 0 := fun k => by
              rw [hraw_eq]
              have hk := (maskSlotDist_props hq (z i ⟨k.1, by omega⟩)).2.2 _ (by
                intro h0; apply hJnz; unfold permTestJMask
                exact Finset.prod_eq_zero (Finset.mem_univ i)
                  (Finset.prod_eq_zero (Finset.mem_univ ⟨k.1, by omega⟩) h0))
              have hzf : z i ⟨k.1, by omega⟩ = false := by
                dsimp [z]; split_ifs with hs; exfalso; exact absurd (congrArg Fin.val hs) (by
                    omega); rfl
              rw [hzf] at hk; exact ((V_empQ_pure_latin_and_err hq32 _).1 hk).2.2
            have hz_sig_lt : ∀ ℓ : Fin (3 * (P.nOps - 1) + 1), ℓ.1 < P.lSig - 1 →
                F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
                    by unfold CompilerParams.lSig; exact ℓ.2⟩) = 0 :=
              fun ℓ hlt => by
                rw [(hnear _).2]
                have hs_lt3 : sigRawSlot P ⟨ℓ.1,
                    by unfold CompilerParams.lSig; exact ℓ.2⟩ ≠ 3 := by
                  unfold sigRawSlot; simp only [hlt, ↓reduceDIte]; simp [Fin.ext_iff]; omega
                simp [z, hs_lt3]
            have hmIdx_F : F_empQ P.q (fun r => mainSig P (xs r).1 mIdx) =
                if zt (π_op mIdx i) then 1 else 0 := by
              rw [(hnear mIdx).2, hmIdx_slot]; dsimp [z]; simp
            simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hzt_i : zt i = false
            · have hpure3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = true := by
                rw [hraw_eq 3]
                have h3 := (maskSlotDist_props hq (z i 3)).2.2 _ (by
                  intro h0; apply hJnz; unfold permTestJMask
                  exact Finset.prod_eq_zero (Finset.mem_univ i)
                    (Finset.prod_eq_zero (Finset.mem_univ 3) h0))
                have hzf : z i 3 = false := by simp [z, hzt_i]
                rw [hzf] at h3; exact h3
              simp only [hpure3, ↓reduceIte]
              by_cases hzt_m : zt (π_op mIdx i) = true
              · rw [hmIdx_F]; simp [hzt_m, hzt_i]
              · have hmf : zt (π_op mIdx i) = false := Bool.eq_false_iff.mpr hzt_m
                have hzero_F : F_empQ P.q (fun r => mainSig P (xs r).1 mIdx) = 0 := by
                  rw [hmIdx_F, hmf]; simp
                have hne1 : (0 : ℚ) ≠ 1 := by norm_num
                rw [hzero_F]; simp only [hne1, ↓reduceIte]
                have hneq_b : ¬ (i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i) := fun h =>
                  h.2 (hmf.trans hzt_i.symm)
                simp only [hneq_b, ↓reduceIte]
                have hinf_ge : ∀ j : Fin (9 ^ P.mWords), (0 : ℚ) ≤
                    psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j.1
                      (fun k => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩))
                      (fun ℓ => F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1, by
                        unfold CompilerParams.lSig; exact ℓ.2⟩)) := fun j => by
                  unfold psiPolyQ; dsimp only
                  have hread0 : ∀ u (hu : u < P.nOps) (k : Fin 3),
                      (if u = 0 then F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩)
                       else if h : 3 * (u - 1) + k.1 < 3 * (P.nOps - 1) + 1 then
                         F_empQ P.q (fun r => mainSig P (xs r).1 ⟨3 * (u - 1) + k.1, by
                           unfold CompilerParams.lSig; exact h⟩) else 0) = 0 := fun u hu k => by
                    rw [hread1 _ _ u hu k]; split_ifs with h1u
                    · exact hz_sig_lt _ (by
                        have : u - 1 ≤ P.nOps - 2 := by omega
                        have : k.1 ≤ 2 := by omega
                        unfold CompilerParams.lSig; omega)
                    · exact hz_raw012 k
                  have hacc : (0 : ℚ) ≤ 1 -
                      (if T.accept (colorMatchVec P.mWords j.1) then 1 else 0) := by
                    split_ifs <;> norm_num
                  have hword : ∑ r : Fin P.mWords, _ = 0 := Finset.sum_eq_zero (fun r _ => by
                    split_ifs <;> [rw [hread0 _ (wordNameIdx_lt T r.1) 0,
                        hz_raw012 0]; rfl] <;> norm_num)
                  have hrel0 : ∑ idx : Fin (opRelList T).length, _ =
                      0 := Finset.sum_eq_zero (fun idx _ => by
                    have hlt := opRelList_lt T ((opRelList T)[idx]) (List.getElem_mem idx.2)
                    rw [hread0 _ hlt.1 0, hread0 _ hlt.2.1 1, hread0 _ hlt.2.2 0,
                        hz_raw012 1]; norm_num)
                  have hdiag0 : ∑ u : Fin P.nOps, _ = 0 := Finset.sum_eq_zero (fun u _ => by
                    rw [hread0 u.1 u.2 0, hread0 u.1 u.2 2, hz_raw012 0, hz_raw012 2]; norm_num)
                  have hcol0 : ∑ rd : Fin P.mWords × Fin 3, _ =
                      0 := Finset.sum_eq_zero (fun rd _ => by
                    have hw := wordNameIdx_lt T rd.1.1
                    rw [hread0 _ hw 0, hread0 _ hw 1, hread0 _ hw 2, hz_raw012 0, hz_raw012 1,
                      hz_raw012 2]; norm_num)
                  linarith
                exact_mod_cast Finset.le_inf' _ _ (fun j _ => hinf_ge j)
            · have hzt_it : zt i = true := bool_eq_true_of_ne_false hzt_i
              have hnp3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
                rw [hraw_eq 3]
                have h3 := (maskSlotDist_props hq (z i 3)).2.2 _ (by
                  intro h0; apply hJnz; unfold permTestJMask
                  exact Finset.prod_eq_zero (Finset.mem_univ i)
                    (Finset.prod_eq_zero (Finset.mem_univ 3) h0))
                have hzt3 : z i 3 = true := by simp [z, hzt_it]
                rw [hzt3] at h3; by_contra hnt
                have hp := of_decide_eq_true (by simpa using hnt : isPureTuple P.q hq _ = true)
                have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
                linarith [(hV.1 hp).2.2, (hV.2.1 h3).2.2]
              simp only [hnp3, Bool.false_eq_true, ↓reduceIte]
              by_cases hzt_m : zt (π_op mIdx i) = false
              · -- Pure marker on Latin slot `3`: `findAffineDatum = none` -> `+K`
                have hnone : findAffineDatum P.q P.mWords (probeObservedMarker P xs) = none := by
                  unfold findAffineDatum
                  rw [List.find?_eq_none]; intro j hj
                  rw [List.any_eq_true]; rintro ⟨γ, hγ⟩
                  rw [decide_eq_true_eq]
                  -- Constant value `c0` across all `r` (up to `1` error from `η.1 mIdx`)
                  have h3 := (maskSlotDist_props hq (z i 3)).2.2 _ (by
                    intro h0; apply hJnz; unfold permTestJMask
                    exact Finset.prod_eq_zero (Finset.mem_univ i)
                      (Finset.prod_eq_zero (Finset.mem_univ 3) h0))
                  have hzt3 : z i 3 = true := by simp [z, hzt_it]
                  rw [hzt3] at h3
                  have h3_bij : Function.Bijective (fun r => Rq r i 3) :=
                    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨of_decide_eq_true h3, rfl⟩
                  have hmp : z (π_op mIdx i) (sigRawSlot P mIdx) = false := by
                    rw [hmIdx_slot]; simp [z, hzt_m]
                  have hmp_p := (maskSlotDist_props hq (z (π_op mIdx i) (sigRawSlot P mIdx))).2.2
                    _ (by intro h0; apply hJnz; unfold permTestJMask
                          exact Finset.prod_eq_zero (Finset.mem_univ _)
                            (Finset.prod_eq_zero (Finset.mem_univ _) h0))
                  rw [hmp] at hmp_p
                  have hc_const : ∀ r : Fin P.q, C2 (Rq r) PUnit.unit i mIdx =
                      C2 (Rq ⟨0, hq⟩) PUnit.unit i mIdx := fun r => by
                    dsimp [C2]; rw [(of_decide_eq_true hmp_p) r, (of_decide_eq_true hmp_p) ⟨0,
                        hq⟩]
                  let r_c : Fin P.q := match η.1 mIdx with | none => ⟨0, hq⟩ | some (r, _) => r
                  let t_err : Fin P.q := Rq r_c i 3
                  let c0 : ℕ := (C2 (Rq ⟨0, hq⟩) PUnit.unit i mIdx).1
                  have hc0_lt : c0 < P.q := (C2 (Rq ⟨0, hq⟩) PUnit.unit i mIdx).2
                  have hobs_c0 : ∀ t : Fin P.q, t ≠ t_err → probeObservedMarker P xs t.1 =
                      c0 := by
                    intro t ht
                    obtain ⟨r, hr⟩ := h3_bij.2 t
                    have hrc : r ≠ r_c := fun h => ht (by rw [← hr, h])
                    have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
                      intro r'; have := congrFun (hraw_eq 3) r'
                      dsimp at this; rw [this]; constructor <;> intro h
                      · exact h3_bij.1 (hr.symm ▸ Fin.ext h).symm
                      · subst h; rw [hr]
                    have hfind : (List.finRange P.q).find?
                        (fun r' => decide ((mainRaw P (xs r').1 3).1 = t.1)) = some r := by
                      rw [List.find?_eq_some_iff_append]; refine ⟨by simp [huniq r],
                        (List.finRange P.q).take r.1, (List.finRange P.q).drop (r.1 + 1),
                        ?_, fun r' hr' => ?_⟩
                      · have hget : (List.finRange P.q)[r.1]'(by simp) = r := by simp
                        rw [← List.take_append_getElem (List.finRange P.q) (by simp : r.1 < _),
                          hget]
                        simp [List.drop_eq_getElem_cons]
                      · have hlt : r'.1 < r.1 := by
                          have := List.mem_take_iff_getElem.mp hr'
                          rcases this with ⟨k, hk, hkr⟩; simp only [List.getElem_finRange] at hkr
                          omega
                        have hne' : r' ≠ r := fun h => by subst h; omega
                        simp [huniq r', hne']
                    unfold probeObservedMarker; rw [hfind]
                    have hsig_r : mainSig P (xs r).1 mIdx =
                        applyDisjointErr (fun r' => C2 (Rq r') PUnit.unit i mIdx) (η.1 mIdx) r :=
                      mainSig_mainIdxEncode P _ _ _ mIdx
                    rw [hsig_r]
                    cases hηm : η.1 mIdx with
                    | none => dsimp [applyDisjointErr]; exact congrArg Fin.val (hc_const r)
                    | some ra =>
                      have hne_ra : r ≠ ra.1 := by
                        intro h; apply hrc; rw [h]; dsimp [r_c]; rw [hηm]
                      dsimp [applyDisjointErr]; simp only [hne_ra, ↓reduceIte]
                      exact congrArg Fin.val (hc_const r)
                  let S := Finset.univ.filter (fun t : Fin P.q =>
                    affineMarker P.q j γ t.1 = probeObservedMarker P xs t.1)
                  have hS_le : S.card ≤ 2 := by
                    have h1 : (S.erase t_err).card ≤
                        1 := Finset.card_le_one.mpr (fun t1 ht1 t2 ht2 => by
                      have h1m := Finset.mem_erase.mp ht1; have h2m := Finset.mem_erase.mp ht2
                      have ha1 := (Finset.mem_filter.mp h1m.2).2
                      have ha2 := (Finset.mem_filter.mp h2m.2).2
                      rw [hobs_c0 t1 h1m.1] at ha1; rw [hobs_c0 t2 h2m.1] at ha2
                      exact haff_inj j γ (Fin.ext (ha1.trans ha2.symm)))
                    have hsub : S ⊆ insert t_err (S.erase t_err) := fun t ht => by
                      by_cases hte : t = t_err
                      · exact Finset.mem_insert_self _ _
                      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hte, ht⟩)
                    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _
                        _) (by omega))
                  have hlen_eq : ((List.range P.q).filter (fun t =>
                      affineMarker P.q j γ t = probeObservedMarker P xs t)).length ≤ S.card := by
                    have hmem : ∀ t ∈ (List.range P.q).filter (fun t =>
                        affineMarker P.q j γ t = probeObservedMarker P xs t),
                        ∃ h : t < P.q, (⟨t, h⟩ : Fin P.q) ∈ S := fun t ht => by
                      have hm := List.mem_filter.mp ht
                      exact ⟨List.mem_range.mp hm.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        of_decide_eq_true hm.2⟩⟩
                    have hnd : ((List.range P.q).filter (fun t =>
                        affineMarker P.q j γ t = probeObservedMarker P xs t)).Nodup :=
                      List.Nodup.filter _ List.nodup_range
                    rw [← List.card_toFinset]
                    have hsub2 : ((List.range P.q).filter (fun t =>
                        affineMarker P.q j γ t = probeObservedMarker P xs t)).toFinset ⊆
                        S.image Fin.val := fun t ht => by
                      have hm := List.mem_toFinset.mp ht
                      obtain ⟨hlt, hms⟩ := hmem t hm
                      exact Finset.mem_image.mpr ⟨⟨t, hlt⟩, hms, rfl⟩
                    exact le_trans (Finset.card_le_card hsub2) Finset.card_image_le
                  omega
                rw [hnone]; split_ifs <;> simp
              · have hmt : zt (π_op mIdx i) = true := bool_eq_true_of_ne_false hzt_m
                have hneq_b : ¬ (i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i) := fun h =>
                  h.2 (hmt.trans hzt_it.symm)
                simp only [hneq_b, ↓reduceIte]
                cases findAffineDatum P.q P.mWords (probeObservedMarker P xs) with
                | none => positivity
                | some j =>
                  unfold psiPolyQ; dsimp only
                  have hread0 : ∀ u (hu : u < P.nOps) (k : Fin 3), _ = (0 : ℚ) := fun u hu k => by
                    rw [hread1 _ _ u hu k]; split_ifs with h1u
                    · exact hz_sig_lt _ (by
                        have : u - 1 ≤ P.nOps - 2 := by omega
                        have : k.1 ≤ 2 := by omega
                        unfold CompilerParams.lSig; omega)
                    · exact hz_raw012 k
                  have hacc : (0 : ℚ) ≤ 1 -
                      (if T.accept (colorMatchVec P.mWords j) then 1 else 0) := by
                    split_ifs <;> norm_num
                  have hword : ∑ r : Fin P.mWords, _ = 0 := Finset.sum_eq_zero (fun r _ => by
                    split_ifs <;> [rw [hread0 _ (wordNameIdx_lt T r.1) 0,
                        hz_raw012 0]; rfl] <;> norm_num)
                  have hrel0 : ∑ idx : Fin (opRelList T).length, _ =
                      0 := Finset.sum_eq_zero (fun idx _ => by
                    have hlt := opRelList_lt T ((opRelList T)[idx]) (List.getElem_mem idx.2)
                    rw [hread0 _ hlt.1 0, hread0 _ hlt.2.1 1, hread0 _ hlt.2.2 0,
                        hz_raw012 1]; norm_num)
                  have hdiag0 : ∑ u : Fin P.nOps, _ = 0 := Finset.sum_eq_zero (fun u _ => by
                    rw [hread0 u.1 u.2 0, hread0 u.1 u.2 2, hz_raw012 0, hz_raw012 2]; norm_num)
                  have hcol0 : ∑ rd : Fin P.mWords × Fin 3, _ =
                      0 := Finset.sum_eq_zero (fun rd _ => by
                    have hw := wordNameIdx_lt T rd.1.1
                    rw [hread0 _ hw 0, hread0 _ hw 1, hread0 _ hw 2, hz_raw012 0, hz_raw012 1,
                      hz_raw012 2]; norm_num)
                  exact_mod_cast (by linarith : (0 : ℚ) ≤ _)
          calc
            _ = ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
                  (if i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) := by
                rw [← Finset.sum_mul, hpn.2, one_mul]
            _ ≤ _ := Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left (hpt_η η) (hpn.1 η))
        have hsum_i := Finset.sum_le_sum (fun i _ => hpsi_i i)
        have hfil : ∑ i : Fin n_len, (if i ∈ B_m_moved ∧
            zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) =
            (P.K : ℝ) * ∑ i ∈ B_m_moved, (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ B_m_moved)]
          have h0 : ∑ i ∈ Finset.univ \ B_m_moved,
              (if i ∈ B_m_moved ∧ zt (π_op mIdx i) ≠ zt i then (P.K : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_sdiff.mp hi).2])
          rw [h0, zero_add, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i hi => by simp [hi]; split_ifs <;> ring)
        rw [hfil] at hsum_i
        have hm := mul_le_mul_of_nonneg_left hsum_i heps_pos.le
        linarith
      have havg : (P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved,
          (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) ≤ (n_len : ℝ) * (m2 : ℝ) * e0 := by
        calc
          _ = ∑ Rq, permTestJMask P z Rq * ∑ sq : Fin P.q → PUnit, (∏ _r, (1 : ℝ)) *
                ((P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved,
                  (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0)) := by
              simp [hz_valid.1.2]
          _ ≤ ∑ Rq, permTestJMask P z Rq * ∑ sq : Fin P.q → PUnit, (∏ _r, (1 : ℝ)) *
                ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
                  ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
                    (fun ℓ r => C2 (Rq r) PUnit.unit i ℓ) η) : ℝ) -
                    ((P.B : ℝ) + permTestDs P)) :=
              Finset.sum_le_sum (fun Rq _ => by
                by_cases hJnz : permTestJMask P z Rq = 0
                · simp [hJnz]
                · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ =>
                    mul_le_mul_of_nonneg_left (hpt_Rq Rq hJnz) (by simp))) (hz_valid.1.1 Rq))
          _ ≤ (n_len : ℝ) * (m2 : ℝ) * e0 := hM2_z
      exact havg
    -- Average `hzt_pt` over `zt : Fin n_len → Bool`: each `i ∈ B_m_moved` flips w.p. `1/2`!
    have havg_zt : (P.eps : ℝ) * (P.K : ℝ) * ((1 / 2 : ℝ) * (B_m_moved.card : ℝ)) ≤
        (n_len : ℝ) * (m2 : ℝ) * e0 := by
      have hsum_zt := Finset.sum_le_sum (fun zt _ => mul_le_mul_of_nonneg_left (hzt_pt zt)
          (hpZt.1 zt))
      have hrhs : ∑ zt : Fin n_len → Bool, pZt zt * ((n_len : ℝ) * (m2 : ℝ) * e0) =
          (n_len : ℝ) * (m2 : ℝ) * e0 := by rw [← Finset.sum_mul, hpZt.2, one_mul]
      have hlhs_eq : ∑ zt : Fin n_len → Bool, pZt zt * ((P.eps : ℝ) * (P.K : ℝ) *
          ∑ i ∈ B_m_moved, (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0)) =
          (P.eps : ℝ) * (P.K : ℝ) * ∑ i ∈ B_m_moved, ∑ zt : Fin n_len → Bool,
            pZt zt * (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) := by
        simp_rw [mul_left_comm (pZt _), ← Finset.mul_sum]; congr 1
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      have hi_half : ∀ i ∈ B_m_moved, (∑ zt : Fin n_len → Bool,
          pZt zt * (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0)) = 1 / 2 := fun i hi => by
        have hne : π_op mIdx i ≠ i := (Finset.mem_filter.mp hi).2
        let eFlip : (Fin n_len → Bool) ≃ (Fin n_len → Bool) :=
          { toFun := fun zt => Function.update zt i (!(zt i))
            invFun := fun zt => Function.update zt i (!(zt i))
            left_inv := fun zt => by ext j; by_cases hj : j = i <;> simp [hj]
            right_inv := fun zt => by ext j; by_cases hj : j = i <;> simp [hj] }
        have hcompl : (∑ zt : Fin n_len → Bool, pZt zt *
            (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0)) +
            (∑ zt : Fin n_len → Bool, pZt zt *
              (if eFlip zt (π_op mIdx i) ≠ eFlip zt i then (1 : ℝ) else 0)) = 1 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ zt : Fin n_len → Bool,
              pZt zt * (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) +
              pZt zt * (if eFlip zt (π_op mIdx i) ≠ eFlip zt i then (1 : ℝ) else 0) = pZt zt := by
            intro zt; dsimp [eFlip]
            rw [Function.update_of_ne hne, Function.update_self]
            cases zt (π_op mIdx i) <;> cases zt i <;> simp
          simp_rw [h1, hpZt.2]
        have heq_f : (∑ zt : Fin n_len → Bool, pZt zt *
            (if eFlip zt (π_op mIdx i) ≠ eFlip zt i then (1 : ℝ) else 0)) =
            ∑ zt : Fin n_len → Bool, pZt zt *
              (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) := by
          rw [← Equiv.sum_comp eFlip]
          refine Finset.sum_congr rfl (fun zt _ => by simp [pZt, eFlip.apply_symm_apply])
        linarith
      rw [hlhs_eq] at hsum_zt; rw [hrhs] at hsum_zt
      have hsum_h : ∑ i ∈ B_m_moved, ∑ zt : Fin n_len → Bool,
          pZt zt * (if zt (π_op mIdx i) ≠ zt i then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) * (B_m_moved.card : ℝ) := by
        rw [Finset.sum_congr rfl hi_half, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum_h] at hsum_zt; exact hsum_zt
    have hmul_inv := mul_le_mul_of_nonneg_left havg_zt (le_of_lt (mul_pos hepsInv_pos (by
        norm_num : (0 : ℝ) < 2)))
    have hK_ge : (1 : ℝ) ≤ (P.K : ℝ) := hK_ge1
    have hrew : (P.epsInv : ℝ) * 2 * ((P.eps : ℝ) * (P.K : ℝ) * ((1 / 2 : ℝ) *
        (B_m_moved.card : ℝ))) =
        (P.K : ℝ) * (B_m_moved.card : ℝ) := by
      rw [mul_assoc (P.epsInv : ℝ) 2 _, mul_comm (P.eps : ℝ) (P.K : ℝ)]
      have : (P.epsInv : ℝ) * (P.eps : ℝ) = 1 := by rw [mul_comm]; exact heps_inv
      calc (P.epsInv : ℝ) * (2 * ((P.K : ℝ) * (P.eps : ℝ) * ((1 / 2 : ℝ) * (B_m_moved.card : ℝ))))
          = ((P.epsInv : ℝ) * (P.eps : ℝ)) * (2 * (1 / 2 : ℝ)) * (P.K : ℝ) *
              (B_m_moved.card : ℝ) := by ring
        _ = _ := by rw [this]; ring
    rw [hrew] at hmul_inv
    have hle_K : (B_m_moved.card : ℝ) ≤ (P.K : ℝ) * (B_m_moved.card : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (B_m_moved.card : ℝ) from Nat.cast_nonneg _]
    linarith
  exact hBm_card

private lemma permTest_soundness_step4 (T : PermTest) (P : CompilerParams)
    (hm : P.mWords = T.words.length) (hn : P.nOps = totalOps T)
    (hr : P.numRels = (opRelList T).length) (hq : 0 < P.q) (hq32 : 32 ≤ P.q)
    (n_len : ℕ) (hn_pos : 0 < n_len) (m4 : ℕ) (e0 : ℝ) (he0_nn : 0 ≤ e0)
    (π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len))
    (σ4 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q))
    (mIdx : Fin P.lSig) (hmIdx_slot : sigRawSlot P mIdx = 3) (hπ3_mIdx : π_op3 mIdx = 1)
    (j_i γ_i : Fin n_len → ℕ) (hjγ_lt : ∀ i, j_i i < 9 ^ P.mWords ∧ γ_i i < P.q)
    (hσ4_mIdx : ∀ i t, (σ4 i mIdx t).1 = affineMarker P.q (j_i i) (γ_i i) t.1)
    (hM4_probe : ∀ J, IsValidProbeRawJoint P n_len J →
      probeEq44LHS T P n_len ⟨PUnit, ptPUnitDist, ptHpUnit,
        fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))⟩ J ≤
        (n_len : ℝ) * (m4 : ℝ) * e0) :
    ∃ M_fin : FinitePermModel T,
      1 - (acceptanceFrac T M_fin : ℝ) ≤
        (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
          ((m4 : ℝ) * (P.epsInv : ℝ) * e0) := by
  classical
  have heps_pos : 0 < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
  have hepsInv_pos : 0 < (P.epsInv : ℝ) := by exact_mod_cast P.epsInv_pos
  have heps_inv : (P.eps : ℝ) * (P.epsInv : ℝ) = 1 := by
    unfold CompilerParams.eps; push_cast; exact one_div_mul_cancel hepsInv_pos.ne'
  have hnear_PL := permTest_near_PL P hq
  have hread1 := permTest_read1 P
  have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
  have hM2_signal0 := permTest_M2_signal0 T P hq n_len
  have haff_unique := permTest_aff_unique P hq
  let C4 : Word (Fin 4 → Fin P.q) n_len → PUnit → Fin n_len → Fin P.lSig → Fin P.q :=
    fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
  let M4 : ForcedCenterModel T P n_len := ⟨PUnit, ptPUnitDist, ptHpUnit, C4⟩
  -- Step 4 (§5.4): Bit-column tests `D_fail + Z(z0) + C(z0, z1, z2) ≤ n_len * ν`
  let ν : ℝ := (m4 : ℝ) * (P.epsInv : ℝ) * e0
  have hν_nn : 0 ≤ ν := by positivity
  let π_op0 : ℕ → Fin 3 → Equiv.Perm (Fin n_len) := fun u k =>
    if h : 1 ≤ u ∧ 3 * (u - 1) + k.1 < P.lSig - 1 then
      π_op3 ⟨3 * (u - 1) + k.1, by omega⟩
    else 1
  let zBool (b : Bool) : ℝ := if b then 1 else 0
  let zBoolQ (b : Bool) : ℚ := if b then 1 else 0
  let D_fail_set : Finset (Fin n_len) := Finset.univ.filter (fun i =>
    T.accept (colorMatchVec P.mWords (j_i i)) = false)
  let D_fail : ℝ := (D_fail_set.card : ℝ)
  let Z_fn (z0 : Fin n_len → Bool) : ℝ := ∑ i : Fin n_len, ∑ r : Fin P.mWords,
    if colorMatchBit (j_i i) r.1 then
      (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 i)) - zBool (z0 i)) ^ 2 else 0
  let C_fn (z0 z1 z2 : Fin n_len → Bool) : ℝ :=
    let rd := fun (u : ℕ) (k : Fin 3) (i : Fin n_len) =>
      match k with
      | 0 => zBool (z0 (π_op0 u 0 i))
      | 1 => zBool (z1 (π_op0 u 1 i))
      | 2 => zBool (z2 (π_op0 u 2 i))
    ∑ i : Fin n_len,
      ((∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
          (rd (opRelList T)[idx].1 0 i * rd (opRelList T)[idx].2.1 1 i -
            rd (opRelList T)[idx].2.2 0 i * rd 0 1 i)) +
       (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
          (rd u.1 0 i * rd u.1 2 i - rd 0 0 i * rd 0 2 i)) +
       (∑ rc : Fin P.mWords × Fin 3,
          let p := colorPairAt (j_i i) rc.1.1
          let bEq : ℝ := if p.2 = rc.2 then 1 else 0
          let cEq : ℝ := if p.1 = rc.2 then 1 else 0
          ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
            (bEq * rd (wordNameIdx T rc.1.1) 0 i *
                (rd (wordNameIdx T rc.1.1) 1 i - rd (wordNameIdx T rc.1.1) 2 i) -
              cEq * rd 0 0 i * (rd 0 1 i - rd 0 2 i))))
  have hDZ_C_le : ∀ z0 z1 z2 : Fin n_len → Bool,
      D_fail + Z_fn z0 + C_fn z0 z1 z2 ≤ (n_len : ℝ) * ν := by
    intro z0 z1 z2
    let z : Fin n_len → Fin 4 → Bool := fun i s =>
      if s = 0 then z0 i else if s = 1 then z1 i else if s = 2 then z2 i else true
    have hz_valid := permTestJMask_valid P z
    have hM4_z := hM4_probe (permTestJMask P z) hz_valid
    have hpt_Rq : ∀ Rq (hJnz : permTestJMask P z Rq ≠ 0),
        (P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2) ≤
        ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C4 (Rq r) PUnit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P)) := by
      intro Rq hJnz
      have hraw_v := hz_valid.2.2 Rq hJnz
      have hsig0 := hM2_signal0 (fun i ℓ => (π_op3 ℓ i, sigRawSlot P ℓ)) σ4 π_op3
        (fun _ _ => rfl) z Rq hJnz
      have hprob_sum : (∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C4 (Rq r) PUnit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
          (P.eps : ℝ) * ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C4 (Rq r) PUnit.unit i ℓ) η) : ℝ) := by
        simp_rw [(probeHeightQ_disjoint_err_lower T P hm hn hr (fun r => Rq r i)
          (fun ℓ r => C4 (Rq r) PUnit.unit i ℓ) (hraw_v _)).2.1, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        rw [hsig0, zero_add]
      rw [hprob_sum]; refine mul_le_mul_of_nonneg_left ?_ heps_pos.le
      have hpsi_eq : ∀ (i : Fin n_len) (η : ProbeNoiseSpace P),
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C4 (Rq r) PUnit.unit i ℓ) η) : ℝ) =
          (if i ∈ D_fail_set then (1 : ℝ) else 0) +
          (∑ r : Fin P.mWords, if colorMatchBit (j_i i) r.1 then
            (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 i)) - zBool (z0 i)) ^ 2 else 0) +
          ((∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) * _) +
           (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) * _) +
           (∑ rc : Fin P.mWords × Fin 3, _)) := by
        intro i η
        unfold probePsiQ
        set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C4 (Rq r) PUnit.unit i ℓ) η
        have hnear : ∀ ℓ : Fin P.lSig,
            isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
            F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) =
              if z (π_op3 ℓ i) (sigRawSlot P ℓ) then 1 else 0 := fun ℓ => by
          have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
              applyDisjointErr (fun r => C4 (Rq r) PUnit.unit i ℓ) (η.1 ℓ) := by
            ext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
          have hdet := hdet_sig_eval (fun i ℓ => (π_op3 ℓ i, sigRawSlot P ℓ)) σ4 z Rq hJnz i ℓ
          rw [hsig_eq]
          have hpl := hnear_PL _ (η.1 ℓ) hdet.1
          rw [hdet.2.1] at hpl; exact hpl
        have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
            isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
          rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
        have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
          intro s; ext r; exact mainRaw_mainIdxEncode P _ _ _ s
        have hz_raw_eq : ∀ k : Fin 3,
            F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩) =
            zBoolQ (z i ⟨k.1, by omega⟩) := fun k => by
          rw [hraw_eq]
          have hk := (maskSlotDist_props hq (z i ⟨k.1, by omega⟩)).2.2 _ (by
            intro h0; apply hJnz; unfold permTestJMask
            exact Finset.prod_eq_zero (Finset.mem_univ i)
              (Finset.prod_eq_zero (Finset.mem_univ ⟨k.1, by omega⟩) h0))
          cases hz_k : z i ⟨k.1, by omega⟩ <;> simp only [hz_k, ↓reduceIte,
              Bool.false_eq_true] at hk
          · simp [zBoolQ, hz_k, ((V_empQ_pure_latin_and_err hq32 _).1 hk).2.2]
          · simp [zBoolQ, hz_k, ((V_empQ_pure_latin_and_err hq32 _).2.1 hk).2.2]
        have hlat3 : isLatinTuple P.q (fun r => Rq r i 3) = true :=
          (maskSlotDist_props hq true).2.2 _ (by
            intro h0; apply hJnz; unfold permTestJMask
            exact Finset.prod_eq_zero (Finset.mem_univ i)
              (Finset.prod_eq_zero (Finset.mem_univ 3) (by simpa [z] using h0)))
        have h3_bij : Function.Bijective (fun r => Rq r i 3) :=
          (Fintype.bijective_iff_surjective_and_card _).mpr ⟨of_decide_eq_true hlat3, rfl⟩
        have hnp3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
          rw [hraw_eq 3]; by_contra hnt
          have hp := of_decide_eq_true (by simpa using hnt : isPureTuple P.q hq _ = true)
          have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
          linarith [(hV.1 hp).2.2, (hV.2.1 hlat3).2.2]
        -- FindAffineDatum returns `some (j_i i)` even with 1 error!
        have hfind_j : findAffineDatum P.q P.mWords (probeObservedMarker P xs) =
            some (j_i i) := by
          have hagree_ge : P.q - 1 ≤ (Finset.univ.filter (fun t : Fin P.q =>
              affineMarker P.q (j_i i) (γ_i i) t.1 = probeObservedMarker P xs t.1)).card := by
            let r_c : Fin P.q := match η.1 mIdx with | none => ⟨0, hq⟩ | some (r, _) => r
            let t_err : Fin P.q := Rq r_c i 3
            have hobs : ∀ t : Fin P.q, t ≠ t_err →
                probeObservedMarker P xs t.1 = affineMarker P.q (j_i i) (γ_i i) t.1 := by
              intro t ht; obtain ⟨r, hr⟩ := h3_bij.2 t
              have hrc : r ≠ r_c := fun h => ht (by rw [← hr, h])
              have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
                intro r'; have := congrFun (hraw_eq 3) r'
                dsimp at this; rw [this]; constructor <;> intro h
                · exact h3_bij.1 (hr.symm ▸ Fin.ext h).symm
                · subst h; rw [hr]
              have hfind : (List.finRange P.q).find?
                  (fun r' => decide ((mainRaw P (xs r').1 3).1 = t.1)) = some r := by
                rw [List.find?_eq_some_iff_append]; refine ⟨by simp [huniq r],
                  (List.finRange P.q).take r.1, (List.finRange P.q).drop (r.1 + 1), ?_,
                      fun r' hr' => ?_⟩
                · have hget : (List.finRange P.q)[r.1]'(by simp) = r := by simp
                  rw [← List.take_append_getElem (List.finRange P.q) (by simp : r.1 < _), hget]
                  simp [List.drop_eq_getElem_cons]
                · have hlt : r'.1 < r.1 := by
                    rcases List.mem_take_iff_getElem.mp hr' with ⟨k, hk, hkr⟩
                    simp only [List.getElem_finRange] at hkr; omega
                  have hne' : r' ≠ r := fun h => by subst h; omega
                  simp [huniq r', hne']
              unfold probeObservedMarker; rw [hfind]
              have hsig_r : mainSig P (xs r).1 mIdx =
                  applyDisjointErr (fun r' => C4 (Rq r') PUnit.unit i mIdx) (η.1 mIdx) r :=
                mainSig_mainIdxEncode P _ _ _ mIdx
              rw [hsig_r]
              have hc4 : (C4 (Rq r) PUnit.unit i mIdx).1 =
                  affineMarker P.q (j_i i) (γ_i i) t.1 := by
                dsimp [C4]
                rw [hπ3_mIdx, Equiv.Perm.coe_one, id_eq, hmIdx_slot, hr]
                exact hσ4_mIdx i t
              cases hηm : η.1 mIdx with
              | none => dsimp [applyDisjointErr]; exact hc4
              | some ra =>
                have hne_ra : r ≠ ra.1 := fun h => hrc (by rw [h]; dsimp [r_c]; rw [hηm])
                dsimp [applyDisjointErr]; simp only [hne_ra, ↓reduceIte]; exact hc4
            have hsub : Finset.univ.erase t_err ⊆ Finset.univ.filter (fun t : Fin P.q =>
                affineMarker P.q (j_i i) (γ_i i) t.1 =
                    probeObservedMarker P xs t.1) := fun t ht =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hobs t (Finset.mem_erase.mp ht).1).symm⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hc; exact hc
          have hno_other : ∀ j' < 9 ^ P.mWords, j' ≠ j_i i → ∀ γ' < P.q,
              ((List.range P.q).filter (fun t =>
                affineMarker P.q j' γ' t = probeObservedMarker P xs t)).length < P.q - 1 := by
            intro j' hj' hne γ' hγ'
            let r_c : Fin P.q := match η.1 mIdx with | none => ⟨0, hq⟩ | some (r, _) => r
            let t_err : Fin P.q := Rq r_c i 3
            have hobs : ∀ t : Fin P.q, t ≠ t_err →
                probeObservedMarker P xs t.1 = affineMarker P.q (j_i i) (γ_i i) t.1 := by
              intro t ht; obtain ⟨r, hr⟩ := h3_bij.2 t
              have hrc : r ≠ r_c := fun h => ht (by rw [← hr, h])
              have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
                intro r'; have := congrFun (hraw_eq 3) r'
                dsimp at this; rw [this]; constructor <;> intro h
                · exact h3_bij.1 (hr.symm ▸ Fin.ext h).symm
                · subst h; rw [hr]
              have hfind : (List.finRange P.q).find?
                  (fun r' => decide ((mainRaw P (xs r').1 3).1 = t.1)) = some r := by
                rw [List.find?_eq_some_iff_append]; refine ⟨by simp [huniq r],
                  (List.finRange P.q).take r.1, (List.finRange P.q).drop (r.1 + 1), ?_,
                      fun r' hr' => ?_⟩
                · have hget : (List.finRange P.q)[r.1]'(by simp) = r := by simp
                  rw [← List.take_append_getElem (List.finRange P.q) (by simp : r.1 < _), hget]
                  simp [List.drop_eq_getElem_cons]
                · have hlt : r'.1 < r.1 := by
                    rcases List.mem_take_iff_getElem.mp hr' with ⟨k, hk, hkr⟩
                    simp only [List.getElem_finRange] at hkr; omega
                  have hne' : r' ≠ r := fun h => by subst h; omega
                  simp [huniq r', hne']
              unfold probeObservedMarker; rw [hfind]
              have hsig_r : mainSig P (xs r).1 mIdx =
                  applyDisjointErr (fun r' => C4 (Rq r') PUnit.unit i mIdx) (η.1 mIdx) r :=
                mainSig_mainIdxEncode P _ _ _ mIdx
              rw [hsig_r]
              have hc4 : (C4 (Rq r) PUnit.unit i mIdx).1 =
                  affineMarker P.q (j_i i) (γ_i i) t.1 := by
                dsimp [C4]
                rw [hπ3_mIdx, Equiv.Perm.coe_one, id_eq, hmIdx_slot, hr]
                exact hσ4_mIdx i t
              cases hηm : η.1 mIdx with
              | none => dsimp [applyDisjointErr]; exact hc4
              | some ra =>
                have hne_ra : r ≠ ra.1 := fun h => hrc (by rw [h]; dsimp [r_c]; rw [hηm])
                dsimp [applyDisjointErr]; simp only [hne_ra, ↓reduceIte]; exact hc4
            let S' := Finset.univ.filter (fun t : Fin P.q =>
              affineMarker P.q j' γ' t.1 = probeObservedMarker P xs t.1)
            have hS'_le : S'.card ≤ P.q / 2 + 1 := by
              have hsub : S'.erase t_err ⊆ Finset.univ.filter (fun t : Fin P.q =>
                  affineMarker P.q j' γ' t.1 =
                      affineMarker P.q (j_i i) (γ_i i) t.1) := fun t ht => by
                have hm := Finset.mem_erase.mp ht
                have hf := (Finset.mem_filter.mp hm.2).2
                rw [hobs t hm.1] at hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
              have hc1 := le_trans (Finset.card_le_card hsub)
                (haff_unique j' (j_i i) γ' (γ_i i) hj' (hjγ_lt i).1 hne)
              have hsub2 : S' ⊆ insert t_err (S'.erase t_err) := fun t ht => by
                by_cases hte : t = t_err
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hte, ht⟩)
              exact le_trans (Finset.card_le_card hsub2) (le_trans (Finset.card_insert_le _ _)
                  (by omega))
            have hlen_le : ((List.range P.q).filter (fun t =>
                affineMarker P.q j' γ' t = probeObservedMarker P xs t)).length ≤ S'.card := by
              rw [← List.card_toFinset]
              have hsub2 : ((List.range P.q).filter (fun t =>
                  affineMarker P.q j' γ' t = probeObservedMarker P xs t)).toFinset ⊆
                  S'.image Fin.val := fun t ht => by
                have hm := List.mem_filter.mp (List.mem_toFinset.mp ht)
                have hlt := List.mem_range.mp hm.1
                exact Finset.mem_image.mpr ⟨⟨t, hlt⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, of_decide_eq_true hm.2⟩, rfl⟩
              exact le_trans (Finset.card_le_card hsub2) Finset.card_image_le
            omega
          unfold findAffineDatum
          have hmem_range : j_i i ∈ List.range (9 ^ P.mWords) := List.mem_range.mpr (hjγ_lt i).1
          have hmatch : (List.range P.q).any (fun γ => decide (P.q - 1 ≤
              ((List.range P.q).filter (fun t =>
                affineMarker P.q (j_i i) γ t = probeObservedMarker P xs t)).length)) = true := by
            rw [List.any_eq_true]; refine ⟨γ_i i, List.mem_range.mpr (hjγ_lt i).2, ?_⟩
            rw [decide_eq_true_eq]
            have hsub : (Finset.univ.filter (fun t : Fin P.q =>
                affineMarker P.q (j_i i) (γ_i i) t.1 =
                    probeObservedMarker P xs t.1)).image Fin.val ⊆
                ((List.range P.q).filter (fun t =>
                  affineMarker P.q (j_i i) (γ_i i) t = probeObservedMarker P xs t)).toFinset := by
              intro t ht; obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
              exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr t'.2,
                decide_eq_true (Finset.mem_filter.mp ht').2⟩)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ Fin.val_injective, List.card_toFinset] at hc
            exact le_trans hagree_ge hc
          rw [List.find?_eq_some_iff_append]
          refine ⟨hmatch, (List.range (9 ^ P.mWords)).take (j_i i),
            (List.range (9 ^ P.mWords)).drop (j_i i + 1), ?_, fun j' hj' => ?_⟩
          · have hget : (List.range (9 ^ P.mWords))[j_i i]'(by simp [(hjγ_lt i).1]) =
                j_i i := by simp
            rw [← List.take_append_getElem (List.range (9 ^ P.mWords)) (by simp [(hjγ_lt i).1]),
                hget]
            simp [List.drop_eq_getElem_cons]
          · rw [List.any_eq_true]; rintro ⟨γ', hγ', hlen⟩
            have hlt : j' < j_i i := by
              rcases List.mem_take_iff_getElem.mp hj' with ⟨k, hk, hkj⟩
              simp only [List.getElem_range] at hkj; omega
            have hbad := hno_other j' (lt_trans hlt (hjγ_lt i).1) hlt.ne γ' (List.mem_range.mp
                hγ')
            have hge := of_decide_eq_true hlen; omega
        simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnp3, hfind_j]
        unfold psiPolyQ; dsimp only
        have hread_eq : ∀ u (hu : u < P.nOps) (k : Fin 3),
            (if u = 0 then F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩)
             else if h : 3 * (u - 1) + k.1 < 3 * (P.nOps - 1) + 1 then
               F_empQ P.q (fun r => mainSig P (xs r).1 ⟨3 * (u - 1) + k.1, by
                 unfold CompilerParams.lSig; exact h⟩) else 0) =
            zBoolQ (match k with
              | 0 => z0 (π_op0 u 0 i)
              | 1 => z1 (π_op0 u 1 i)
              | 2 => z2 (π_op0 u 2 i)) := fun u hu k => by
          rw [hread1 _ _ u hu k]; split_ifs with h1u
          · have hlt_m : 3 * (u - 1) + k.1 < P.lSig - 1 := by
              have : u - 1 ≤ P.nOps - 2 := by omega
              have : k.1 ≤ 2 := by omega
              unfold CompilerParams.lSig; omega
            have hℓ_eq := (hnear ⟨3 * (u - 1) + k.1, by unfold CompilerParams.lSig; omega⟩).2
            have hs_eq : sigRawSlot P ⟨3 * (u - 1) + k.1, by unfold CompilerParams.lSig; omega⟩ =
                ⟨k.1, by omega⟩ := by
              unfold sigRawSlot; simp only [hlt_m, ↓reduceDIte]
              ext; dsimp; omega
            rw [hℓ_eq, hs_eq]
            have hπ_eq : π_op0 u k i = π_op3 ⟨3 * (u - 1) + k.1, by
                unfold CompilerParams.lSig; omega⟩ i := by
              dsimp [π_op0]; simp [h1u, hlt_m]
            rw [hπ_eq]; fin_cases k <;> simp [z, zBoolQ]
          · rw [hz_raw_eq k]
            have hπ0 : π_op0 u k i = i := by
              have hu0 : u = 0 := by omega
              subst hu0; simp [π_op0]
            rw [hπ0]; fin_cases k <;> simp [z, zBoolQ]
        have hpsi_eq_Q : probePsiQ T P xs =
            (if i ∈ D_fail_set then (1 : ℚ) else 0) +
            (∑ r : Fin P.mWords, if colorMatchBit (j_i i) r.1 then
              (zBoolQ (z0 (π_op0 (wordNameIdx T r.1) 0 i)) - zBoolQ (z0 i)) ^ 2 else 0) +
            ((∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℚ) *
                (zBoolQ (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
                    zBoolQ (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
                  zBoolQ (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBoolQ (z1 i))) +
             (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℚ) *
                (zBoolQ (z0 (π_op0 u.1 0 i)) * zBoolQ (z2 (π_op0 u.1 2 i)) -
                  zBoolQ (z0 i) * zBoolQ (z2 i))) +
             (∑ rc : Fin P.mWords × Fin 3,
                let p := colorPairAt (j_i i) rc.1.1
                let bEq : ℚ := if p.2 = rc.2 then 1 else 0
                let cEq : ℚ := if p.1 = rc.2 then 1 else 0
                ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℚ) *
                  (bEq * zBoolQ (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                      (zBoolQ (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) -
                        zBoolQ (z2 (π_op0 (wordNameIdx T rc.1.1) 2 i))) -
                    cEq * zBoolQ (z0 i) * (zBoolQ (z1 i) - zBoolQ (z2 i))))) := by
          unfold psiPolyQ; dsimp only
          have h0_eq : ∀ k : Fin 3, F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩) =
              zBoolQ (match k with | 0 => z0 i | 1 => z1 i | 2 => z2 i) := fun k => by
            rw [hz_raw_eq k]; fin_cases k <;> simp [z]
          have hacc : (1 - if T.accept (colorMatchVec P.mWords (j_i i)) then (1 : ℚ) else 0) =
              if i ∈ D_fail_set then 1 else 0 := by
            by_cases ha : T.accept (colorMatchVec P.mWords (j_i i)) = true <;>
              simp [D_fail_set, ha]
          rw [hacc]
          congr 1; congr 1
          · congr 1; refine Finset.sum_congr rfl (fun r _ => ?_)
            by_cases hb : colorMatchBit (j_i i) r.1
            · simp only [hb, ↓reduceIte]; rw [hread_eq _ (wordNameIdx_lt T r.1) 0, h0_eq 0]
            · simp [hb]
          · congr 1
            · congr 1
              · refine Finset.sum_congr rfl (fun idx _ => ?_)
                have hlt := opRelList_lt T ((opRelList T)[idx]) (List.getElem_mem idx.2)
                rw [hread_eq _ hlt.1 0, hread_eq _ hlt.2.1 1, hread_eq _ hlt.2.2 0, h0_eq 1]
              · refine Finset.sum_congr rfl (fun u _ => ?_)
                rw [hread_eq u.1 u.2 0, hread_eq u.1 u.2 2, h0_eq 0, h0_eq 2]
            · refine Finset.sum_congr rfl (fun rc _ => ?_)
              have hw := wordNameIdx_lt T rc.1.1
              rw [hread_eq _ hw 0, hread_eq _ hw 1, hread_eq _ hw 2, h0_eq 0, h0_eq 1, h0_eq 2]
        rw [hpsi_eq_Q]
        have hz_cast : ∀ b : Bool, ((zBoolQ b : ℚ) : ℝ) = zBool b := fun b => by
          cases b <;> simp [zBoolQ, zBool]
        push_cast; simp_rw [hz_cast]
        have h0_pi : ∀ k : Fin 3, π_op0 0 k i = i := fun k => by simp [π_op0]
        simp only [h0_pi]
        have hite_c : ∀ b : Prop, ∀ [Decidable b], ((if b then (1 : ℚ) else 0 : ℚ) : ℝ) =
            if b then (1 : ℝ) else 0 := fun _ => by split_ifs <;> norm_num
        simp_rw [hite_c]; rfl
      have hsum_i : (∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
          (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => C4 (Rq r) PUnit.unit i ℓ) η) : ℝ)) =
          D_fail + Z_fn z0 + C_fn z0 z1 z2 := by
        have hpt_i : ∀ i : Fin n_len, (∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C4 (Rq r) PUnit.unit i ℓ) η) : ℝ)) =
            (if i ∈ D_fail_set then (1 : ℝ) else 0) +
            (∑ r : Fin P.mWords, if colorMatchBit (j_i i) r.1 then
              (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 i)) - zBool (z0 i)) ^ 2 else 0) +
            ((∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) * _) +
             (∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) * _) +
             (∑ rc : Fin P.mWords × Fin 3, _)) := fun i => by
          have hpn := (probeNoiseProb_props P (fun r => Rq r i)
            (fun ℓ r => C4 (Rq r) PUnit.unit i ℓ)).1
          simp_rw [hpsi_eq i, ← Finset.sum_mul, hpn.2, one_mul]
        rw [Finset.sum_congr rfl (fun i _ => hpt_i i)]
        simp_rw [Finset.sum_add_distrib]
        have hD_eq : ∑ i : Fin n_len, (if i ∈ D_fail_set then (1 : ℝ) else 0) = D_fail := by
          simp [D_fail]
        rw [hD_eq]; dsimp [Z_fn, C_fn]; simp only [show ∀ k : Fin 3, ∀ i, π_op0 0 k i = i from
          fun k i => by simp [π_op0]]; ring
      rw [hsum_i]
    have havg : (P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2) ≤ (n_len : ℝ) * (m4 : ℝ) *
        e0 := by
      calc
        _ = ∑ Rq, permTestJMask P z Rq * ∑ _sq : Fin P.q → PUnit, (∏ _r, (1 : ℝ)) *
              ((P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2)) := by simp [hz_valid.1.2]
        _ ≤ ∑ Rq, permTestJMask P z Rq * ∑ _sq : Fin P.q → PUnit, (∏ _r, (1 : ℝ)) *
              ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
                ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
                  (fun ℓ r => C4 (Rq r) PUnit.unit i ℓ) η) : ℝ) -
                  ((P.B : ℝ) + permTestDs P)) :=
            Finset.sum_le_sum (fun Rq _ => by
              by_cases hJnz : permTestJMask P z Rq = 0
              · simp [hJnz]
              · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ =>
                  mul_le_mul_of_nonneg_left (hpt_Rq Rq hJnz) (by simp))) (hz_valid.1.1 Rq))
        _ ≤ (n_len : ℝ) * (m4 : ℝ) * e0 := hM4_z
    have hm := mul_le_mul_of_nonneg_left havg hepsInv_pos.le
    have hrew : (P.epsInv : ℝ) * ((P.eps : ℝ) * (D_fail + Z_fn z0 + C_fn z0 z1 z2)) =
        D_fail + Z_fn z0 + C_fn z0 z1 z2 := by
      rw [← mul_assoc, show (P.epsInv : ℝ) * (P.eps : ℝ) =
          1 from by rw [mul_comm]; exact heps_inv,
        one_mul]
    rw [hrew] at hm; exact le_trans hm (le_of_eq (by dsimp [ν]; ring))
  have hC_neg : ∀ z0 z1 z2 : Fin n_len → Bool,
      C_fn z0 (fun i => !(z1 i)) (fun i => !(z2 i)) = - C_fn z0 z1 z2 := by
    intro z0 z1 z2
    have hnot : ∀ b : Bool, zBool (!b) = 1 - zBool b := fun b => by cases b <;> simp [zBool]
    have hadd0 : C_fn z0 (fun i => !(z1 i)) (fun i => !(z2 i)) + C_fn z0 z1 z2 = 0 := by
      dsimp [C_fn]; rw [← Finset.sum_add_distrib]
      simp_rw [add_add_add_comm, ← Finset.sum_add_distrib]
      have hrel : (∑ i : Fin n_len, ∑ idx : Fin (opRelList T).length,
          (((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
              zBool (!(z1 (π_op0 (opRelList T)[idx].2.1 1 i))) -
            zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (!(z1 (π_op0 0 1 i)))) +
           ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
              zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
            zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (z1 (π_op0 0 1 i))))) = 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero (fun idx _ => ?_)
        have hpt : ∀ i, ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
              zBool (!(z1 (π_op0 (opRelList T)[idx].2.1 1 i))) -
            zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (!(z1 (π_op0 0 1 i)))) +
            ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
              zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
            zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (z1 (π_op0 0 1 i))) =
            ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) -
              zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i))) := fun i => by
          rw [hnot, hnot]; ring
        simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hbi1 := (Equiv.sum_comp (π_op0 (opRelList T)[idx].1 0) (fun j => zBool (z0 j))).symm
        have hbi2 := (Equiv.sum_comp (π_op0 (opRelList T)[idx].2.2 0) (fun j => zBool (z0
            j))).symm
        dsimp at hbi1 hbi2; rw [hbi1, hbi2, sub_self, mul_zero]
      have hdiag : (∑ i : Fin n_len, ∑ u : Fin P.nOps,
          (((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
              (zBool (z0 (π_op0 u.1 0 i)) * zBool (!(z2 (π_op0 u.1 2 i))) -
                zBool (z0 (π_op0 0 0 i)) * zBool (!(z2 (π_op0 0 2 i)))) +
           ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
              (zBool (z0 (π_op0 u.1 0 i)) * zBool (z2 (π_op0 u.1 2 i)) -
                zBool (z0 (π_op0 0 0 i)) * zBool (z2 (π_op0 0 2 i))))) = 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero (fun u _ => ?_)
        have hpt : ∀ i, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
              (zBool (z0 (π_op0 u.1 0 i)) * zBool (!(z2 (π_op0 u.1 2 i))) -
                zBool (z0 (π_op0 0 0 i)) * zBool (!(z2 (π_op0 0 2 i)))) +
            ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
              (zBool (z0 (π_op0 u.1 0 i)) * zBool (z2 (π_op0 u.1 2 i)) -
                zBool (z0 (π_op0 0 0 i)) * zBool (z2 (π_op0 0 2 i))) =
            ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℝ) *
              (zBool (z0 (π_op0 u.1 0 i)) - zBool (z0 (π_op0 0 0 i))) := fun i => by
          rw [hnot, hnot]; ring
        simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hbi1 := (Equiv.sum_comp (π_op0 u.1 0) (fun j => zBool (z0 j))).symm
        have hbi2 := (Equiv.sum_comp (π_op0 0 0) (fun j => zBool (z0 j))).symm
        dsimp at hbi1 hbi2; rw [hbi1, hbi2, sub_self, mul_zero]
      have hcol : (∑ i : Fin n_len, ∑ rc : Fin P.mWords × Fin 3,
          (((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
              ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
                  zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                  (zBool (!(z1 (π_op0 (wordNameIdx T rc.1.1) 1 i))) -
                    zBool (!(z2 (π_op0 (wordNameIdx T rc.1.1) 2 i)))) -
                (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
                  zBool (z0 (π_op0 0 0 i)) *
                  (zBool (!(z1 (π_op0 0 1 i))) - zBool (!(z2 (π_op0 0 2 i))))) +
           ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
              ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
                  zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                  (zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) -
                    zBool (z2 (π_op0 (wordNameIdx T rc.1.1) 2 i))) -
                (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
                  zBool (z0 (π_op0 0 0 i)) *
                  (zBool (z1 (π_op0 0 1 i)) - zBool (z2 (π_op0 0 2 i)))))) = 0 :=
        Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun rc _ => by rw [hnot, hnot, hnot,
            hnot]; ring))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, hrel, hdiag, hcol]; ring
    linarith
  have hDZ_le : ∀ z0, D_fail + Z_fn z0 ≤ (n_len : ℝ) * ν := fun z0 => by
    have h1 := hDZ_C_le z0 (fun _ => false) (fun _ => false)
    have h2 := hDZ_C_le z0 (fun i => !false) (fun i => !false)
    rw [hC_neg] at h2; linarith
  have hC_abs : ∀ z0 z1 z2, |C_fn z0 z1 z2| ≤ (n_len : ℝ) * ν := fun z0 z1 z2 => by
    have h1 := hDZ_C_le z0 z1 z2
    have h2 := hDZ_C_le z0 (fun i => !(z1 i)) (fun i => !(z2 i))
    rw [hC_neg] at h2
    have hDnn : 0 ≤ D_fail := Nat.cast_nonneg _
    have hZnn : 0 ≤ Z_fn z0 := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun r _ => by
      split_ifs <;> positivity))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hDfail_le : D_fail ≤ (n_len : ℝ) * ν := by
    have h1 := hDZ_le (fun _ => false)
    have hZ0 : Z_fn (fun _ => false) = 0 := Finset.sum_eq_zero (fun i _ =>
      Finset.sum_eq_zero (fun r _ => by split_ifs <;> simp [zBool]))
    linarith
  let FalsePosSet : Finset (Fin n_len) := Finset.univ.filter (fun k =>
    ∃ r : Fin P.mWords, colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k)
  have hFP_le : (FalsePosSet.card : ℝ) ≤ 2 * (n_len : ℝ) * ν := by
    let pZ0 : (Fin n_len → Bool) → ℝ := fun _ => 1 / ((2 ^ n_len : ℕ) : ℝ)
    have hpZ0 : IsProbDist pZ0 := ⟨fun _ => by positivity, by simp [pZ0]⟩
    have havg_Z := Finset.sum_le_sum (fun z0 _ => mul_le_mul_of_nonneg_left (hDZ_le z0) (hpZ0.1
        z0))
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpZ0.2, one_mul] at havg_Z
    have hDnn : 0 ≤ D_fail := Nat.cast_nonneg _
    have hZ_avg_le : (∑ z0 : Fin n_len → Bool, pZ0 z0 * Z_fn z0) ≤ (n_len : ℝ) * ν := by linarith
    have hZ_expand : (∑ z0 : Fin n_len → Bool, pZ0 z0 * Z_fn z0) =
        ∑ k : Fin n_len, ∑ r : Fin P.mWords,
          (if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
            then (1 / 2 : ℝ) else 0) := by
      dsimp [Z_fn]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_); rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hcb : colorMatchBit (j_i k) r.1 = true
      · simp only [hcb, ↓reduceIte, true_and]
        by_cases hne : π_op0 (wordNameIdx T r.1) 0 k ≠ k
        · simp only [hne, ↓reduceIte]
          let eF : (Fin n_len → Bool) ≃ (Fin n_len → Bool) :=
            { toFun := fun z => Function.update z k (!(z k))
              invFun := fun z => Function.update z k (!(z k))
              left_inv := fun z => by ext j; by_cases hj : j = k <;> simp [hj]
              right_inv := fun z => by ext j; by_cases hj : j = k <;> simp [hj] }
          have hcompl : (∑ z0, pZ0 z0 * (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
              zBool (z0 k)) ^ 2) +
              (∑ z0, pZ0 z0 * (zBool (eF z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
                  zBool (eF z0 k)) ^ 2) = 1 := by
            rw [← Finset.sum_add_distrib]
            have h1 : ∀ z0, pZ0 z0 * (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
                zBool (z0 k)) ^ 2 +
                pZ0 z0 * (zBool (eF z0 (π_op0 (wordNameIdx T r.1) 0 k)) - zBool (eF z0 k)) ^ 2 =
                    pZ0 z0 := by
              intro z0; dsimp [eF]; rw [Function.update_of_ne hne, Function.update_self]
              cases z0 (π_op0 (wordNameIdx T r.1) 0 k) <;> cases z0 k <;> simp [zBool]
            simp_rw [h1, hpZ0.2]
          have heq_eF : (∑ z0, pZ0 z0 * (zBool (eF z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
              zBool (eF z0 k)) ^ 2) = ∑ z0, pZ0 z0 * (zBool (z0 (π_op0 (wordNameIdx T r.1) 0 k)) -
              zBool (z0 k)) ^ 2 := by
            rw [← Equiv.sum_comp eF]; refine Finset.sum_congr rfl (fun z0 _ => by
              simp [pZ0, eF.apply_symm_apply])
          linarith
        · have heq : π_op0 (wordNameIdx T r.1) 0 k = k := not_not.mp hne
          simp [hne, heq]
      · have hf : colorMatchBit (j_i k) r.1 = false := Bool.eq_false_iff.mpr hcb
        simp [hf]
    rw [hZ_expand] at hZ_avg_le
    have hsub : (1 / 2 : ℝ) * (FalsePosSet.card : ℝ) ≤ ∑ k : Fin n_len, ∑ r : Fin P.mWords,
        if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
          then (1 / 2 : ℝ) else 0 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ FalsePosSet)]
      have hpt : ∀ k ∈ FalsePosSet, (1 / 2 : ℝ) ≤ ∑ r : Fin P.mWords,
          if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
            then (1 / 2 : ℝ) else 0 := fun k hk => by
        obtain ⟨r0, hr0⟩ := (Finset.mem_filter.mp hk).2
        exact (show (1 / 2 : ℝ) = if colorMatchBit (j_i k) r0.1 = true ∧
            π_op0 (wordNameIdx T r0.1) 0 k ≠ k then 1 / 2 else 0 by simp [hr0]) ▸
          Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r0)
      have hnn : 0 ≤ ∑ k ∈ Finset.univ \ FalsePosSet, ∑ r : Fin P.mWords,
          if colorMatchBit (j_i k) r.1 = true ∧ π_op0 (wordNameIdx T r.1) 0 k ≠ k
            then (1 / 2 : ℝ) else 0 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
      have hsum_fp := Finset.sum_le_sum hpt
      simp only [Finset.sum_const, nsmul_eq_mul, mul_comm _ (1 / 2 : ℝ)] at hsum_fp
      linarith
    linarith
  let N_tot : ℕ := (opRelList T).length + P.nOps + 3 * P.mWords
  let c_row (z1 : Fin n_len → Bool) (k : Fin n_len) (m : ℕ) : ℤ :=
    if h1 : m < (opRelList T).length then
      let rel := (opRelList T)[m]
      (if z1 (π_op0 rel.2.1 1 ((π_op0 rel.1 0).symm k)) then (1 : ℤ) else 0) -
        (if z1 ((π_op0 rel.2.2 0).symm k) then (1 : ℤ) else 0)
    else if h2 : m < (opRelList T).length + P.nOps then 0
    else if h3 : m < N_tot then
      let rem := m - ((opRelList T).length + P.nOps)
      let r : ℕ := rem / 3
      let d : Fin 3 := ⟨rem % 3, Nat.mod_lt _ (by omega)⟩
      let i_src := (π_op0 (wordNameIdx T r) 0).symm k
      let bEq : ℤ := if (colorPairAt (j_i i_src) r).2 = d then 1 else 0
      let cEq : ℤ := if (colorPairAt (j_i k) r).1 = d then 1 else 0
      bEq * (if z1 (π_op0 (wordNameIdx T r) 1 i_src) then 1 else 0) -
        cEq * (if z1 k then 1 else 0)
    else 0
  have hc_row_vals : ∀ z1 k m, m < N_tot → c_row z1 k m = -1 ∨ c_row z1 k m = 0 ∨ c_row z1 k m =
      1 := by
    intro z1 k m hm; dsimp [c_row]; split_ifs with h1 h2 h3
    · cases z1 _ <;> cases z1 _ <;> simp
    · right; left; rfl
    · by_cases h_b : (colorPairAt (j_i i_src) r).2 = d <;>
        by_cases h_c : (colorPairAt (j_i k) r).1 = d <;>
        cases h_z1 : z1 (π_op0 (wordNameIdx T r) 1 i_src) <;>
        cases h_z2 : z1 k <;>
        simp only [bEq, cEq, h_b, h_c, h_z1, h_z2, ↓reduceIte, Bool.false_eq_true] <;>
        norm_num
    · exfalso; exact h3 hm
  let rowSum (z1 : Fin n_len → Bool) (k : Fin n_len) : ℝ :=
    ∑ m ∈ Finset.range N_tot, ((2 ^ m : ℕ) : ℝ) * (c_row z1 k m : ℝ)
  have hC_rowSum : ∀ z0 z1 : Fin n_len → Bool,
      C_fn z0 z1 (fun _ => false) = ∑ k : Fin n_len, zBool (z0 k) * rowSum z1 k := by
    intro z0 z1
    have hz20 : ∀ i, zBool false = 0 := fun _ => rfl
    dsimp [C_fn]; simp only [hz20, sub_zero, mul_zero, Finset.sum_const_zero, add_zero]
    have hrel_eq : (∑ i : Fin n_len, ∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℝ) *
        (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
            zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
          zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (z1 (π_op0 0 1 i)))) =
        ∑ k : Fin n_len, zBool (z0 k) * ∑ m ∈ Finset.range (opRelList T).length,
          ((2 ^ m : ℕ) : ℝ) * (c_row z1 k m : ℝ) := by
      rw [Finset.sum_comm]
      have hidx : ∀ idx : Fin (opRelList T).length,
          (∑ i : Fin n_len, ((2 ^ idx.1 : ℕ) : ℝ) *
            (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
                zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i)) -
              zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) * zBool (z1 (π_op0 0 1 i)))) =
          ∑ k : Fin n_len, zBool (z0 k) * (((2 ^ idx.1 : ℕ) : ℝ) * (c_row z1 k idx.1 : ℝ)) := by
        intro idx; simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hπ01 : π_op0 0 1 = 1 := by simp [π_op0]
        have h1 := (Equiv.sum_comp (π_op0 (opRelList T)[idx].1 0).symm (fun i =>
          ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].1 0 i)) *
            zBool (z1 (π_op0 (opRelList T)[idx].2.1 1 i))))).symm
        have h2 := (Equiv.sum_comp (π_op0 (opRelList T)[idx].2.2 0).symm (fun i =>
          ((2 ^ idx.1 : ℕ) : ℝ) * (zBool (z0 (π_op0 (opRelList T)[idx].2.2 0 i)) *
            zBool (z1 (π_op0 0 1 i))))).symm
        dsimp at h1 h2; rw [h1, h2, hπ01]; simp only [Equiv.apply_symm_apply, Equiv.Perm.coe_one,
            id_eq]
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp [c_row]; simp only [idx.2, ↓reduceDIte, List.getElem_fin]
        have hz_c : ∀ b : Bool, ((if b then (1 : ℤ) else 0 : ℤ) : ℝ) = zBool b := fun b => by
          cases b <;> simp [zBool]
        push_cast; rw [hz_c, hz_c]; ring
      simp_rw [hidx]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    have hcol_eq : (∑ i : Fin n_len, ∑ rc : Fin P.mWords × Fin 3,
        ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
          ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
              zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
              (zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) - 0) -
            (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
              zBool (z0 (π_op0 0 0 i)) * (zBool (z1 (π_op0 0 1 i)) - 0))) =
        ∑ k : Fin n_len, zBool (z0 k) * ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) *
            (c_row z1 k ((opRelList T).length + P.nOps + t) : ℝ) := by
      rw [Finset.sum_comm]
      have hrc : ∀ rc : Fin P.mWords × Fin 3,
          (∑ i : Fin n_len, ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 +
              rc.2.1) : ℕ) : ℝ) *
            ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
                (zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i)) - 0) -
              (if (colorPairAt (j_i i) rc.1.1).1 = rc.2 then (1 : ℝ) else 0) *
                zBool (z0 (π_op0 0 0 i)) * (zBool (z1 (π_op0 0 1 i)) - 0))) =
          ∑ k : Fin n_len, zBool (z0 k) *
            (((2 ^ ((opRelList T).length + P.nOps + (3 * rc.1.1 + rc.2.1)) : ℕ) : ℝ) *
              (c_row z1 k ((opRelList T).length + P.nOps + (3 * rc.1.1 + rc.2.1)) : ℝ)) := by
        intro rc; simp_rw [sub_zero, mul_sub, Finset.sum_sub_distrib]
        have hπ00 : π_op0 0 0 = 1 := by simp [π_op0]
        have hπ01 : π_op0 0 1 = 1 := by simp [π_op0]
        have h1 := (Equiv.sum_comp (π_op0 (wordNameIdx T rc.1.1) 0).symm (fun i =>
          ((2 ^ ((opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1) : ℕ) : ℝ) *
            ((if (colorPairAt (j_i i) rc.1.1).2 = rc.2 then (1 : ℝ) else 0) *
              zBool (z0 (π_op0 (wordNameIdx T rc.1.1) 0 i)) *
              zBool (z1 (π_op0 (wordNameIdx T rc.1.1) 1 i))))).symm
        dsimp at h1; rw [h1, hπ00, hπ01]; simp only [Equiv.apply_symm_apply, Equiv.Perm.coe_one,
            id_eq]
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_)
        let m := (opRelList T).length + P.nOps + (3 * rc.1.1 + rc.2.1)
        have hm1 : ¬ m < (opRelList T).length := by omega
        have hm2 : ¬ m < (opRelList T).length + P.nOps := by omega
        have hm3 : m < N_tot := by dsimp [m, N_tot]; have := rc.1.2; have := rc.2.2; omega
        have hdiv : (m - ((opRelList T).length + P.nOps)) / 3 = rc.1.1 := by
          dsimp [m]; have := rc.2.2
          rw [Nat.add_sub_cancel_left, add_comm, mul_comm,
            Nat.add_mul_div_left _ _ (by omega : 0 < 3), Nat.div_eq_of_lt rc.2.2, zero_add]
        have hmod : (⟨(m - ((opRelList T).length + P.nOps)) % 3,
            Nat.mod_lt _ (by omega)⟩ : Fin 3) = rc.2 := by
          ext; dsimp [m]; rw [Nat.add_sub_cancel_left, add_comm, mul_comm,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rc.2.2]
        dsimp [c_row]; simp only [hm1, hm2, hm3, ↓reduceDIte]
        rw [hdiv, hmod]
        have hz_c : ∀ b : Bool, ((if b then (1 : ℤ) else 0 : ℤ) : ℝ) = zBool b := fun b => by
          cases b <;> simp [zBool]
        have hi_c : ∀ p : Prop, ∀ [Decidable p], ((if p then (1 : ℤ) else 0 : ℤ) : ℝ) =
            if p then (1 : ℝ) else 0 := fun _ => by split_ifs <;> norm_num
        push_cast; rw [hz_c, hz_c, hi_c, hi_c]
        rw [show (opRelList T).length + P.nOps + 3 * rc.1.1 + rc.2.1 = m from by dsimp [m]; omega]
        ring
      simp_rw [hrc]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]; congr 1
      rw [Fintype.sum_prod_type]
      have hind : ∀ (m_cnt : ℕ) (f : ℕ → ℝ),
          (∑ r : Fin m_cnt, ∑ c : Fin 3, f (3 * r.1 + c.1)) =
            ∑ t ∈ Finset.range (3 * m_cnt), f t := fun m_cnt f => by
        induction m_cnt with
        | zero => simp
        | succ k ih =>
          rw [Fin.sum_univ_castSucc]; simp_rw [Fin.val_castSucc]
          rw [ih, Fin.sum_univ_three]
          have h3 : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
          rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          simp only [Fin.val_last]; ring
      exact hind P.mWords (fun t => ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) *
        (c_row z1 k ((opRelList T).length + P.nOps + t) : ℝ))
    have hrow_split : ∀ k, rowSum z1 k =
        (∑ m ∈ Finset.range (opRelList T).length, ((2 ^ m : ℕ) : ℝ) * (c_row z1 k m : ℝ)) +
        ∑ t ∈ Finset.range (3 * P.mWords),
          ((2 ^ ((opRelList T).length + P.nOps + t) : ℕ) : ℝ) *
            (c_row z1 k ((opRelList T).length + P.nOps + t) : ℝ) := fun k => by
      dsimp [rowSum, N_tot]
      rw [Finset.sum_range_add, Finset.sum_range_add]
      have hmid : ∑ t ∈ Finset.range P.nOps,
          ((2 ^ ((opRelList T).length + t) : ℕ) : ℝ) *
            (c_row z1 k ((opRelList T).length + t) : ℝ) = 0 :=
        Finset.sum_eq_zero (fun t ht => by
          have ht' := Finset.mem_range.mp ht
          have h1 : ¬ ((opRelList T).length + t < (opRelList T).length) := by omega
          have h2 : (opRelList T).length + t < (opRelList T).length + P.nOps := by omega
          simp [c_row, h1, h2])
      rw [hmid, add_zero]
    simp_rw [Finset.sum_add_distrib, hrel_eq, hcol_eq, ← Finset.sum_add_distrib, ← mul_add,
        ← hrow_split]
  have hrow_L1 : ∀ z1 : Fin n_len → Bool, ∑ k : Fin n_len, |rowSum z1 k| ≤ 2 * (n_len : ℝ) *
      ν := by
    intro z1
    let zPos : Fin n_len → Bool := fun k => decide (0 ≤ rowSum z1 k)
    let zNeg : Fin n_len → Bool := fun k => decide (rowSum z1 k < 0)
    have hp := (abs_le.mp (hC_abs zPos z1 (fun _ => false))).2
    have hn' := (abs_le.mp (hC_abs zNeg z1 (fun _ => false))).1
    rw [hC_rowSum] at hp hn'
    have hsum_eq : (∑ k : Fin n_len, zBool (zPos k) * rowSum z1 k) -
        (∑ k : Fin n_len, zBool (zNeg k) * rowSum z1 k) = ∑ k : Fin n_len, |rowSum z1 k| := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases h0 : 0 ≤ rowSum z1 k
      · have hn0 : ¬ rowSum z1 k < 0 := not_lt.mpr h0
        simp [zPos, zNeg, h0, hn0, zBool, abs_of_nonneg h0]
      · have hlt : rowSum z1 k < 0 := lt_of_not_ge h0
        simp [zPos, zNeg, h0, hlt, zBool, abs_of_neg hlt]; ring
    linarith
  have hrow_nz : ∀ z1 k, (∃ m < N_tot, c_row z1 k m ≠ 0) → 1 ≤ |rowSum z1 k| := by
    intro z1 k ⟨m0, hm0, hnz⟩
    have hne0 : rowSum z1 k ≠ 0 := fun h0 =>
      hnz (permTest_binary_power_zero_row N_tot (c_row z1 k) (hc_row_vals z1 k) h0 m0 hm0)
    let rZ : ℤ := ∑ m ∈ Finset.range N_tot, (2 : ℤ) ^ m * c_row z1 k m
    have hrZ_eq : (rZ : ℝ) = rowSum z1 k := by dsimp [rZ, rowSum]; push_cast; rfl
    have hrZ_ne : rZ ≠ 0 := fun h => hne0 (by rw [← hrZ_eq, h]; simp)
    have habs : (1 : ℤ) ≤ |rZ| := Int.one_le_abs hrZ_ne
    rw [← hrZ_eq]; exact_mod_cast habs
  let MissedFPSet : Finset (Fin n_len) := Finset.univ.filter (fun k =>
    ∃ r : Fin P.mWords, (π_op0 (wordNameIdx T r.1) 0).symm k = k ∧ colorMatchBit (j_i k) r.1 =
        false)
  have hMFP_le : (MissedFPSet.card : ℝ) ≤ 2 * (n_len : ℝ) * ν := by
    have hpt : ∀ k ∈ MissedFPSet, (1 : ℝ) ≤ |rowSum (fun _ => true) k| := by
      intro k hk; obtain ⟨r, hfix, hcb⟩ := (Finset.mem_filter.mp hk).2
      let d : Fin 3 := (colorPairAt (j_i k) r.1).1
      let m0 : ℕ := (opRelList T).length + P.nOps + 3 * r.1 + d.1
      refine hrow_nz (fun _ => true) k ⟨m0, by dsimp [m0, N_tot]; have := r.2; have := d.2;
          omega, ?_⟩
      have hm1 : ¬ m0 < (opRelList T).length := by omega
      have hm2 : ¬ m0 < (opRelList T).length + P.nOps := by omega
      have hm3 : m0 < N_tot := by dsimp [m0, N_tot]; have := r.2; have := d.2; omega
      have hdiv : (m0 - ((opRelList T).length + P.nOps)) / 3 = r.1 := by
        dsimp [m0]; have := d.2
        rw [Nat.add_sub_cancel_left, add_comm, mul_comm,
          Nat.add_mul_div_left _ _ (by omega : 0 < 3), Nat.div_eq_of_lt d.2, zero_add]
      have hmod : (⟨(m0 - ((opRelList T).length + P.nOps)) % 3,
          Nat.mod_lt _ (by omega)⟩ : Fin 3) = d := by
        ext; dsimp [m0]; rw [Nat.add_sub_cancel_left, add_comm, mul_comm,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.2]
      dsimp [c_row]; simp only [hm1, hm2, hm3, ↓reduceDIte]
      rw [hdiv, hmod, hfix]
      have hne_p : (colorPairAt (j_i k) r.1).2 ≠ d := by
        intro h; apply Bool.eq_false_iff.mp hcb
        unfold colorMatchBit; rw [decide_eq_true_eq]; exact h.symm
      simp [d, hne_p]
    calc (MissedFPSet.card : ℝ)
        = ∑ _k ∈ MissedFPSet, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ MissedFPSet, |rowSum (fun _ => true) k| := Finset.sum_le_sum hpt
      _ ≤ ∑ k : Fin n_len, |rowSum (fun _ => true) k| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ 2 * (n_len : ℝ) * ν := hrow_L1 _
  have hrel_disagree : ∀ idx : Fin (opRelList T).length,
      ((Finset.univ.filter (fun k : Fin n_len =>
        π_op0 (opRelList T)[idx].2.1 1 ((π_op0 (opRelList T)[idx].1 0).symm k) ≠
          (π_op0 (opRelList T)[idx].2.2 0).symm k)).card : ℝ) ≤ 4 * (n_len : ℝ) * ν := by
    intro idx
    let S := Finset.univ.filter (fun k : Fin n_len =>
      π_op0 (opRelList T)[idx].2.1 1 ((π_op0 (opRelList T)[idx].1 0).symm k) ≠
        (π_op0 (opRelList T)[idx].2.2 0).symm k)
    let pZ1 : (Fin n_len → Bool) → ℝ := fun _ => 1 / ((2 ^ n_len : ℕ) : ℝ)
    have hpZ1 : IsProbDist pZ1 := ⟨fun _ => by positivity, by simp [pZ1]⟩
    have havg := Finset.sum_le_sum (fun z1 _ => mul_le_mul_of_nonneg_left (hrow_L1 z1) (hpZ1.1
        z1))
    simp_rw [← Finset.sum_mul, hpZ1.2, one_mul] at havg
    have hswap : (∑ z1 : Fin n_len → Bool, pZ1 z1 * ∑ k : Fin n_len, |rowSum z1 k|) =
        ∑ k : Fin n_len, ∑ z1 : Fin n_len → Bool, pZ1 z1 * |rowSum z1 k| := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap] at havg
    have hhalf : ∀ k ∈ S, (1 / 2 : ℝ) ≤ ∑ z1 : Fin n_len → Bool, pZ1 z1 * |rowSum z1 k| := by
      intro k hk
      have hne : π_op0 (opRelList T)[idx].2.1 1 ((π_op0 (opRelList T)[idx].1 0).symm k) ≠
          (π_op0 (opRelList T)[idx].2.2 0).symm k := (Finset.mem_filter.mp hk).2
      let pA := π_op0 (opRelList T)[idx].2.1 1 ((π_op0 (opRelList T)[idx].1 0).symm k)
      let pB := (π_op0 (opRelList T)[idx].2.2 0).symm k
      have hge : ∀ z1, (if z1 pA ≠ z1 pB then (1 : ℝ) else 0) ≤ |rowSum z1 k| := fun z1 => by
        by_cases hneq : z1 pA ≠ z1 pB
        · simp only [hneq, ↓reduceIte]; refine hrow_nz z1 k ⟨idx.1, by omega, ?_⟩
          dsimp [c_row]; simp only [idx.2, ↓reduceDIte, List.getElem_fin]
          dsimp [pA, pB] at hneq
          cases hA : z1 (π_op0 (opRelList T)[idx].2.1 1
              ((π_op0 (opRelList T)[idx].1 0).symm k)) <;>
            cases hB : z1 ((π_op0 (opRelList T)[idx].2.2 0).symm k) <;>
            simp only [hA, hB, Bool.false_eq_true, ↓reduceIte] at hneq ⊢
          · exact absurd rfl hneq
          · norm_num
          · norm_num
          · exact absurd rfl hneq
        · simp [hneq]
      have hprob_half : (∑ z1 : Fin n_len → Bool, pZ1 z1 *
          (if z1 pA ≠ z1 pB then (1 : ℝ) else 0)) =
          1 / 2 := by
        let eF : (Fin n_len → Bool) ≃ (Fin n_len → Bool) :=
          { toFun := fun z => Function.update z pA (!(z pA))
            invFun := fun z => Function.update z pA (!(z pA))
            left_inv := fun z => by ext j; by_cases hj : j = pA <;> simp [hj]
            right_inv := fun z => by ext j; by_cases hj : j = pA <;> simp [hj] }
        have hcompl : (∑ z1, pZ1 z1 * (if z1 pA ≠ z1 pB then (1 : ℝ) else 0)) +
            (∑ z1, pZ1 z1 * (if eF z1 pA ≠ eF z1 pB then (1 : ℝ) else 0)) = 1 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ z1, pZ1 z1 * (if z1 pA ≠ z1 pB then (1 : ℝ) else 0) +
              pZ1 z1 * (if eF z1 pA ≠ eF z1 pB then (1 : ℝ) else 0) = pZ1 z1 := fun z1 => by
            dsimp [eF]; rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
            cases z1 pA <;> cases z1 pB <;> simp
          simp_rw [h1, hpZ1.2]
        have heq_f : (∑ z1, pZ1 z1 * (if eF z1 pA ≠ eF z1 pB then (1 : ℝ) else 0)) =
            ∑ z1, pZ1 z1 * (if z1 pA ≠ z1 pB then (1 : ℝ) else 0) := by
          rw [← Equiv.sum_comp eF]; refine Finset.sum_congr rfl (fun z1 _ => by
            simp [pZ1, eF.apply_symm_apply])
        linarith
      calc (1 / 2 : ℝ) = _ := hprob_half.symm
        _ ≤ _ := Finset.sum_le_sum (fun z1 _ => mul_le_mul_of_nonneg_left (hge z1) (hpZ1.1 z1))
    have hsum_S : (1 / 2 : ℝ) * (S.card : ℝ) ≤ ∑ k : Fin n_len, ∑ z1, pZ1 z1 * |rowSum z1 k| :=
      calc (1 / 2 : ℝ) * (S.card : ℝ) = ∑ _k ∈ S, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ k ∈ S, ∑ z1, pZ1 z1 * |rowSum z1 k| := Finset.sum_le_sum hhalf
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
            Finset.sum_nonneg (fun _ _ => mul_nonneg (hpZ1.1 _) (abs_nonneg _)))
    linarith
  let M_fin : FinitePermModel T := ⟨n_len, hn_pos, fun s => (π_op0 (1 + s.1) 0).symm⟩
  have hmem_opRel : ∀ u v w, (u, v, w) ∈ opRelList T →
      ((Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 u 0).symm k ≠ (π_op0 v 1).symm ((π_op0 w 0).symm k))).card : ℝ) ≤
        4 * (n_len : ℝ) * ν := by
    intro u v w hmem
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem.mp hmem
    have h1 := hrel_disagree ⟨idx, hidx.1⟩
    have hiff : ∀ k : Fin n_len, ((π_op0 u 0).symm k ≠ (π_op0 v 1).symm ((π_op0 w 0).symm k)) ↔
        (π_op0 v 1 ((π_op0 u 0).symm k) ≠ (π_op0 w 0).symm k) := fun k => by
      constructor <;> intro h h0
      · apply h; rw [← h0, Equiv.symm_apply_apply]
      · apply h; exact congrArg (π_op0 v 1) h0 |>.trans (Equiv.apply_symm_apply _ _)
    have hrew : (Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 u 0).symm k ≠ (π_op0 v 1).symm ((π_op0 w 0).symm k))) =
        Finset.univ.filter (fun k : Fin n_len =>
          π_op0 (opRelList T)[⟨idx, hidx.1⟩].2.1 1
            ((π_op0 (opRelList T)[⟨idx, hidx.1⟩].1 0).symm k) ≠
            (π_op0 (opRelList T)[⟨idx, hidx.1⟩].2.2 0).symm k) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
      have heq := hidx.2; dsimp at heq; rw [List.getElem_fin, heq]
    rw [hrew]; exact h1
  have hid_u : ∀ u < totalOps T, ((Finset.univ.filter (fun k : Fin n_len =>
      (π_op0 u 0).symm k ≠ (π_op0 u 1).symm k)).card : ℝ) ≤ 4 * (n_len : ℝ) * ν := by
    intro u hu
    have hmem : (u, u, 0) ∈ opRelList T := by
      unfold opRelList opRelListRep; simp [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨u, hu, rfl⟩)
    have h1 := hmem_opRel u u 0 hmem
    have h0 : (π_op0 0 0).symm = 1 := by simp [π_op0]
    simpa [h0] using h1
  have hletter_dis : ∀ z : ℤ, ((Finset.univ.filter (fun k : Fin n_len =>
      (π_op0 (letterNameIdx T.numGens z) 1).symm k ≠ evalLetter M_fin.gens z k)).card : ℝ) ≤
      12 * (n_len : ℝ) * ν := by
    intro z
    by_cases h0 : z = 0 ∨ T.numGens < z.natAbs
    · have hl : letterNameIdx T.numGens z = 0 := by
        unfold letterNameIdx letterNameIdxRep; cases z with
        | ofNat n =>
          rcases eq_or_ne n 0 with rfl | hn0
          · rfl
          have hgt : T.numGens < n := by
            rcases h0 with h | h
            · exact absurd (Int.ofNat.inj h) hn0
            · exact h
          have hn_gt : ¬ n - 1 < T.numGens := by omega
          simp [intToIntRep, hn0, hn_gt]
        | negSucc n =>
          have hgt : T.numGens < n + 1 := by
            rcases h0 with h | h
            · contradiction
            · simpa using h
          have hn_gt : ¬ n < T.numGens := by omega
          simp [intToIntRep, hn_gt]
      have he : evalLetter M_fin.gens z = 1 := by
        unfold evalLetter; rcases h0 with rfl | hgt
        · simp
        · simp [hgt, Nat.not_le.mpr hgt]
      have hπ0 : π_op0 0 1 = 1 := by simp [π_op0]
      rw [hl, hπ0, he]
      have hcard0 : (Finset.univ.filter (fun k : Fin n_len =>
          (1 : Equiv.Perm (Fin n_len)).symm k ≠ (1 : Equiv.Perm (Fin n_len)) k)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun k _ => by simp))
      rw [hcard0, Nat.cast_zero]; positivity
    · have hz_nz : z ≠ 0 := fun h => h0 (Or.inl h)
      have hle_g : z.natAbs ≤ T.numGens := Nat.le_of_not_lt (fun h => h0 (Or.inr h))
      let s : ℕ := z.natAbs - 1
      have hs : s < T.numGens := by omega
      by_cases hpos : 0 < z
      · have hl : letterNameIdx T.numGens z = 1 + s := by
          unfold letterNameIdx letterNameIdxRep; cases z with
          | ofNat n => have hn0 : n ≠ 0 := by omega
                       have hs' : n - 1 < T.numGens := hs
                       simp [intToIntRep, hn0, hs', s]
          | negSucc n => omega
        have he : evalLetter M_fin.gens z = M_fin.gens ⟨s, hs⟩ := by
          unfold evalLetter; simp [hz_nz, hpos, s]
        rw [hl, he]; dsimp [M_fin]
        have h1 := hid_u (1 + s) (by unfold totalOps totalOpsData; omega)
        have hiff : ∀ k, ((π_op0 (1 + s) 1).symm k ≠ (π_op0 (1 + s) 0).symm k) ↔
            ((π_op0 (1 + s) 0).symm k ≠ (π_op0 (1 + s) 1).symm k) := fun k => ne_comm
        simp_rw [hiff]; exact le_trans h1 (by nlinarith)
      · have hneg : z < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hz_nz
        have hl : letterNameIdx T.numGens z = 1 + T.numGens + s := by
          unfold letterNameIdx letterNameIdxRep; cases z with
          | ofNat n => omega
          | negSucc n => simp [intToIntRep, hs, s]
        have he : evalLetter M_fin.gens z = (M_fin.gens ⟨s, hs⟩).symm := by
          unfold evalLetter; simp [hz_nz, hpos, s]
        rw [hl, he]; dsimp [M_fin]; simp only [Equiv.Perm.inv_inv]
        have hinv_mem : (0, 1 + T.numGens + s, 1 + s) ∈ opRelList T := by
          unfold opRelList opRelListRep; simp [List.mem_append, List.mem_flatMap, List.mem_range]
          exact Or.inl (Or.inr ⟨s, hs, Or.inr rfl⟩)
        have h_inv_step : ((Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (1 + T.numGens + s) 1).symm ((π_op0 (1 + s) 0).symm k) ≠ k)).card : ℝ) ≤
            4 * (n_len : ℝ) * ν := by
          have h0 := hmem_opRel 0 (1 + T.numGens + s) (1 + s) hinv_mem
          have h0_id : (π_op0 0 0).symm = 1 := by simp [π_op0]
          rw [h0_id] at h0
          have hsymm : ∀ k, (k ≠ (π_op0 (1 + T.numGens + s) 1).symm ((π_op0 (1 + s) 0).symm k)) ↔
              ((π_op0 (1 + T.numGens + s) 1).symm ((π_op0 (1 + s) 0).symm k) ≠ k) :=
            fun k => ne_comm
          simpa [hsymm] using h0
        have h_swap_step : ((Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (1 + T.numGens + s) 1).symm k ≠ π_op0 (1 + s) 0 k)).card : ℝ) ≤
            4 * (n_len : ℝ) * ν := by
          have hbij : (Finset.univ.filter (fun k : Fin n_len =>
              (π_op0 (1 + T.numGens + s) 1).symm k ≠ π_op0 (1 + s) 0 k)).card =
              (Finset.univ.filter (fun j : Fin n_len =>
                (π_op0 (1 + T.numGens + s) 1).symm ((π_op0 (1 + s) 0).symm j) ≠ j)).card := by
            refine Finset.card_bij (fun k _ => π_op0 (1 + s) 0 k) (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Equiv.symm_apply_apply] at hk ⊢
              exact hk) (fun k1 _ k2 _ heq => (π_op0 (1 + s) 0).injective heq)
              (fun j hj => ⟨(π_op0 (1 + s) 0).symm j, by simpa using hj,
                  Equiv.apply_symm_apply _ _⟩)
          rw [hbij]; exact h_inv_step
        exact le_trans h_swap_step (by nlinarith)
  have hword_dis : ∀ r : Fin T.words.length,
      ((Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card : ℝ) ≤
      16 * (T.words[r].length : ℝ) * (n_len : ℝ) * ν := by
    intro r
    have hsuff : ∀ d : ℕ, d ≤ T.words[r].length →
        ((Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (suffixNameIdx T r.1 (T.words[r].length - d)) 0).symm k ≠
            evalWord M_fin.gens (T.words[r].drop (T.words[r].length - d)) k)).card : ℝ) ≤
        16 * (d : ℝ) * (n_len : ℝ) * ν := by
      intro d; induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero, List.drop_length, evalWord, List.foldr_nil]
        have hs0 : suffixNameIdx T r.1 T.words[r].length = 0 := by
          unfold suffixNameIdx suffixNameIdxData
          have hget : (T.words.map List.length).getD r.1 0 = T.words[r].length := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem r.2]; simp
          simp [hget]
        have hπ00 : π_op0 0 0 = 1 := by simp [π_op0]
        rw [hs0, hπ00]
        have hcard0 : (Finset.univ.filter (fun k : Fin n_len =>
            (1 : Equiv.Perm (Fin n_len)).symm k ≠ k)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun k _ => by simp))
        rw [hcard0, Nat.cast_zero]; positivity
      | succ d ih =>
        intro hd
        let p := T.words[r].length - (d + 1)
        have hp_lt : p < T.words[r].length := by omega
        have hdrop : T.words[r].drop p = T.words[r][p] :: T.words[r].drop (p + 1) :=
          List.drop_eq_getElem_cons hp_lt
        have hstep_mem : (suffixNameIdx T r.1 p, letterNameIdx T.numGens T.words[r][p],
            suffixNameIdx T r.1 (p + 1)) ∈ opRelList T := by
          unfold opRelList opRelListRep suffixNameIdx
          simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.length_map]
          refine Or.inr ⟨r.1, r.2, p, by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem r.2]
            simpa using hp_lt, ?_⟩
          have hw : ((T.words.map (List.map intToIntRep)).getD r.1 []).getD p (false, 0) =
              intToIntRep T.words[r][p] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem r.2]
            simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp_lt]
          simp [hw, List.map_map, Function.comp_apply, letterNameIdx]
        have h_rel := hmem_opRel _ _ _ hstep_mem
        have h_let := hletter_dis T.words[r][p]
        have h_ih := ih (by omega)
        have hp1_eq : T.words[r].length - d = p + 1 := by dsimp [p]; omega
        rw [hp1_eq] at h_ih
        have h_tri : ∀ k : Fin n_len,
            ((π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠ evalWord M_fin.gens (T.words[r].drop p)
                k) →
            ((π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠
              (π_op0 (letterNameIdx T.numGens T.words[r][p]) 1).symm
                ((π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k)) ∨
            ((π_op0 (letterNameIdx T.numGens T.words[r][p]) 1).symm
                ((π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k) ≠
              evalLetter M_fin.gens T.words[r][p]
                ((π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k)) ∨
            ((π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k ≠
              evalWord M_fin.gens (T.words[r].drop (p + 1)) k) := by
          intro k hne; by_contra hno; apply hne
          have h1 := not_not.mp (not_or.mp hno).1
          have h2 := not_not.mp (not_or.mp (not_or.mp hno).2).1
          have h3 := not_not.mp (not_or.mp (not_or.mp hno).2).2
          rw [hdrop, evalWord, List.foldr_cons]; exact h1.trans (h2.trans (congrArg _ h3))
        let S1 := Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠
            (π_op0 (letterNameIdx T.numGens T.words[r][p]) 1).symm
              ((π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k))
        let S2 := Finset.univ.filter (fun j : Fin n_len =>
          (π_op0 (letterNameIdx T.numGens T.words[r][p]) 1).symm j ≠
            evalLetter M_fin.gens T.words[r][p] j)
        let S2' := S2.image (π_op0 (suffixNameIdx T r.1 (p + 1)) 0)
        let S3 := Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k ≠
            evalWord M_fin.gens (T.words[r].drop (p + 1)) k)
        have hsub : Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠
              evalWord M_fin.gens (T.words[r].drop p) k) ⊆ S1 ∪ (S2' ∪ S3) := by
          intro k hk; rcases h_tri k (Finset.mem_filter.mp hk).2 with ha | hb | hc
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨(π_op0 (suffixNameIdx T r.1 (p + 1)) 0).symm k,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, Equiv.apply_symm_apply _ _⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
        have hc_le_sum := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        have hS2' : S2'.card ≤ S2.card := Finset.card_image_le
        have hcast : ((Finset.univ.filter (fun k : Fin n_len =>
            (π_op0 (suffixNameIdx T r.1 p) 0).symm k ≠
              evalWord M_fin.gens (T.words[r].drop p) k)).card : ℝ) ≤
            (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by exact_mod_cast (by omega)
        push_cast; linarith
    have h0 := hsuff T.words[r].length le_rfl
    simpa [wordNameIdx] using h0
  let BadVerts := Finset.univ.filter (fun k : Fin n_len => vertexPasses T M_fin k = false)
  have hBadVerts_sub : BadVerts ⊆ D_fail_set ∪ FalsePosSet ∪ MissedFPSet ∪
      Finset.univ.biUnion (fun r : Fin T.words.length =>
        Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)) := by
    intro k hk; by_contra hnot
    have h1 : k ∉ D_fail_set := fun h => hnot (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have h2 : k ∉ FalsePosSet := fun h => hnot (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have h3 : k ∉ MissedFPSet := fun h => hnot (Finset.mem_union_left _
      (Finset.mem_union_right _ h))
    have h4 : ∀ r : Fin T.words.length,
        (π_op0 (wordNameIdx T r.1) 0).symm k = evalWord M_fin.gens T.words[r] k := fun r => by
      by_contra hne; apply hnot
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)
    have hacc_t : T.accept (colorMatchVec P.mWords (j_i k)) = true := by
      by_contra hf; apply h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hf⟩
    have hvec_eq : T.words.map (fun w => decide (evalWord M_fin.gens w k = k)) =
        colorMatchVec P.mWords (j_i k) := by
      unfold colorMatchVec; refine List.ext_getElem (by simp [hm]) (fun r hr1 hr2 => ?_)
      simp only [List.getElem_map, List.getElem_range]
      let rf : Fin T.words.length := ⟨r, by simpa using hr1⟩
      let rm : Fin P.mWords := ⟨r, by omega⟩
      rw [← h4 rf]
      cases hcb : colorMatchBit (j_i k) r
      · rw [decide_eq_false_iff_not]; intro hfix; apply h3
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rm, hfix, hcb⟩
      · rw [decide_eq_true_eq]; by_contra hne; apply h2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rm, hcb, fun heq => hne ?_⟩
        rw [← heq, Equiv.symm_apply_apply]
    have hv_t : vertexPasses T M_fin k = true := by unfold vertexPasses; rw [hvec_eq, hacc_t]
    have hv_f := (Finset.mem_filter.mp hk).2
    rw [hv_t] at hv_f; exact Bool.noConfusion hv_f
  have hBad_card : (BadVerts.card : ℝ) ≤
      (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) * (n_len : ℝ) * ν := by
    have hcard_nat : BadVerts.card ≤ D_fail_set.card + FalsePosSet.card + MissedFPSet.card +
        ∑ r : Fin T.words.length, (Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card :=
      (Finset.card_le_card hBadVerts_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
        Finset.card_biUnion_le))
    have hcast : (BadVerts.card : ℝ) ≤ D_fail + (FalsePosSet.card : ℝ) + (MissedFPSet.card : ℝ) +
        ∑ r : Fin T.words.length, ((Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card : ℝ) :=
              by
      exact_mod_cast hcard_nat
    have hsum_w : ∑ r : Fin T.words.length, ((Finset.univ.filter (fun k : Fin n_len =>
        (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card : ℝ) ≤
        ∑ r : Fin T.words.length, 16 * (T.words[r].length : ℝ) * (n_len : ℝ) * ν :=
      Finset.sum_le_sum (fun r _ => hword_dis r)
    by_cases hW0 : T.words.length = 0
    · have hP0 : P.mWords = 0 := hW0
      have hFP0 : FalsePosSet.card = 0 := Finset.card_eq_zero.mpr (by
        ext k; simp only [FalsePosSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]; rintro ⟨r, _⟩; exact absurd r.2 (by omega))
      have hMFP0 : MissedFPSet.card = 0 := Finset.card_eq_zero.mpr (by
        ext k; simp only [MissedFPSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]; rintro ⟨r, _⟩; exact absurd r.2 (by omega))
      rw [hFP0, hMFP0] at hcast; simp only [CharP.cast_eq_zero, add_zero] at hcast
      have hW_emp : ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ)) = 0 :=
        Finset.sum_eq_zero (fun r _ => absurd r.2 (by omega))
      have hW_emp2 : ∑ r : Fin T.words.length, ((Finset.univ.filter (fun k : Fin n_len =>
          (π_op0 (wordNameIdx T r.1) 0).symm k ≠ evalWord M_fin.gens T.words[r] k)).card : ℝ) =
              0 :=
        Finset.sum_eq_zero (fun r _ => absurd r.2 (by omega))
      rw [hW_emp2] at hcast; rw [hW_emp]; linarith [show 0 ≤ (n_len : ℝ) * ν from by positivity]
    · have hW1 : (1 : ℝ) ≤ (T.words.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hW0
      have h14 : 5 * (n_len : ℝ) * ν ≤ (2 + ∑ _r : Fin T.words.length, (14 : ℝ)) * (n_len : ℝ) *
          ν := by
        have h1 : (∑ _r : Fin T.words.length, (14 : ℝ)) = 14 * (T.words.length : ℝ) := by simp
        rw [h1]; nlinarith [show 0 ≤ (n_len : ℝ) * ν from by positivity]
      calc (BadVerts.card : ℝ)
          ≤ 5 * (n_len : ℝ) * ν +
              ∑ r : Fin T.words.length, 16 * (T.words[r].length : ℝ) * (n_len : ℝ) * ν := by
                linarith
        _ ≤ (2 + ∑ _r : Fin T.words.length, (14 : ℝ)) * (n_len : ℝ) * ν +
              (∑ r : Fin T.words.length, 16 * (T.words[r].length : ℝ)) * (n_len : ℝ) * ν := by
              simp_rw [← Finset.sum_mul] at h14 ⊢; linarith [h14]
        _ = (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
              (n_len : ℝ) * ν := by rw [Finset.sum_add_distrib]; ring
    have hn_posR : (0 : ℝ) < (n_len : ℝ) := Nat.cast_pos.mpr hn_pos
    have h1m : 1 - (acceptanceFrac T M_fin : ℝ) = (BadVerts.card : ℝ) / (n_len : ℝ) := by
      unfold acceptanceFrac; dsimp [M_fin]
      have hpart : (Finset.univ.filter (fun v => vertexPasses T M_fin v = true)).card +
          BadVerts.card = n_len := by
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin
            n_len)))
          (p := fun v => vertexPasses T M_fin v = true)
        have hbad_eq : Finset.univ.filter (fun v => ¬ (vertexPasses T M_fin v = true)) =
            BadVerts := by
          ext v; simp [BadVerts]
        rw [hbad_eq, Finset.card_univ, Fintype.card_fin] at hc; exact hc
      have hcast : ((Finset.univ.filter (fun v => vertexPasses T M_fin v = true)).card : ℝ) =
          (n_len : ℝ) - (BadVerts.card : ℝ) := by exact_mod_cast (by omega)
      push_cast; rw [hcast]; field [hn_posR.ne']
    have hdiv_le : (BadVerts.card : ℝ) / (n_len : ℝ) ≤
        (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) * ν := by
      rw [div_le_iff₀ hn_posR]; linarith
  exact ⟨M_fin, by rw [h1m]; exact hdiv_le⟩

private lemma permTest_soundness_aux (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (b : ℕ+) {μ l : Word (permTestToLossTable T D r0 rt).X b.1 → ℝ}
    (hμ : IsProbDist μ) (hl : IsUpperVector (permTestToLossTable T D r0 rt) b l)
    (hcost : ∑ u : Word (permTestToLossTable T D r0 rt).X b.1, μ u * l u ≤ (b.1 : ℝ) * (D : ℝ))
    {s : ℝ} (hs_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
      (b.1 : ℝ) * log2 ((permTestToLossTable T D r0 rt).X : ℝ) - shannonEntropy μ)
    {u : ℝ} (hu0 : 0 < u) (hsu : s ≤ u ^ 2) :
    1 - testValue T ≤ (permTestLF T D r0 : ℝ) * u := by
  classical
  have hLF_ge1 : (1 : ℝ) ≤ (permTestLF T D r0 : ℝ) := by exact_mod_cast permTestLF_ge_one T D r0
  by_cases hbig : 1 ≤ (permTestLF T D r0 : ℝ) * u
  · have htv_nn : 0 ≤ testValue T := by
      have hM1 : FinitePermModel T := ⟨1, zero_lt_one, fun _ => Equiv.refl _⟩
      have hmem : (acceptanceFrac T M1 : ℝ) ∈ { x : ℝ | ∃ M : FinitePermModel T,
          x = (acceptanceFrac T M : ℝ) } := ⟨M1, rfl⟩
      have hbdd : BddAbove { x : ℝ | ∃ M : FinitePermModel T, x = (acceptanceFrac T M : ℝ) } := by
        refine ⟨1, ?_⟩
        rintro _ ⟨M, rfl⟩
        unfold acceptanceFrac
        have hpos : (0 : ℚ) < (M.size : ℚ) := Nat.cast_pos.mpr M.hSize
        have hle : ((Finset.univ.filter (fun v => vertexPasses T M v = true)).card : ℚ) ≤
            (M.size : ℚ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M.size)
        exact_mod_cast (div_le_one hpos).mpr hle
      have hle : (acceptanceFrac T M1 : ℝ) ≤ testValue T := le_csSup hbdd hmem
      have hnn : 0 ≤ (acceptanceFrac T M1 : ℝ) := by
        unfold acceptanceFrac; positivity
      linarith
    linarith
  · have hu_lt : (permTestLF T D r0 : ℝ) * u < 1 := lt_of_not_ge hbig
    let P := compilerParamsOf T D r0 rt
    let P0 := compilerParamsOf T D r0 (effR0 r0)
    have hP_exact := compilerParamsOf_exact hD0 hD1 hr0 hrt1 hrt2
    have hP0_exact := compilerParamsOf_exact hD0 hD1 hr0
      (show r0 / 2 ≤ effR0 r0 by unfold effR0; simp [hr0]; linarith)
      (show effR0 r0 ≤ r0 by unfold effR0; simp [hr0])
    have hLF_def : (permTestLF T D r0 : ℝ) ≥ max 1 (max ((4 * (5 + 4 * (permTestD1 P : ℝ))) /
        (r0 : ℝ))
        ((16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ)) / (r0 : ℝ))) := by
      -- Note `P` and `P0` have identical `D, r0`, hence identical `kPow, q, Sa, B, K, Gprod,
      -- epsInv, s0, h, H_buf, D1, E0`!
      have hsame_D1 : permTestD1 P = permTestD1 P0 := by
        unfold permTestD1 CompilerParams.lSig CompilerParams.kPow CompilerParams.q
          CompilerParams.Sa CompilerParams.aSig CompilerParams.B CompilerParams.K
          CompilerParams.numPsiTerms CompilerParams.H_buf CompilerParams.h CompilerParams.s0
          CompilerParams.kInv
        simp only [P, P0, compilerParamsOf, hP_exact.1, hP_exact.2.1, hP0_exact.1, hP0_exact.2.1]
        rfl
      have hsame_E0 : permTestE0 P = permTestE0 P0 := by
        unfold permTestE0 CompilerParams.Sa CompilerParams.aSig CompilerParams.q
          CompilerParams.kPow CompilerParams.B CompilerParams.K CompilerParams.numPsiTerms
          CompilerParams.lSig CompilerParams.s0 CompilerParams.kInv
        simp only [P, P0, compilerParamsOf, hP_exact.1, hP_exact.2.1, hP0_exact.1, hP0_exact.2.1]
        rfl
      rw [hsame_D1, hsame_E0]
      unfold permTestLF permTestD1 permTestE0
      push_cast; simp only [hP0_exact.2.1]
      exact le_max_iff.mpr (Or.inr (le_max_left _ _))
    have hD1_bnd := compilerParams_D1_bounds P
    have hD1_pos : (0 : ℝ) < (permTestD1 P : ℝ) := by exact_mod_cast hD1_bnd.1
    have hr0R : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0
    have hE0_pos : 0 < (permTestE0 P : ℝ) := by
      exact_mod_cast (show 0 < permTestE0 P from by unfold permTestE0; omega)
    have hu1 : u ≤ 1 := by nlinarith
    have hu_u0_1 : u ≤ (r0 : ℝ) / (4 * (5 + 4 * (permTestD1 P : ℝ))) := by
      have h1 : (4 * (5 + 4 * (permTestD1 P : ℝ))) / (r0 : ℝ) * u ≤ 1 := by
        have h2 := le_trans (le_max_left _ _) (le_max_right (1 : ℝ) _)
        have h3 := le_trans h2 hLF_def
        nlinarith [mul_le_mul_of_nonneg_right h3 hu0.le]
      rw [le_div_iff₀ (by positivity)]
      have h4 := mul_le_mul_of_nonneg_right h1 hr0R.le
      have hrew : (4 * (5 + 4 * (permTestD1 P : ℝ)) / (r0 : ℝ) * u) * (r0 : ℝ) =
          u * (4 * (5 + 4 * (permTestD1 P : ℝ))) := by field [hr0R.ne']
      linarith
    have hu_u0_2 : u ≤ (r0 : ℝ) / (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ)) := by
      have h1 : (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ)) / (r0 : ℝ) * u ≤ 1 := by
        have h2 := le_trans (le_max_right _ _) (le_max_right (1 : ℝ) _)
        have h3 := le_trans h2 hLF_def
        nlinarith [mul_le_mul_of_nonneg_right h3 hu0.le]
      rw [le_div_iff₀ (by positivity)]
      have h4 := mul_le_mul_of_nonneg_right h1 hr0R.le
      have hrew : (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ) / (r0 : ℝ) * u) * (r0 : ℝ) =
          u * (16 * (permTestD1 P : ℝ) * (permTestE0 P : ℝ)) := by field [hr0R.ne']
      linarith
    obtain ⟨n_len, hn_pos, hc_le, M, hM_probe⟩ := permTest_extract_forced_model T hD0 hD1 hr0 hrt1
      hrt2 b hμ hl hcost hs_eq hu0 hu1 hsu ⟨hu_u0_1, hu_u0_2⟩
    dsimp only at hM_probe
    let c : ℝ := (r0 : ℝ) / (8 * (permTestD1 P : ℝ))
    let e0 : ℝ := ((permTestE2 P : ℝ) / c) * u
    have hc_pos : 0 < c := div_pos hr0R (by positivity)
    have he0_nn : 0 ≤ e0 := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hc_pos.le) hu0.le
    have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
    have hq32 := P.q_ge_32
    have hqR : (0 : ℝ) < (P.q : ℝ) := Nat.cast_pos.mpr hq
    have hm : P.mWords = T.words.length := rfl
    have hn : P.nOps = totalOps T := rfl
    have hr : P.numRels = (opRelList T).length := rfl
    have hB1 : (1 : ℝ) ≤ (P.B : ℝ) := by
      exact_mod_cast (show 1 ≤ P.B from by unfold CompilerParams.B; omega)
    have heps_K : (P.eps : ℝ) * (P.K : ℝ) < 1 := by exact_mod_cast P.eps_mul_K_lt_one
    have heps_pos : 0 < (P.eps : ℝ) := by exact_mod_cast P.eps_pos
    have hK_pos : 0 < (P.K : ℝ) := by exact_mod_cast P.K_pos
    have hK_ge1 : (1 : ℝ) ≤ (P.K : ℝ) := by exact_mod_cast P.K_pos
    have hepsInv_pos : 0 < (P.epsInv : ℝ) := by exact_mod_cast P.epsInv_pos
    have heps_inv : (P.eps : ℝ) * (P.epsInv : ℝ) = 1 := by
      unfold CompilerParams.eps; push_cast; exact one_div_mul_cancel hepsInv_pos.ne'
    -- Same-seed `probeEq44LHS` perturbation bound (handles M -> M1 -> M2 -> M3 -> M4 uniformly)
    have hswap_same := @permTest_swap_same T P hm hn hr n_len
    have hnear_PL := permTest_near_PL P hq
    have hread1 := permTest_read1 P
    -- Step 1 (`m1`): All-Latin test + `coloring_lemma_5_1`
    let zAll1 : Fin n_len → Fin 4 → Bool := fun _ _ => true
    have hzAll1_valid := permTestJMask_valid P zAll1
    have hM_lat := hM_probe (permTestJMask P zAll1) hzAll1_valid
    have hM_nonLat_sum : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        ∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, permTestJMask P zAll1 Rq *
          ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
            (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
              then (1 : ℝ) else 0)) ≤ (n_len : ℝ) * e0 := by
      have hpt : ∀ Rq (hJnz : permTestJMask P zAll1 Rq ≠ 0) sq (i : Fin n_len),
          (∑ ℓ : Fin P.lSig, if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
            then (1 : ℝ) else 0) ≤
          ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P)) := by
        intro Rq hJnz sq i
        have hraw_lat : ∀ s : Fin 4, isLatinTuple P.q (fun r => Rq r i s) = true := fun s => by
          rcases hzAll1_valid.2.2 Rq hJnz i s with hp | hl
          · exfalso
            have hnz : maskSlotDist P.q true (fun r => Rq r i s) ≠ 0 := by
              intro h0; apply hJnz; unfold permTestJMask
              exact Finset.prod_eq_zero (Finset.mem_univ i)
                (Finset.prod_eq_zero (Finset.mem_univ s) (by simpa [zAll1] using h0))
            have hl' := (maskSlotDist_props hq true).2.2 (fun r => Rq r i s) hnz
            simp only [↓reduceIte] at hl'
            have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i s)
            linarith [(hV.1 hp).2.2, (hV.2.1 hl').2.2]
          · exact hl
        have hpr := probeHeightQ_disjoint_err_lower T P hm hn hr (fun r => Rq r i)
          (fun ℓ r => M.C (Rq r) (sq r) i ℓ) (fun s => Or.inr (hraw_lat s))
        rw [hpr.2.1]
        have hsig_ge : ∀ ℓ : Fin P.lSig,
            (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
              then (32 : ℝ) else 0) ≤
            (P.aSig ℓ.1 : ℝ) * ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
              (V_empQ P.q (applyDisjointErr (fun r => M.C (Rq r) (sq r) i ℓ) idx) : ℝ)) -
              (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ) := by
          intro ℓ
          have hev := (permTest_sig_step_eval P ℓ (fun r => M.C (Rq r) (sq r) i ℓ)
            (fun r => Rq r i (sigRawSlot P ℓ))
            (Or.inr (hraw_lat (sigRawSlot P ℓ)))).1 (hraw_lat (sigRawSlot P ℓ))
          have ha64 : (64 * (P.q : ℝ)) ≤ (P.aSig ℓ.1 : ℝ) := by
            have h1 : 64 * P.q ≤ P.aSig ℓ.1 := by
              unfold CompilerParams.aSig CompilerParams.wSig
              have := Nat.one_le_two_pow (n := ℓ.1); nlinarith
            exact_mod_cast h1
          by_cases hC : isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = true
          · simp only [hC, Bool.true_eq_false, ↓reduceIte, hev.2.1 hC, mul_zero, le_rfl]
          · have hCf : isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false :=
              Bool.eq_false_iff.mpr hC
            simp only [hCf, ↓reduceIte]
            have hmul := mul_le_mul ha64 (hev.2.2 hCf) (by positivity) (by positivity)
            have hrew : (64 * (P.q : ℝ)) * (1 / (2 * (P.q : ℝ))) = 32 := by
              field [hqR.ne']
            linarith
        have hsig_sum : (32 : ℝ) * (∑ ℓ : Fin P.lSig,
            if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false then (1 : ℝ) else 0) ≤
            ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * _ := by
          calc
            _ = ∑ ℓ : Fin P.lSig, if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                  then (32 : ℝ) else 0 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ℓ _ => by split_ifs <;> ring)
            _ ≤ _ := Finset.sum_le_sum (fun ℓ _ => hsig_ge ℓ)
        have hpsi_ge : ∀ η, -(P.K : ℝ) ≤ (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
            (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) := fun η => by
          have ha : |(probePsiQ T P _ : ℝ)| ≤ (P.K : ℝ) := by
            exact_mod_cast abs_probePsiQ_le_K T P hm hn hr
              (probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η)
          exact (abs_le.mp ha).1
        have hpn := (probeNoiseProb_props P (fun r => Rq r i)
          (fun ℓ r => M.C (Rq r) (sq r) i ℓ)).1
        by_cases hzero : (∑ ℓ : Fin P.lSig,
            if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false then (1 : ℝ) else 0) = 0
        · rw [hzero]
          have hC_all : ∀ ℓ : Fin P.lSig, isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) =
              true := by
            intro ℓ; by_contra hnt; have hf : isLatinTuple P.q _ =
                false := Bool.eq_false_iff.mpr hnt
            have h1 : (1 : ℝ) ≤ ∑ ℓ', if isLatinTuple P.q _ = false then (1 : ℝ) else 0 :=
              (show (1 : ℝ) = if isLatinTuple P.q _ = false then 1 else 0 by simp [hf]) ▸
                Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ℓ)
            linarith
          have hsig0 : ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * _ = 0 :=
            Finset.sum_eq_zero (fun ℓ _ => by
              have hev := (permTest_sig_step_eval P ℓ (fun r => M.C (Rq r) (sq r) i ℓ)
                (fun r => Rq r i (sigRawSlot P ℓ))
                (Or.inr (hraw_lat (sigRawSlot P ℓ)))).1 (hraw_lat (sigRawSlot P ℓ))
              rw [hev.2.1 (hC_all ℓ), mul_zero])
          have hpsi_nn : ∀ η : ProbeNoiseSpace P,
              0 ≤ (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) := fun η => by
            unfold probePsiQ
            set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η
            have hnear : ∀ ℓ : Fin P.lSig,
                isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
                F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) = 1 := fun ℓ => by
              have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
                  applyDisjointErr (fun r => M.C (Rq r) (sq r) i ℓ) (η.1 ℓ) := by
                ext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
              rw [hsig_eq]
              have hpl := hnear_PL _ (η.1 ℓ) (Or.inr (hC_all ℓ))
              simp only [hC_all ℓ, ↓reduceIte] at hpl; exact hpl
            have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
                isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
              rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
            have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
              intro s; ext r; exact mainRaw_mainIdxEncode P _ _ _ s
            have hnp : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
              rw [hraw_eq 3]; by_contra hpt
              have hp := of_decide_eq_true (by simpa using hpt : isPureTuple P.q hq _ = true)
              have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
              linarith [(hV.1 hp).2.2, (hV.2.1 (hraw_lat 3)).2.2]
            have hzR : (fun k : Fin 3 => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩)) =
                fun _ => 1 := by
              ext k; rw [hraw_eq]; exact ((V_empQ_pure_latin_and_err hq32 _).2.1 (hraw_lat _)).2.2
            have hzS : (fun ℓ : Fin (3 * (P.nOps - 1) + 1) =>
                F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
                    by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
                fun _ => 1 := by
              ext ℓ; exact (hnear _).2
            simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnp, hzR, hzS]
            cases findAffineDatum P.q P.mWords (probeObservedMarker P xs) with
            | none => positivity
            | some j =>
              unfold psiPolyQ; dsimp only
              have hacc : (0 : ℚ) ≤ 1 - (if T.accept (colorMatchVec P.mWords j) then 1 else 0) := by
                split_ifs <;> norm_num
              have hword : ∑ r : Fin P.mWords, (if colorMatchBit j r.1 then _ else 0) = 0 :=
                Finset.sum_eq_zero (fun r _ => by
                  split_ifs with hb
                  · rw [hread1 _ _ _ (wordNameIdx_lt T r.1) 0]; split_ifs <;> norm_num
                  · rfl)
              have hrel0 : ∑ idx : Fin (opRelList T).length, ((2 ^ idx.1 : ℕ) : ℚ) * _ = 0 :=
                Finset.sum_eq_zero (fun idx _ => by
                  have hlt := opRelList_lt T ((opRelList T)[idx]) (List.getElem_mem idx.2)
                  rw [hread1 _ _ _ hlt.1 0, hread1 _ _ _ hlt.2.1 1, hread1 _ _ _ hlt.2.2 0]
                  split_ifs <;> norm_num)
              have hdiag0 : ∑ u : Fin P.nOps, ((2 ^ ((opRelList T).length + u.1) : ℕ) : ℚ) * _ =
                  0 :=
                Finset.sum_eq_zero (fun u _ => by
                  rw [hread1 _ _ _ u.2 0, hread1 _ _ _ u.2 2]; split_ifs <;> norm_num)
              have hcol0 : ∑ rd : Fin P.mWords × Fin 3, _ = 0 :=
                Finset.sum_eq_zero (fun rd _ => by
                  have hw := wordNameIdx_lt T rd.1.1
                  rw [hread1 _ _ _ hw 0, hread1 _ _ _ hw 1, hread1 _ _ _ hw 2]
                  split_ifs <;> norm_num)
              exact_mod_cast (by linarith : (0 : ℚ) ≤ _ )
          rw [hsig0, zero_add]
          exact mul_nonneg heps_pos.le (Finset.sum_nonneg (fun η _ => mul_nonneg (hpn.1 η) (hpsi_nn
              η)))
        · have hge1 : (1 : ℝ) ≤ ∑ ℓ : Fin P.lSig,
              if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false then (1 : ℝ) else 0 := by
            by_contra hlt
            have h0 : ∀ ℓ : Fin P.lSig, isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) =
                true := by
              intro ℓ; by_contra hnt; have hf : isLatinTuple P.q _ =
                  false := Bool.eq_false_iff.mpr hnt
              have h1 : (1 : ℝ) ≤ ∑ ℓ', if isLatinTuple P.q _ = false then (1 : ℝ) else 0 :=
                (show (1 : ℝ) = if isLatinTuple P.q _ = false then 1 else 0 by simp [hf]) ▸
                  Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ℓ)
              exact hlt h1
            apply hzero; exact Finset.sum_eq_zero (fun ℓ _ => by simp [h0 ℓ])
          have hpsi_sum : -(P.eps : ℝ) * (P.K : ℝ) ≤ (P.eps : ℝ) * ∑ η : ProbeNoiseSpace P,
              probeNoiseProb P η * (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => M.C (Rq r) (sq r) i ℓ) η) : ℝ) := by
            have h1 : -(P.K : ℝ) ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
                (probePsiQ T P _ : ℝ) := calc
              -(P.K : ℝ) = ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (-(P.K : ℝ)) := by
                  rw [← Finset.sum_mul, hpn.2, one_mul]
              _ ≤ _ := Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left (hpsi_ge η) (hpn.1
                  η))
            nlinarith [mul_le_mul_of_nonneg_left h1 heps_pos.le]
          linarith
      have hsum_step : (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, permTestJMask P zAll1 Rq *
          ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) * ∑ i : Fin n_len,
            ∑ ℓ : Fin P.lSig, if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
              then (1 : ℝ) else 0) ≤ (n_len : ℝ) * e0 := by
        refine le_trans (Finset.sum_le_sum (fun Rq _ => ?_)) hM_lat
        by_cases hJnz : permTestJMask P zAll1 Rq = 0
        · simp [hJnz]
        · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun sq _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun i _ => hpt Rq hJnz sq i))
            (Finset.prod_nonneg (fun r _ => M.hpSeed.1 _)))) (hzAll1_valid.1.1 Rq)
      have hswap_out : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
          ∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, permTestJMask P zAll1 Rq *
            ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
              (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                then (1 : ℝ) else 0)) =
          ∑ Rq, permTestJMask P zAll1 Rq * ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
            ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
              if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                then (1 : ℝ) else 0 := by
        have h1 : ∀ Rq, permTestJMask P zAll1 Rq * ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
            ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
              (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false then (1 : ℝ) else 0) =
            ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, permTestJMask P zAll1 Rq *
              ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
                (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) =
                    false then (1 : ℝ) else 0) :=
          fun Rq => by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ =>
                ?_)
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun ℓ _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun sq _ => by ring)
        simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      rw [hswap_out]; exact hsum_step
    -- Apply `coloring_lemma_5_1` to each `(i, ℓ)`
    let eSlotRaw : Word (Fin 4 → Fin P.q) n_len ≃ (Fin (n_len * 4) → Fin P.q) :=
      rawSlotFlatEquiv P.q n_len
    let r0_q : Fin P.q := ⟨0, hq⟩
    let r1_q : Fin P.q := ⟨1, by omega⟩
    have hne01_q : r0_q ≠ r1_q := by simp [r0_q, r1_q, Fin.ext_iff]
    have hslot_pair : ∀ a b : Fin P.q,
        (∑ tup : Fin P.q → Fin P.q, maskSlotDist P.q true tup *
          (if tup r0_q = a ∧ tup r1_q = b then (1 : ℝ) else 0)) =
        (1 / (P.q : ℝ)) * (if b = a then (0 : ℝ) else 1 / ((P.q : ℝ) - 1)) := fun a b => by
      have hc_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin P.q)) : ℝ) :=
        Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨Equiv.refl _⟩)
      have hrew : (∑ tup : Fin P.q → Fin P.q, maskSlotDist P.q true tup *
          (if tup r0_q = a ∧ tup r1_q = b then (1 : ℝ) else 0)) =
          ∑ π : Equiv.Perm (Fin P.q), if π r0_q = a ∧ π r1_q = b then
            1 / (Fintype.card (Equiv.Perm (Fin P.q)) : ℝ) else 0 := by
        unfold maskSlotDist; simp only [↓reduceIte]
        have hpt : ∀ tup : Fin P.q → Fin P.q,
            ((∑ π : Equiv.Perm (Fin P.q), if (fun r => π r) = tup then (1 : ℝ) else 0) /
              (Fintype.card (Equiv.Perm (Fin P.q)) : ℝ)) *
              (if tup r0_q = a ∧ tup r1_q = b then (1 : ℝ) else 0) =
            ∑ π : Equiv.Perm (Fin P.q),
              if (fun r => π r) = tup ∧ π r0_q = a ∧ π r1_q = b then
                1 / (Fintype.card (Equiv.Perm (Fin P.q)) : ℝ) else 0 := fun tup => by
          rw [finset_sum_div, Finset.sum_mul]; refine Finset.sum_congr rfl (fun π _ => ?_)
          by_cases hp : (fun r => π r) = tup
          · have h0 : π r0_q = tup r0_q := congrFun hp r0_q
            have h1 : π r1_q = tup r1_q := congrFun hp r1_q
            rw [h0, h1]; split_ifs <;> simp [one_div]
          · simp [hp]
        rw [Finset.sum_congr rfl (fun tup _ => hpt tup), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun π _ => ?_)
        rw [Finset.sum_eq_single (fun r => π r)]
        · split_ifs <;> simp
        · intro tup _ hne; simp [hne.symm]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [hrew, perm_two_coord_offdiag (by omega : 2 ≤ P.q) r0_q r1_q hne01_q a b]
      have hqm1 : ((P.q - 1 : ℕ) : ℝ) = (P.q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ P.q)]; push_cast; ring
      by_cases hba : b = a
      · simp [hba]
      · simp only [hba, ↓reduceIte, hqm1]; ring
    have hJlat_pair : ∀ x x' : Fin (n_len * 4) → Fin P.q,
        (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, permTestJMask P zAll1 Rq *
          (if eSlotRaw (Rq r0_q) = x ∧ eSlotRaw (Rq r1_q) = x' then (1 : ℝ) else 0)) =
        (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) *
          ∏ k : Fin (n_len * 4), if x' k = x k then (0 : ℝ) else 1 / ((P.q : ℝ) - 1) := by
      intro x x'
      let eSlot : (Fin n_len → Fin 4 → (Fin P.q → Fin P.q)) ≃
          (Fin P.q → Word (Fin 4 → Fin P.q) n_len) :=
        { toFun := fun g r i s => g i s r
          invFun := fun Rq i s r => Rq r i s
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eSlot]
      have hiff : ∀ g : Fin n_len → Fin 4 → (Fin P.q → Fin P.q),
          (eSlotRaw (eSlot g r0_q) = x ∧ eSlotRaw (eSlot g r1_q) = x') ↔
          ∀ i : Fin n_len, ∀ s : Fin 4,
            let k : Fin (n_len * 4) := ⟨i.1 * 4 + s.1, by
              calc i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
                _ = (i.1 + 1) * 4 := by ring
                _ ≤ n_len * 4 := Nat.mul_le_mul_right _ i.2⟩
            g i s r0_q = x k ∧ g i s r1_q = x' k := fun g => by
        constructor <;> intro h
        · intro i s k
          have h0 := congrFun h.1 k; have h1 := congrFun h.2 k
          dsimp [eSlotRaw, rawSlotFlatEquiv, eSlot] at h0 h1
          have hi : (⟨(i.1 * 4 + s.1) / 4, by
              have : (i.1 * 4 + s.1) / 4 = i.1 := by
                rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
                  Nat.div_eq_of_lt s.2, zero_add]
              omega⟩ : Fin n_len) = i := by
            ext; rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
              Nat.div_eq_of_lt s.2, zero_add]
          have hs : (⟨(i.1 * 4 + s.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = s := by
            ext; rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
          rw [hi, hs] at h0 h1; exact ⟨h0, h1⟩
        · constructor <;> ext k
          · have hk := h ⟨k.1 / 4, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
              ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
            have hkeq : (⟨(k.1 / 4) * 4 + k.1 % 4, by
                have := Nat.div_add_mod k.1 4; omega⟩ : Fin (n_len * 4)) = k := by
              ext; have := Nat.div_add_mod k.1 4; omega
            rw [hkeq] at hk; exact hk.1
          · have hk := h ⟨k.1 / 4, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
              ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
            have hkeq : (⟨(k.1 / 4) * 4 + k.1 % 4, by
                have := Nat.div_add_mod k.1 4; omega⟩ : Fin (n_len * 4)) = k := by
              ext; have := Nat.div_add_mod k.1 4; omega
            rw [hkeq] at hk; exact hk.2
      have hprod_g : ∀ g : Fin n_len → Fin 4 → (Fin P.q → Fin P.q),
          permTestJMask P zAll1 (eSlot g) *
            (if eSlotRaw (eSlot g r0_q) = x ∧ eSlotRaw (eSlot g r1_q) = x' then (1 : ℝ) else 0) =
          ∏ i : Fin n_len, ∏ s : Fin 4, maskSlotDist P.q true (g i s) *
            (if g i s r0_q = x ⟨i.1 * 4 + s.1, by
                calc i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
                  _ = (i.1 + 1) * 4 := by ring
                  _ ≤ n_len * 4 := Nat.mul_le_mul_right _ i.2⟩ ∧
                g i s r1_q = x' ⟨i.1 * 4 + s.1, by
                  calc i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
                    _ = (i.1 + 1) * 4 := by ring
                    _ ≤ n_len * 4 := Nat.mul_le_mul_right _ i.2⟩ then (1 : ℝ) else 0) := by
        intro g; rw [hiff]; unfold permTestJMask; dsimp [eSlot, zAll1]
        by_cases hg : ∀ i s, _
        · simp only [hg, ↓reduceIte, mul_one]; refine Finset.prod_congr rfl (fun i _ =>
            Finset.prod_congr rfl (fun s _ => by simp [hg i s]))
        · simp only [hg, ↓reduceIte, mul_zero]
          have hex : ∃ i0 s0, ¬ (g i0 s0 r0_q = x _ ∧ g i0 s0 r1_q = x' _) := by
            by_contra hno; apply hg; intro i s; by_contra hne; exact hno ⟨i, s, hne⟩
          obtain ⟨i0, s0, hne⟩ := hex
          symm; refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
          exact Finset.prod_eq_zero (Finset.mem_univ s0) (by simp [hne])
      rw [Finset.sum_congr rfl (fun g _ => hprod_g g), ← Fintype.prod_sum]
      have hfac_i : ∀ i : Fin n_len, (∑ f : Fin 4 → (Fin P.q → Fin P.q), ∏ s : Fin 4,
          maskSlotDist P.q true (f s) *
            (if f s r0_q = x ⟨i.1 * 4 + s.1, by
                calc i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
                  _ = (i.1 + 1) * 4 := by ring
                  _ ≤ n_len * 4 := Nat.mul_le_mul_right _ i.2⟩ ∧
                f s r1_q = x' ⟨i.1 * 4 + s.1, by
                  calc i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
                    _ = (i.1 + 1) * 4 := by ring
                    _ ≤ n_len * 4 := Nat.mul_le_mul_right _ i.2⟩ then (1 : ℝ) else 0)) =
          ∏ s : Fin 4, (1 / (P.q : ℝ)) * (if x' ⟨i.1 * 4 + s.1, by
              calc i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
                _ = (i.1 + 1) * 4 := by ring
                _ ≤ n_len * 4 := Nat.mul_le_mul_right _ i.2⟩ =
              x ⟨i.1 * 4 + s.1, by
                calc i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
                  _ = (i.1 + 1) * 4 := by ring
                  _ ≤ n_len * 4 := Nat.mul_le_mul_right _ i.2⟩ then (0 : ℝ)
            else 1 / ((P.q : ℝ) - 1)) := fun i => by
        rw [← Fintype.prod_sum]; refine Finset.prod_congr rfl (fun s _ => hslot_pair _ _)
      simp_rw [hfac_i, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          ← Finset.mul_prod]
      have hpow : (∏ _i : Fin n_len, (1 / (P.q : ℝ)) ^ 4) =
          (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) := by
        rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm 4 n_len, zpow_neg,
          zpow_natCast, one_div_pow]
      have hprod_k : (∏ i : Fin n_len, ∏ s : Fin 4,
          if x' ⟨i.1 * 4 + s.1, by
              calc i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
                _ = (i.1 + 1) * 4 := by ring
                _ ≤ n_len * 4 := Nat.mul_le_mul_right _ i.2⟩ =
              x ⟨i.1 * 4 + s.1, by
                calc i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
                  _ = (i.1 + 1) * 4 := by ring
                  _ ≤ n_len * 4 := Nat.mul_le_mul_right _ i.2⟩ then (0 : ℝ)
            else 1 / ((P.q : ℝ) - 1)) =
          ∏ k : Fin (n_len * 4), if x' k = x k then (0 : ℝ) else 1 / ((P.q : ℝ) - 1) := by
        let ePair : Fin n_len × Fin 4 ≃ Fin (n_len * 4) :=
          { toFun := fun is => ⟨is.1.1 * 4 + is.2.1, by
              calc is.1.1 * 4 + is.2.1 < is.1.1 * 4 + 4 := Nat.add_lt_add_left is.2.2 _
                _ = (is.1.1 + 1) * 4 := by ring
                _ ≤ n_len * 4 := Nat.mul_le_mul_right _ is.1.2⟩
            invFun := fun k => (⟨k.1 / 4, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩,
              ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩)
            left_inv := fun ⟨i, s⟩ => by
              ext
              · simp [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
                  Nat.div_eq_of_lt s.2]
              · simp [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
            right_inv := fun k => by ext; have := Nat.div_add_mod k.1 4; omega }
        rw [← Equiv.prod_comp ePair, Fintype.prod_prod_type]
      have hprod_fin : ∏ _i : Fin n_len, ∏ _s : Fin 4, (1 / (P.q : ℝ)) =
          (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) := by
        simp [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm 4 n_len, zpow_neg,
          zpow_natCast, one_div_pow]
      have h1 : (∏ i : Fin n_len, (1 / (P.q : ℝ)) ^ 4 * ∏ s : Fin 4,
          if x' ⟨i.1 * 4 + s.1, _⟩ = x ⟨i.1 * 4 + s.1, _⟩ then (0 : ℝ) else 1 / ((P.q : ℝ) - 1)) =
          (∏ _i : Fin n_len, (1 / (P.q : ℝ)) ^ 4) * (∏ i : Fin n_len, ∏ s : Fin 4,
            if x' ⟨i.1 * 4 + s.1, _⟩ = x ⟨i.1 * 4 + s.1, _⟩ then (0 : ℝ)
            else 1 / ((P.q : ℝ) - 1)) := Finset.prod_mul_distrib
      rw [h1, hpow, hprod_k]
    -- Apply `coloring_lemma_5_1` for every `(i, ℓ)`
    have hcol_ex : ∀ (i : Fin n_len) (ℓ : Fin P.lSig),
        ∃ (k : Fin (n_len * 4)) (σ : Equiv.Perm (Fin P.q)),
          ∑ x : Fin (n_len * 4) → Fin P.q, ∑ s : M.Seed,
            (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
              (if M.C (eSlotRaw.symm x) s i ℓ ≠ σ (x k) then (1 : ℝ) else 0) ≤
          (100000 * (P.q : ℝ) ^ 2) *
            (∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, permTestJMask P zAll1 Rq *
              ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
                (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                  then (1 : ℝ) else 0)) := by
      intro i ℓ
      obtain ⟨k, σ, hkσ⟩ := coloring_lemma_5_1 hq32 (by omega : 1 ≤ n_len * 4) M.pSeed M.hpSeed
        (fun x s => M.C (eSlotRaw.symm x) s i ℓ)
      refine ⟨k, σ, le_trans hkσ (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
      have hη_eq : (∑ x : Fin (n_len * 4) → Fin P.q, ∑ x' : Fin (n_len * 4) → Fin P.q,
          ∑ s1 : M.Seed, ∑ s2 : M.Seed, (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) *
            (∏ j : Fin (n_len * 4), if x' j = x j then (0 : ℝ) else 1 / ((P.q : ℝ) - 1)) *
            M.pSeed s1 * M.pSeed s2 *
            (if M.C (eSlotRaw.symm x) s1 i ℓ = M.C (eSlotRaw.symm x') s2 i ℓ then (1 : ℝ) else 0)) =
          ∑ Rq : Fin P.q → Word (Fin 4 → Fin P.q) n_len, permTestJMask P zAll1 Rq *
            ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
              (if M.C (Rq r0_q) (sq r0_q) i ℓ = M.C (Rq r1_q) (sq r1_q) i ℓ
                then (1 : ℝ) else 0) := by
        have hm_sq : ∀ Rq, (∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
            (if M.C (Rq r0_q) (sq r0_q) i ℓ = M.C (Rq r1_q) (sq r1_q) i ℓ
              then (1 : ℝ) else 0)) =
            ∑ s1 : M.Seed, ∑ s2 : M.Seed, M.pSeed s1 * M.pSeed s2 *
              (if M.C (Rq r0_q) s1 i ℓ = M.C (Rq r1_q) s2 i ℓ then (1 : ℝ) else 0) := fun Rq => by
          have hpt : ∀ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
              (if M.C (Rq r0_q) (sq r0_q) i ℓ = M.C (Rq r1_q) (sq r1_q) i ℓ
                then (1 : ℝ) else 0) =
              ∑ s1 : M.Seed, ∑ s2 : M.Seed, (if sq r0_q = s1 ∧ sq r1_q = s2 then
                  ∏ r, M.pSeed (sq r) else 0) *
                (if M.C (Rq r0_q) s1 i ℓ = M.C (Rq r1_q) s2 i ℓ then (1 : ℝ) else 0) := fun sq => by
            rw [Finset.sum_eq_single (sq r0_q)]
            · rw [Finset.sum_eq_single (sq r1_q)]
              · simp
              · intro s2 _ hne; simp [hne.symm]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            · intro s1 _ hne; refine Finset.sum_eq_zero (fun _ _ => by simp [hne.symm])
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          rw [Finset.sum_congr rfl (fun sq _ => hpt sq), Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s1 _ => ?_); rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun s2 _ => ?_); rw [← Finset.sum_mul]; congr 1
          have hps : ∀ sq : Fin P.q → M.Seed,
              (if sq r0_q = s1 ∧ sq r1_q = s2 then ∏ r, M.pSeed (sq r) else 0) =
              ∏ r : Fin P.q, if r = r0_q then (if sq r = s1 then M.pSeed s1 else 0)
                else if r = r1_q then (if sq r = s2 then M.pSeed s2 else 0)
                else M.pSeed (sq r) := fun sq => by
            by_cases h01 : sq r0_q = s1 ∧ sq r1_q = s2
            · simp only [h01, ↓reduceIte]; refine Finset.prod_congr rfl (fun r _ => ?_)
              split_ifs with h0 h1
              · subst h0; rw [h01.1]
              · subst h1; rw [h01.2]
              · rfl
            · simp only [h01, ↓reduceIte]; by_cases h0 : sq r0_q = s1
              · have h1 : sq r1_q ≠ s2 := fun h => h01 ⟨h0, h⟩
                symm; exact Finset.prod_eq_zero (Finset.mem_univ r1_q) (by simp [hne01_q.symm, h1])
              · symm; exact Finset.prod_eq_zero (Finset.mem_univ r0_q) (by simp [h0])
          rw [Finset.sum_congr rfl (fun sq _ => hps sq), ← Fintype.prod_sum]
          have hfac : ∀ r : Fin P.q, (∑ sr : M.Seed, if r = r0_q then
              (if sr = s1 then M.pSeed s1 else 0) else if r = r1_q then
              (if sr = s2 then M.pSeed s2 else 0) else M.pSeed sr) =
              if r = r0_q then M.pSeed s1 else if r = r1_q then M.pSeed s2 else 1 := fun r => by
            split_ifs <;> simp [M.hpSeed.2]
          simp_rw [hfac]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0_q)]
          simp only [↓reduceIte]
          have hm1 : r1_q ∈ Finset.univ.erase r0_q := Finset.mem_erase.mpr
            ⟨hne01_q.symm, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase r0_q) _ hm1]
          simp only [hne01_q.symm, ↓reduceIte]
          have hr1 : ∏ r ∈ (Finset.univ.erase r0_q).erase r1_q, (if r = r0_q then M.pSeed s1
              else if r = r1_q then M.pSeed s2 else (1 : ℝ)) = 1 :=
            Finset.prod_eq_one (fun r hr => by
              have hr1 := Finset.mem_erase.mp hr; have hr0 := Finset.mem_erase.mp hr1.2
              simp [hr0.1, hr1.1])
          rw [hr1, mul_one]
        simp_rw [hm_sq]
        have hpt_Rq : ∀ Rq, permTestJMask P zAll1 Rq * ∑ s1 : M.Seed, ∑ s2 : M.Seed,
            M.pSeed s1 * M.pSeed s2 *
              (if M.C (Rq r0_q) s1 i ℓ = M.C (Rq r1_q) s2 i ℓ then (1 : ℝ) else 0) =
            ∑ x : Fin (n_len * 4) → Fin P.q, ∑ x' : Fin (n_len * 4) → Fin P.q,
              (permTestJMask P zAll1 Rq *
                (if eSlotRaw (Rq r0_q) = x ∧ eSlotRaw (Rq r1_q) = x' then (1 : ℝ) else 0)) *
              ∑ s1 : M.Seed, ∑ s2 : M.Seed, M.pSeed s1 * M.pSeed s2 *
                (if M.C (eSlotRaw.symm x) s1 i ℓ = M.C (eSlotRaw.symm x') s2 i ℓ
                  then (1 : ℝ) else 0) := fun Rq => by
          rw [Finset.sum_eq_single (eSlotRaw (Rq r0_q))]
          · rw [Finset.sum_eq_single (eSlotRaw (Rq r1_q))]
            · simp [eSlotRaw.symm_apply_apply]
            · intro x' _ hne; simp [hne.symm]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
          · intro x _ hne; refine Finset.sum_eq_zero (fun _ _ => by simp [hne.symm])
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        rw [Finset.sum_congr rfl (fun Rq _ => hpt_Rq Rq), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        rw [← Finset.sum_mul, hJlat_pair x x', Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s1 _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun s2 _ => by ring))
      rw [hη_eq]; refine Finset.sum_le_sum (fun Rq _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun sq _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg (fun r _ => M.hpSeed.1 _)))) (hzAll1_valid.1.1 Rq))
      by_cases hcol : M.C (Rq r0_q) (sq r0_q) i ℓ = M.C (Rq r1_q) (sq r1_q) i ℓ
      · simp only [hcol, ↓reduceIte]
        have hnl : isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false := by
          unfold isLatinTuple; rw [decide_eq_false_iff_not]; intro hsurj
          have hbij : Function.Bijective (fun r => M.C (Rq r) (sq r) i ℓ) :=
            (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩
          exact hne01_q (hbij.1 hcol)
        simp [hnl]
      · simp [hcol]
    choose k1 σ1 hkσ1 using hcol_ex
    let p1 : Fin n_len → Fin P.lSig → Fin n_len × Fin 4 := fun i ℓ =>
      (⟨(k1 i ℓ).1 / 4, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (k1 i ℓ).2)⟩,
       ⟨(k1 i ℓ).1 % 4, Nat.mod_lt _ (by omega)⟩)
    let C1 : Word (Fin 4 → Fin P.q) n_len → PUnit → Fin n_len → Fin P.lSig → Fin P.q :=
      fun R _ i ℓ => σ1 i ℓ (R (p1 i ℓ).1 (p1 i ℓ).2)
    -- uses top-level `ptPUnitDist` and `ptHpUnit`
    let M1 : ForcedCenterModel T P n_len := ⟨PUnit, ptPUnitDist, ptHpUnit, C1⟩
    let mCoeff : ℕ := 1 + P.Sa * (P.lSig + 3) + 2 * P.B * P.q * (P.lSig + 7)
    let m1 : ℕ := mCoeff + 2 * P.B * P.q * (100000 * P.q ^ 2) * 4 * P.q * mCoeff
    let m2 : ℕ := m1 + 2 * P.B * P.q * P.lSig * P.Gprod * 8 * P.q * m1
    let m3 : ℕ := m2 + 2 * P.B * P.q * 2 * m2 * P.epsInv
    let m4 : ℕ := m3 + 2 * P.B * P.q * 2 * m3 * P.epsInv
    have hmCoeff_ge1 : (1 : ℝ) ≤ (mCoeff : ℝ) := by exact_mod_cast (by omega : 1 ≤ mCoeff)
    have hM1_probe : ∀ J, IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len M1 J ≤ (n_len : ℝ) * (m1 : ℝ) * e0 := by
      intro J hJ
      let C1_M : Word (Fin 4 → Fin P.q) n_len → M.Seed → Fin n_len → Fin P.lSig → Fin P.q :=
        fun R _ i ℓ => C1 R PUnit.unit i ℓ
      let M1_M : ForcedCenterModel T P n_len := ⟨M.Seed, M.pSeed, M.hpSeed, C1_M⟩
      have heq_M1 : probeEq44LHS T P n_len M1 J = probeEq44LHS T P n_len M1_M J := by
        unfold probeEq44LHS
        refine Finset.sum_congr rfl (fun Rq _ => congrArg (J Rq * ·) ?_)
        have hconst_sq : ∀ sq : Fin P.q → M.Seed,
            (∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C1_M (Rq r) (sq r) i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
            ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C1 (Rq r) PUnit.unit i ℓ) η) : ℝ) -
                ((P.B : ℝ) + permTestDs P)) := fun _ => rfl
        simp_rw [hconst_sq, ← Finset.sum_mul,
          (prod_pi_isProbDist (fun _ => M.Seed) (fun _ => M.pSeed) (fun _ => M.hpSeed)).2,
          one_mul]
        simp [M1, ptPUnitDist]
      rw [heq_M1]
      have hsw := hswap_same M.pSeed M.hpSeed M.C C1_M J hJ
      have herr_sum : (∑ i : Fin n_len, ∑ R : Word (Fin 4 → Fin P.q) n_len, ∑ s : M.Seed,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
            (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0)) ≤
          (100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) * e0) := by
        have h1 : ∀ i : Fin n_len, ∀ R s,
            (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0) ≤
            ∑ ℓ : Fin P.lSig, if M.C R s i ℓ ≠ C1_M R s i ℓ then (1 : ℝ) else 0 := fun i R s => by
          by_cases h : (fun ℓ => M.C R s i ℓ) = (fun ℓ => C1_M R s i ℓ)
          · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte]
            exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
          · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
            have hex : ∃ ℓ0, M.C R s i ℓ0 ≠ C1_M R s i ℓ0 := by
              by_contra hall; apply h; ext ℓ; by_contra hne; exact hall ⟨ℓ, hne⟩
            obtain ⟨ℓ0, hℓ0⟩ := hex
            exact (show (1 : ℝ) = if M.C R s i ℓ0 ≠ C1_M R s i ℓ0 then 1 else 0 by simp [hℓ0]) ▸
              Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ ℓ0)
        have hle_sum : (∑ i : Fin n_len, ∑ R : Word (Fin 4 → Fin P.q) n_len, ∑ s : M.Seed,
            (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
              (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0)) ≤
            ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, ∑ x : Fin (n_len * 4) → Fin P.q, ∑ s : M.Seed,
              (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
                (if M.C (eSlotRaw.symm x) s i ℓ ≠ σ1 i ℓ (x (k1 i ℓ)) then (1 : ℝ) else 0) := by
          have hpt_i : ∀ i : Fin n_len, (∑ R : Word (Fin 4 → Fin P.q) n_len, ∑ s : M.Seed,
              (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
                (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0)) ≤
              ∑ ℓ : Fin P.lSig, ∑ x : Fin (n_len * 4) → Fin P.q, ∑ s : M.Seed,
                (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
                  (if M.C (eSlotRaw.symm x) s i ℓ ≠ σ1 i ℓ (x (k1 i ℓ)) then (1 : ℝ) else 0) := by
            intro i
            have hle' : (∑ R : Word (Fin 4 → Fin P.q) n_len, ∑ s : M.Seed,
                (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
                  (if (fun ℓ => M.C R s i ℓ) ≠ (fun ℓ => C1_M R s i ℓ) then (1 : ℝ) else 0)) ≤
                ∑ R, ∑ s, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * M.pSeed s *
                  ∑ ℓ : Fin P.lSig, if M.C R s i ℓ ≠ C1_M R s i ℓ then (1 : ℝ) else 0 :=
              Finset.sum_le_sum (fun R _ => Finset.sum_le_sum (fun s _ =>
                mul_le_mul_of_nonneg_left (h1 i R s) (mul_nonneg (by positivity) (M.hpSeed.1 s))))
            refine le_trans hle' (le_of_eq ?_)
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            have hswap_Rs : ∀ R : Word (Fin 4 → Fin P.q) n_len,
                (∑ s : M.Seed, ∑ ℓ : Fin P.lSig, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
                  M.pSeed s * (if M.C R s i ℓ ≠ C1_M R s i ℓ then (1 : ℝ) else 0)) =
                ∑ ℓ : Fin P.lSig, ∑ s : M.Seed, (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) *
                  M.pSeed s *
                      (if M.C R s i ℓ ≠ σ1 i ℓ (eSlotRaw R (k1 i ℓ)) then (1 : ℝ) else 0) := by
              intro R; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun ℓ _ =>
                Finset.sum_congr rfl (fun s _ => ?_))
              have hk_eq : (eSlotRaw R) (k1 i ℓ) = R (p1 i ℓ).1 (p1 i ℓ).2 := rfl
              have hpow_eq : (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) =
                  (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) := by
                rw [zpow_neg, zpow_natCast, one_div]
              rw [hpow_eq, ← hk_eq]; rfl
            simp_rw [hswap_Rs]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun ℓ _ => ?_)
            rw [← Equiv.sum_comp eSlotRaw.symm]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => by
              rw [eSlotRaw.apply_symm_apply]))
          exact Finset.sum_le_sum (fun i _ => hpt_i i)
        have hcol_sum : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, ∑ x : Fin (n_len * 4) → Fin P.q,
            ∑ s : M.Seed, (P.q : ℝ) ^ (-((n_len * 4 : ℕ) : ℤ)) * M.pSeed s *
              (if M.C (eSlotRaw.symm x) s i ℓ ≠ σ1 i ℓ (x (k1 i ℓ)) then (1 : ℝ) else 0)) ≤
            (100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) * e0) := by
          calc
            _ ≤ ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (100000 * (P.q : ℝ) ^ 2) *
                  (∑ Rq, permTestJMask P zAll1 Rq * ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
                    (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                      then (1 : ℝ) else 0)) :=
                Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun ℓ _ => hkσ1 i ℓ))
            _ = (100000 * (P.q : ℝ) ^ 2) * ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                  ∑ Rq, permTestJMask P zAll1 Rq * ∑ sq : Fin P.q → M.Seed, (∏ r, M.pSeed (sq r)) *
                    (if isLatinTuple P.q (fun r => M.C (Rq r) (sq r) i ℓ) = false
                      then (1 : ℝ) else 0) := by
                simp_rw [← Finset.mul_sum]
            _ ≤ (100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) * e0) :=
                mul_le_mul_of_nonneg_left hM_nonLat_sum (by positivity)
        exact le_trans hle_sum hcol_sum
      have hm1_eq : (m1 : ℝ) = (mCoeff : ℝ) +
          2 * (P.B : ℝ) * (P.q : ℝ) * (100000 * (P.q : ℝ) ^ 2) * 4 * (P.q : ℝ) * (mCoeff : ℝ) := by
        dsimp [m1]; push_cast; ring
      have h1_le : (1 : ℝ) ≤ 4 * (P.q : ℝ) * (mCoeff : ℝ) := by nlinarith
      have hmain : probeEq44LHS T P n_len M J +
          2 * (P.B : ℝ) * (P.q : ℝ) * ((100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) * e0)) ≤
          (n_len : ℝ) * (m1 : ℝ) * e0 := by
        have hM := hM_probe J hJ
        have h1 : (n_len : ℝ) * e0 ≤ (n_len : ℝ) * (mCoeff : ℝ) * e0 := by
          nlinarith [show 0 ≤ (n_len : ℝ) * e0 from mul_nonneg (Nat.cast_nonneg _) he0_nn]
        have h2 : 2 * (P.B : ℝ) * (P.q : ℝ) * ((100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) * e0)) ≤
            (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * (100000 * (P.q : ℝ) ^ 2) *
              4 * (P.q : ℝ) * (mCoeff : ℝ)) * e0 := by
          have hnn : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ) * (100000 * (P.q : ℝ) ^ 2) * ((n_len : ℝ) *
              e0) :=
            by positivity
          have h3 := mul_le_mul_of_nonneg_left h1_le hnn
          nlinarith
        rw [hm1_eq]; linarith
      nlinarith [mul_le_mul_of_nonneg_left herr_sum (by positivity : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ))]
    -- Shared helper for deterministic permutation center families `C R _ i ℓ = σ i ℓ (R (p i ℓ).1
    -- (p i ℓ).2)`
    have hdet_sig_eval := permTest_det_sig_eval T P hq n_len
    -- Step 2 (`m2`): 4 single-column masks + `permTest_repair_slots`
    let L_load : Fin 4 → Fin n_len → ℕ := fun r j =>
      ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
        if p1 i ℓ = (j, r) then CompilerParams.wSig ℓ.1 else 0
    let T_target : Fin 4 → ℕ := fun r =>
      ∑ ℓ : Fin P.lSig, if sigRawSlot P ℓ = r then CompilerParams.wSig ℓ.1 else 0
    let P_plus : ℕ := ∑ r : Fin 4, ∑ j : Fin n_len, (T_target r - L_load r j)
    have hP_plus_bnd : (P_plus : ℝ) ≤ 8 * (P.q : ℝ) * ((n_len : ℝ) * (m1 : ℝ) * e0) := by
      have hT_le_G : ∀ r : Fin 4, T_target r < P.Gprod := fun r => by
        have h1 : T_target r ≤ ∑ ℓ ∈ Finset.range P.lSig, 2 ^ ℓ := by
          dsimp [T_target]; rw [Fin.sum_univ_eq_sum_range]
          refine Finset.sum_le_sum (fun ℓ _ => by unfold CompilerParams.wSig; split_ifs <;> omega)
        have hgeom : ∑ ℓ ∈ Finset.range P.lSig, 2 ^ ℓ = 2 ^ P.lSig - 1 := by
          clear h1
          induction P.lSig with
          | zero => simp
          | succ n ihn => rw [Finset.sum_range_succ,
              ihn]; have := Nat.one_le_two_pow (n := n); omega
        have hG_ge : 2 ^ P.lSig ≤ P.Gprod := by
          unfold CompilerParams.Gprod CompilerParams.wSig
          refine le_trans (le_of_eq (by rw [← Finset.prod_const, Finset.card_range])) ?_
          clear h1 hgeom
          have hpow : ∀ n : ℕ, 2 ^ n ≤ ∏ ℓ ∈ Finset.range n, (1 + 2 ^ ℓ) := fun n => by
            induction n with
            | zero => simp
            | succ k ih =>
              rw [Finset.prod_range_succ, pow_succ]
              have h1 : 2 ≤ 1 + 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
              nlinarith
          exact hpow P.lSig
        omega
      have hr0_bnd : ∀ r0 : Fin 4,
          (32 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) ≤
            (n_len : ℝ) * (m1 : ℝ) * e0 := by
        intro r0
        let z_r0 : Fin n_len → Fin 4 → Bool := fun j r => decide (r = r0 ∧ L_load r0 j <
            T_target r0)
        have hz_valid := permTestJMask_valid P z_r0
        have hM1_r0 := hM1_probe (permTestJMask P z_r0) hz_valid
        let B1 : Finset (Fin n_len) := Finset.univ.filter (fun j => L_load r0 j < T_target r0)
        let Bad_i : Finset (Fin n_len) := Finset.univ.filter (fun i =>
          i ∈ B1 ∨ ∃ ℓ : Fin P.lSig, (p1 i ℓ).2 = r0 ∧ (p1 i ℓ).1 ∈ B1)
        have hB1_card : B1.card ≤ ∑ j : Fin n_len, (T_target r0 - L_load r0 j) := by
          calc
            B1.card = ∑ _j ∈ B1, 1 := by simp
            _ ≤ ∑ j ∈ B1, (T_target r0 - L_load r0 j) := Finset.sum_le_sum (fun j hj => by
                have := (Finset.mem_filter.mp hj).2; omega)
            _ ≤ ∑ j : Fin n_len, (T_target r0 - L_load r0 j) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
                    Nat.zero_le _)
        have hBad_card : Bad_i.card ≤ P.lSig * P.Gprod *
            ∑ j : Fin n_len, (T_target r0 - L_load r0 j) := by
          let Bad_src := Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
            (p1 iℓ.1 iℓ.2).2 = r0 ∧ (p1 iℓ.1 iℓ.2).1 ∈ B1)
          have hsub : Bad_i ⊆ B1 ∪ Bad_src.image Prod.fst := by
            intro i hi; rcases (Finset.mem_filter.mp hi).2 with h1 | ⟨ℓ, h2, h3⟩
            · exact Finset.mem_union_left _ h1
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨(i, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h3⟩, rfl⟩)
          have hsrc_card : Bad_src.card ≤ B1.card * (P.Gprod - 1) := by
            calc
              Bad_src.card ≤ ∑ iℓ ∈ Bad_src, CompilerParams.wSig iℓ.2.1 := by
                  calc Bad_src.card = ∑ _iℓ ∈ Bad_src, 1 := by simp
                    _ ≤ _ := Finset.sum_le_sum (fun iℓ _ => by
                        unfold CompilerParams.wSig; exact Nat.one_le_two_pow)
              _ = ∑ j ∈ B1, ∑ iℓ ∈ Bad_src.filter (fun x => (p1 x.1 x.2).1 = j),
                    CompilerParams.wSig iℓ.2.1 := by
                  rw [← Finset.sum_biUnion (fun j1 _ j2 _ hne => by
                    rw [Finset.disjoint_left]; intro x h1 h2
                    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
                  congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                    true_and]
                  constructor
                  · intro hx; exact ⟨(p1 x.1 x.2).1, (Finset.mem_filter.mp hx).2.2, hx, rfl⟩
                  · rintro ⟨_, _, hx, _⟩; exact hx
              _ ≤ ∑ j ∈ B1, (T_target r0 - 1) := Finset.sum_le_sum (fun j hj => by
                  have hlt : L_load r0 j < T_target r0 := (Finset.mem_filter.mp hj).2
                  have hleL : (∑ iℓ ∈ Bad_src.filter (fun x => (p1 x.1 x.2).1 = j),
                      CompilerParams.wSig iℓ.2.1) ≤ L_load r0 j := by
                    have hpart : (∑ iℓ ∈ Bad_src.filter (fun x => (p1 x.1 x.2).1 = j),
                        CompilerParams.wSig iℓ.2.1) ≤ ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig,
                        if p1 i ℓ = (j, r0) then CompilerParams.wSig ℓ.1 else 0 := by
                      rw [← Fintype.sum_prod_type]
                      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                        (fun _ _ _ => Nat.zero_le _) |>.trans' (le_of_eq (Finset.sum_congr rfl
                        (fun x hx => by
                          have hxf := (Finset.mem_filter.mp hx).1
                          have hr := (Finset.mem_filter.mp hxf).2.1
                          have hjx := (Finset.mem_filter.mp hx).2.2
                          have heq : p1 x.1 x.2 = (j, r0) := Prod.ext hjx hr
                          simp [heq])))
                    exact hpart
                  omega)
              _ ≤ B1.card * (P.Gprod - 1) := by
                  have hT := hT_le_G r0
                  calc
                    ∑ _j ∈ B1, (T_target r0 - 1) = B1.card * (T_target r0 - 1) := by simp
                    _ ≤ B1.card * (P.Gprod - 1) := Nat.mul_le_mul_left _ (by omega)
          have hl1 : 1 ≤ P.lSig := P.lSig_pos
          have hG1 : 1 ≤ P.Gprod := P.Gprod_pos
          calc
            Bad_i.card ≤ (B1 ∪ Bad_src.image Prod.fst).card := Finset.card_le_card hsub
            _ ≤ B1.card + (Bad_src.image Prod.fst).card := Finset.card_union_le _ _
            _ ≤ B1.card + Bad_src.card := Nat.add_le_add_left Finset.card_image_le _
            _ ≤ B1.card + B1.card * (P.Gprod - 1) := Nat.add_le_add_left hsrc_card _
            _ = B1.card * P.Gprod := by
                have h1 : B1.card + B1.card * (P.Gprod - 1) = B1.card * (1 + (P.Gprod -
                    1)) := by ring
                rw [h1, show 1 + (P.Gprod - 1) = P.Gprod from by omega]
            _ ≤ P.lSig * P.Gprod * ∑ j : Fin n_len, (T_target r0 - L_load r0 j) := by
                calc B1.card * P.Gprod ≤ 1 * P.lSig * P.Gprod * B1.card := by nlinarith
                  _ ≤ P.lSig * P.Gprod * ∑ j : Fin n_len, (T_target r0 - L_load r0 j) := by
                    nlinarith
        have hpt_z : ∀ Rq (hJnz : permTestJMask P z_r0 Rq ≠ 0),
            ((64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) -
              (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) ≤
            ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C1 (Rq r) PUnit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P)) := by
          intro Rq hJnz
          have hraw_v : ∀ i (s : Fin 4),
              isPureTuple P.q hq (fun r => Rq r i s) = true ∨
              isLatinTuple P.q (fun r => Rq r i s) = true := hz_valid.2.2 Rq hJnz
          have hsig_tot : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
              ((∑ idx : DisjointErrIdx P.q, disjointErrSigDist P ℓ idx *
                (V_empQ P.q (applyDisjointErr (fun r => C1 (Rq r) PUnit.unit i ℓ) idx) : ℝ)) -
               (V_empQ P.q (fun r => Rq r i (sigRawSlot P ℓ)) : ℝ) - permTestDeltaL P ℓ)) =
              (64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by
            have hpt_il : ∀ i ℓ, (P.aSig ℓ.1 : ℝ) * _ =
                64 * (CompilerParams.wSig ℓ.1 : ℝ) *
                  ((if z_r0 i (sigRawSlot P ℓ) then (1 : ℝ) else 0) -
                    (if z_r0 (p1 i ℓ).1 (p1 i ℓ).2 then (1 : ℝ) else 0)) := fun i ℓ =>
              (hdet_sig_eval p1 σ1 z_r0 Rq hJnz i ℓ).2.2
            simp_rw [hpt_il, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hA : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (CompilerParams.wSig ℓ.1 : ℝ) *
                (if z_r0 i (sigRawSlot P ℓ) then (1 : ℝ) else 0)) =
                ∑ j : Fin n_len, (T_target r0 : ℝ) * (if L_load r0 j <
                    T_target r0 then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              dsimp [T_target]; push_cast; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun ℓ _ => ?_)
              dsimp [z_r0]; by_cases hs : sigRawSlot P ℓ = r0 <;> by_cases hlt : L_load r0 j <
                  T_target r0 <;>
                simp [hs, hlt]
            have hB : (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (CompilerParams.wSig ℓ.1 : ℝ) *
                (if z_r0 (p1 i ℓ).1 (p1 i ℓ).2 then (1 : ℝ) else 0)) =
                ∑ j : Fin n_len, (L_load r0 j : ℝ) * (if L_load r0 j <
                    T_target r0 then (1 : ℝ) else 0) := by
              have hpt_j : ∀ j : Fin n_len, (L_load r0 j : ℝ) *
                  (if L_load r0 j < T_target r0 then (1 : ℝ) else 0) =
                  ∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (CompilerParams.wSig ℓ.1 : ℝ) *
                    (if (p1 i ℓ).1 = j ∧
                        z_r0 (p1 i ℓ).1 (p1 i ℓ).2 then (1 : ℝ) else 0) := fun j => by
                dsimp [L_load]; push_cast; rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ℓ _ => ?_))
                dsimp [z_r0]; by_cases hp : p1 i ℓ = (j, r0)
                · rw [hp]; by_cases hlt : L_load r0 j < T_target r0 <;> simp [hlt]
                · have hne : ¬ ((p1 i ℓ).1 = j ∧ (p1 i ℓ).2 = r0 ∧ L_load r0 (p1 i ℓ).1 <
                      T_target r0) :=
                    fun h => hp (Prod.ext h.1 h.2.1)
                  simp [hp, hne]
              simp_rw [hpt_j]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun i _ => ?_); rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun ℓ _ => ?_)
              rw [Finset.sum_eq_single (p1 i ℓ).1]
              · simp
              · intro j _ hne; simp [hne.symm]
              · intro hk; exact (hk (Finset.mem_univ _)).elim
            rw [hA, hB, ← Finset.sum_sub_distrib]
            have hnat : (∑ j : Fin n_len, ((T_target r0 : ℝ) *
                (if L_load r0 j < T_target r0 then (1 : ℝ) else 0) -
                (L_load r0 j : ℝ) * (if L_load r0 j < T_target r0 then (1 : ℝ) else 0))) =
                ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by
              push_cast; refine Finset.sum_congr rfl (fun j _ => ?_)
              by_cases hlt : L_load r0 j < T_target r0
              · simp only [hlt, ↓reduceIte, mul_one]; rw [Nat.cast_sub hlt.le]
              · have h0 : T_target r0 - L_load r0 j = 0 := by omega
                simp [hlt, h0]
            rw [hnat]
          have hpsi_i : ∀ i : Fin n_len, (if i ∈ Bad_i then -(P.K : ℝ) else 0) ≤
              ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
                (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                  (fun ℓ r => C1 (Rq r) PUnit.unit i ℓ) η) : ℝ) := by
            intro i
            have hpn := (probeNoiseProb_props P (fun r => Rq r i)
              (fun ℓ r => C1 (Rq r) PUnit.unit i ℓ)).1
            by_cases hi : i ∈ Bad_i
            · simp only [hi, ↓reduceIte]
              calc -(P.K : ℝ) = ∑ η : ProbeNoiseSpace P, probeNoiseProb P η * (-(P.K : ℝ)) := by
                    rw [← Finset.sum_mul, hpn.2, one_mul]
                _ ≤ _ := Finset.sum_le_sum (fun η _ => mul_le_mul_of_nonneg_left (by
                    have := abs_probePsiQ_le_K T P hm hn hr
                      (probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C1 (Rq r) PUnit.unit i ℓ) η)
                    exact_mod_cast (abs_le.mp this).1) (hpn.1 η))
            · simp only [hi, ↓reduceIte]
              refine Finset.sum_nonneg (fun η _ => mul_nonneg (hpn.1 η) ?_)
              have hiB : i ∉ B1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
              have hiS : ∀ ℓ : Fin P.lSig, ¬ ((p1 i ℓ).2 = r0 ∧ (p1 i ℓ).1 ∈ B1) := fun ℓ h =>
                hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ℓ, h⟩⟩)
              have hz_raw0 : ∀ s : Fin 4, z_r0 i s = false := fun s => by
                dsimp [z_r0]; rw [decide_eq_false_iff_not]; intro h
                exact hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
              have hz_sig0 : ∀ ℓ : Fin P.lSig, z_r0 (p1 i ℓ).1 (p1 i ℓ).2 = false := fun ℓ => by
                dsimp [z_r0]; rw [decide_eq_false_iff_not]; intro h
                exact hiS ℓ ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
              unfold probePsiQ
              set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C1 (Rq r) PUnit.unit i ℓ) η
              have hnear : ∀ ℓ : Fin P.lSig,
                  isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
                  F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) = 0 := fun ℓ => by
                have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
                    applyDisjointErr (fun r => C1 (Rq r) PUnit.unit i ℓ) (η.1 ℓ) := by
                  ext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
                have hdet := hdet_sig_eval p1 σ1 z_r0 Rq hJnz i ℓ
                rw [hsig_eq]
                have hpl := hnear_PL _ (η.1 ℓ) hdet.1
                rw [hdet.2.1, hz_sig0 ℓ] at hpl; simpa using hpl
              have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
                  isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
                rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
              have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
                intro s; ext r; exact mainRaw_mainIdxEncode P _ _ _ s
              have hpure3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = true := by
                rw [hraw_eq 3]
                have h3 := (maskSlotDist_props hq (z_r0 i 3)).2.2 (fun r => Rq r i 3) (by
                  intro h0; apply hJnz; unfold permTestJMask
                  exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero
                      (Finset.mem_univ 3) h0))
                rw [hz_raw0 3] at h3; exact h3
              have hzR0 : (fun k : Fin 3 => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1,
                  by omega⟩)) =
                  fun _ => 0 := by
                ext k; rw [hraw_eq]
                have hk := (maskSlotDist_props hq (z_r0 i ⟨k.1, by omega⟩)).2.2 _ (by
                  intro h0; apply hJnz; unfold permTestJMask
                  exact Finset.prod_eq_zero (Finset.mem_univ i)
                    (Finset.prod_eq_zero (Finset.mem_univ ⟨k.1, by omega⟩) h0))
                rw [hz_raw0 _] at hk; exact (hV_src_eq : ((V_empQ_pure_latin_and_err hq32 _).1
                    hk).2.2)
              have hzS0 : (fun ℓ : Fin (3 * (P.nOps - 1) + 1) =>
                  F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
                      by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
                  fun _ => 0 := funext (fun ℓ => (hnear _).2)
              have hmIdx0 : F_empQ P.q (fun r => mainSig P (xs r).1
                  ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩) = 0 := (hnear _).2
              simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpure3, hmIdx0,
                hzR0, hzS0]
              have hne01 : (0 : ℚ) ≠ 1 := by norm_num
              simp only [hne01, ↓reduceIte]
              have hinf_ge : ∀ j : Fin (9 ^ P.mWords), (0 : ℚ) ≤
                  psiPolyQ P.mWords P.nOps (opRelList T) (wordNameIdx T) T.accept j.1
                    (fun _ => 0) (fun _ => 0) := fun j => by
                unfold psiPolyQ; dsimp only
                have hacc : (0 : ℚ) ≤ 1 -
                    (if T.accept (colorMatchVec P.mWords j.1) then 1 else 0) := by
                  split_ifs <;> norm_num
                have h0_fn : ∀ (u : ℕ) (k : Fin 3),
                    (if u = 0 then (0 : ℚ) else if h : _ then (0 : ℚ) else 0) = 0 := by
                  intro u k; split_ifs <;> rfl
                simp [h0_fn, hacc]
              exact_mod_cast Finset.le_inf' _ _ (fun j _ => hinf_ge j)
          have hprob_sum : ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C1 (Rq r) PUnit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P)) =
              (∑ i : Fin n_len, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * _) +
              (P.eps : ℝ) * ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
                (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                  (fun ℓ r => C1 (Rq r) PUnit.unit i ℓ) η) : ℝ) := by
            simp_rw [(probeHeightQ_disjoint_err_lower T P hm hn hr (fun r => Rq r i)
              (fun ℓ r => C1 (Rq r) PUnit.unit i ℓ) (hraw_v _)).2.1, Finset.sum_add_distrib,
              ← Finset.mul_sum]
          have hpsi_sum := Finset.sum_le_sum (fun i _ => hpsi_i i)
          have hpsi_bad : ∑ i : Fin n_len, (if i ∈ Bad_i then -(P.K : ℝ) else 0) =
              -(P.K : ℝ) * (Bad_i.card : ℝ) := by
            rw [← Finset.sum_filter]; simp [Finset.filter_mem_eq_inter, mul_comm]
          rw [hprob_sum, hsig_tot]; rw [hpsi_bad] at hpsi_sum
          have hm_eps := mul_le_mul_of_nonneg_left hpsi_sum heps_pos.le
          linarith
        have havg : ((64 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) -
            (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) ≤ (n_len : ℝ) * (m1 : ℝ) * e0 := by
          have h1 : ((64 : ℝ) * _ - (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) =
              ∑ Rq, permTestJMask P z_r0 Rq * ∑ sq : Fin P.q → PUnit, (∏ _r, (1 : ℝ)) *
                ((64 : ℝ) * _ - (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ)) := by
            simp [hz_valid.1.2]
          rw [h1]; refine le_trans (Finset.sum_le_sum (fun Rq _ => ?_)) hM1_r0
          by_cases hJnz : permTestJMask P z_r0 Rq = 0
          · simp [hJnz]
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => ?_)) (hz_valid.1.1 Rq)
            rw [Finset.prod_const_one, one_mul]; exact hpt_z Rq hJnz
        have heps_prod : (P.eps : ℝ) * (P.K : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) ≤ 32 := by
          have hle1 : (P.K : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) ≤ (P.epsInv : ℝ) := by
            unfold CompilerParams.epsInv
            have hq32' : 32 ≤ P.q := hq32
            have hK' : 0 ≤ P.K := Nat.cast_nonneg _
            have hl' : 0 ≤ P.lSig := Nat.cast_nonneg _
            have hG' : 0 ≤ P.Gprod := Nat.cast_nonneg _
            exact_mod_cast (show P.K * P.lSig * P.Gprod ≤
              1000 * P.q * P.K * (P.lSig + 1) * P.Gprod from by nlinarith)
          have hm1 : (P.eps : ℝ) * ((P.K : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ)) ≤
              (P.eps : ℝ) * (P.epsInv : ℝ) := mul_le_mul_of_nonneg_left hle1 heps_pos.le
          rw [heps_inv] at hm1; linarith
        have hbadR : (Bad_i.card : ℝ) ≤ (P.lSig : ℝ) * (P.Gprod : ℝ) *
            ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by exact_mod_cast hBad_card
        have hpen_le : (P.eps : ℝ) * (P.K : ℝ) * (Bad_i.card : ℝ) ≤
            (32 : ℝ) * ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hbadR (mul_nonneg heps_pos.le (Nat.cast_nonneg _))
          have h2 := mul_le_mul_of_nonneg_right heps_prod (Nat.cast_nonneg
            (∑ j : Fin n_len, (T_target r0 - L_load r0 j)))
          linarith
        linarith
      have hsum4 : (P_plus : ℝ) = ∑ r0 : Fin 4,
          ((∑ j : Fin n_len, (T_target r0 - L_load r0 j) : ℕ) : ℝ) := by
        dsimp [P_plus]; push_cast; rfl
      have htot4 : (32 : ℝ) * (P_plus : ℝ) ≤ 4 * ((n_len : ℝ) * (m1 : ℝ) * e0) := by
        rw [hsum4, Finset.mul_sum]; calc
          ∑ r0 : Fin 4, (32 : ℝ) * _ ≤ ∑ _r0 : Fin 4, ((n_len : ℝ) * (m1 : ℝ) * e0) :=
              Finset.sum_le_sum (fun r0 _ => hr0_bnd r0)
          _ = 4 * ((n_len : ℝ) * (m1 : ℝ) * e0) := by simp
      have hq32R : (32 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast hq32
      have hnn : 0 ≤ (n_len : ℝ) * (m1 : ℝ) * e0 := mul_nonneg (by positivity) he0_nn
      nlinarith
    obtain ⟨π_op, hπ_diff⟩ := permTest_repair_slots P hn_pos p1
    let C2 : Word (Fin 4 → Fin P.q) n_len → PUnit → Fin n_len → Fin P.lSig → Fin P.q :=
      fun R _ i ℓ => σ1 i ℓ (R (π_op ℓ i) (sigRawSlot P ℓ))
    let M2 : ForcedCenterModel T P n_len := ⟨PUnit, ptPUnitDist, ptHpUnit, C2⟩
    have hM2_probe : ∀ J, IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len M2 J ≤ (n_len : ℝ) * (m2 : ℝ) * e0 := by
      intro J hJ
      have hsw := hswap_same ptPUnitDist ptHpUnit C1 C2 J hJ
      have herr : (∑ i : Fin n_len, ∑ R : Word (Fin 4 → Fin P.q) n_len, ∑ _s : PUnit,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * ptPUnitDist PUnit.unit *
            (if (fun ℓ => C1 R PUnit.unit i ℓ) ≠ (fun ℓ => C2 R PUnit.unit i ℓ)
              then (1 : ℝ) else 0)) ≤
          ((P.lSig * P.Gprod * P_plus : ℕ) : ℝ) := by
        have hpt_i : ∀ i : Fin n_len, (∑ R : Word (Fin 4 → Fin P.q) n_len,
            (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
              (if (fun ℓ => C1 R PUnit.unit i ℓ) ≠ (fun ℓ => C2 R PUnit.unit i ℓ)
                then (1 : ℝ) else 0)) ≤
            ((Finset.univ.filter (fun ℓ : Fin P.lSig =>
              p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card : ℝ) := fun i => by
          have h1 : ∀ R, (if (fun ℓ => C1 R PUnit.unit i ℓ) ≠ (fun ℓ => C2 R PUnit.unit i ℓ)
              then (1 : ℝ) else 0) ≤
              ((Finset.univ.filter (fun ℓ : Fin P.lSig =>
                p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card : ℝ) := fun R => by
            by_cases hne : (fun ℓ => C1 R PUnit.unit i ℓ) = (fun ℓ => C2 R PUnit.unit i ℓ)
            · simp [hne]
            · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
              have hex : ∃ ℓ0, C1 R PUnit.unit i ℓ0 ≠ C2 R PUnit.unit i ℓ0 := by
                by_contra hno; apply hne; ext ℓ; by_contra h1; exact hno ⟨ℓ, h1⟩
              obtain ⟨ℓ0, hℓ0⟩ := hex
              have hne_p : p1 i ℓ0 ≠ (π_op ℓ0 i, sigRawSlot P ℓ0) := fun hp => by
                apply hℓ0; dsimp [C1, C2]; rw [hp]
              have hpos : 1 ≤ (Finset.univ.filter (fun ℓ : Fin P.lSig =>
                  p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card :=
                Finset.card_pos.mpr ⟨ℓ0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_p⟩⟩
              exact_mod_cast hpos
          calc
            _ ≤ ∑ _R : Word (Fin 4 → Fin P.q) n_len, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
                  ((Finset.univ.filter (fun ℓ : Fin P.lSig =>
                    p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card : ℝ) :=
                Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left (h1 R) (by positivity))
            _ = _ := by
                rw [Finset.sum_const, Finset.card_fun, Finset.card_fin, nsmul_eq_mul,
                  ← mul_assoc]
                have hpow : (P.q ^ n_len) ^ 4 = P.q ^ (n_len * 4) := by rw [← pow_mul]
                have hc : Fintype.card (Word (Fin 4 → Fin P.q) n_len) = P.q ^ (n_len * 4) := by
                  simp [Word, Fintype.card_fin, ← pow_mul, mul_comm 4 n_len]
                have h1 : (((P.q ^ 4) ^ n_len : ℕ) : ℝ) * (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) =
                    1 := by
                  rw [← Nat.cast_pow, ← pow_mul, mul_comm 4 n_len, mul_one_div,
                    div_self (by positivity)]
                linarith
        calc
          _ = ∑ i : Fin n_len, ∑ R : Word (Fin 4 → Fin P.q) n_len,
                (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
                  (if (fun ℓ => C1 R PUnit.unit i ℓ) ≠ (fun ℓ => C2 R PUnit.unit i ℓ)
                    then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun R _ => by
                simp [ptPUnitDist]))
          _ ≤ ∑ i : Fin n_len, ((Finset.univ.filter (fun ℓ : Fin P.lSig =>
                p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card : ℝ) :=
              Finset.sum_le_sum (fun i _ => hpt_i i)
          _ = ((∑ i : Fin n_len, (Finset.univ.filter (fun ℓ : Fin P.lSig =>
                p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card : ℕ) : ℝ) := by push_cast; rfl
          _ = ((Finset.univ.filter (fun iℓ : Fin n_len × Fin P.lSig =>
                p1 iℓ.1 iℓ.2 ≠ (π_op iℓ.2 iℓ.1, sigRawSlot P iℓ.2))).card : ℝ) := by
              congr 1; rw [← Finset.card_biUnion (fun i1 _ i2 _ hne => by
                rw [Finset.disjoint_left]; intro x h1 h2
                exact hne ((Finset.mem_image.mp h1).elim (fun _ ⟨_, e1⟩ =>
                  (Finset.mem_image.mp h2).elim (fun _ ⟨_, e2⟩ => by
                    rw [← e1, ← e2]))))]
              -- Simpler: use `Fintype.sum_prod_type` on indicator `1`
              have hcard_f : ∀ S : Finset (Fin n_len × Fin P.lSig),
                  S.card = ∑ iℓ : Fin n_len × Fin P.lSig, if iℓ ∈ S then 1 else 0 := fun S => by
                simp [Finset.sum_ite_mem]
              have hcard_i : ∀ i, (Finset.univ.filter (fun ℓ : Fin P.lSig =>
                  p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ))).card =
                  ∑ ℓ : Fin P.lSig, if p1 i ℓ ≠ (π_op ℓ i, sigRawSlot P ℓ) then 1 else 0 :=
                fun i => by simp [Finset.card_filter]
              simp_rw [hcard_i, ← Fintype.sum_prod_type, Finset.card_filter]
          _ ≤ ((P.lSig * P.Gprod * P_plus : ℕ) : ℝ) := by exact_mod_cast hπ_diff
      have hm2_eq : (m2 : ℝ) = (m1 : ℝ) +
          2 * (P.B : ℝ) * (P.q : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) * 8 * (P.q : ℝ) * (m1 : ℝ) := by
        dsimp [m2]; push_cast; ring
      have herr2 : 2 * (P.B : ℝ) * (P.q : ℝ) * ((P.lSig * P.Gprod * P_plus : ℕ) : ℝ) ≤
          (n_len : ℝ) * (2 * (P.B : ℝ) * (P.q : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ) *
            8 * (P.q : ℝ) * (m1 : ℝ)) * e0 := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_left hP_plus_bnd
          (by positivity : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ) * (P.lSig : ℝ) * (P.Gprod : ℝ))
        nlinarith
      linarith [hM1_probe J hJ, hsw, mul_le_mul_of_nonneg_left herr (by positivity :
        0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ)), hm2_eq, herr2]
    have haff_inj := permTest_aff_inj P hq
    -- Step 3A (`m3`): Reset marker permutation `π_op mIdx` to identity
    let mIdx : Fin P.lSig := ⟨P.lSig - 1, Nat.sub_lt P.lSig_pos zero_lt_one⟩
    have hmIdx_slot : sigRawSlot P mIdx = 3 := by
      unfold sigRawSlot; simp [mIdx]
    have hM2_signal0 := permTest_M2_signal0 T P hq n_len
    let B_m_moved := Finset.univ.filter (fun i : Fin n_len => π_op mIdx i ≠ i)
    have hBm_card : (B_m_moved.card : ℝ) ≤ 2 * (n_len : ℝ) * (m2 : ℝ) * (P.epsInv : ℝ) * e0 :=
      permTest_soundness_step3_Bm T P hm hn hr hq hq32 n_len m2 e0 he0_nn π_op σ1 mIdx
        hmIdx_slot hM2_probe
    -- Reset `π_op mIdx` to identity (`M3`, bound `m3`)
    let π_op3 : Fin P.lSig → Equiv.Perm (Fin n_len) := fun ℓ =>
      if ℓ = mIdx then 1 else π_op ℓ
    let C3 : Word (Fin 4 → Fin P.q) n_len → PUnit → Fin n_len → Fin P.lSig → Fin P.q :=
      fun R _ i ℓ => σ1 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
    let M3 : ForcedCenterModel T P n_len := ⟨PUnit, ptPUnitDist, ptHpUnit, C3⟩
    have hM3_probe : ∀ J, IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len M3 J ≤ (n_len : ℝ) * (m3 : ℝ) * e0 := by
      intro J hJ
      have hsw := hswap_same ptPUnitDist ptHpUnit C2 C3 J hJ
      have herr : (∑ i : Fin n_len, ∑ R : Word (Fin 4 → Fin P.q) n_len, ∑ _s : PUnit,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * ptPUnitDist PUnit.unit *
            (if (fun ℓ => C2 R PUnit.unit i ℓ) ≠ (fun ℓ => C3 R PUnit.unit i ℓ)
              then (1 : ℝ) else 0)) ≤ (B_m_moved.card : ℝ) := by
        have hpt_i : ∀ i : Fin n_len, (∑ R : Word (Fin 4 → Fin P.q) n_len,
            (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
              (if (fun ℓ => C2 R PUnit.unit i ℓ) ≠ (fun ℓ => C3 R PUnit.unit i ℓ)
                then (1 : ℝ) else 0)) ≤ if i ∈ B_m_moved then (1 : ℝ) else 0 := fun i => by
          by_cases hi : i ∈ B_m_moved
          · simp only [hi, ↓reduceIte]
            calc _ ≤ ∑ _R : Word (Fin 4 → Fin P.q) n_len, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * 1 :=
                  Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
                    (by split_ifs <;> norm_num) (by positivity))
              _ = 1 := by
                  rw [Finset.sum_const, Finset.card_fun, Finset.card_fin, nsmul_eq_mul, mul_one]
                  have : ((P.q ^ 4 : ℕ) ^ n_len : ℝ) * (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) = 1 := by
                    rw [← Nat.cast_pow, ← pow_mul, mul_comm 4 n_len, mul_one_div,
                      div_self (by positivity)]
                  simpa [Word, Fintype.card_fin] using this
          · have hpi : π_op mIdx i = i := by
              by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            have h0 : ∀ R, (fun ℓ => C2 R PUnit.unit i ℓ) =
                (fun ℓ => C3 R PUnit.unit i ℓ) := fun R => by
              ext ℓ; dsimp [C2, C3, π_op3]; by_cases hℓ : ℓ = mIdx
              · subst hℓ; simp [hpi]
              · simp [hℓ]
            simp [hi, h0]
        calc
          _ = ∑ i : Fin n_len, ∑ R : Word (Fin 4 → Fin P.q) n_len,
                (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
                  (if (fun ℓ => C2 R PUnit.unit i ℓ) ≠ (fun ℓ => C3 R PUnit.unit i ℓ)
                    then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun R _ => by simp
                  [ptPUnitDist]))
          _ ≤ ∑ i : Fin n_len,
              if i ∈ B_m_moved then (1 : ℝ) else 0 := Finset.sum_le_sum (fun i _ => hpt_i i)
          _ = (B_m_moved.card : ℝ) := by simp
      have hm3_eq : (m3 : ℝ) = (m2 : ℝ) + 2 * (P.B : ℝ) * (P.q : ℝ) * 2 * (m2 : ℝ) *
          (P.epsInv : ℝ) := by
        dsimp [m3]; push_cast; ring
      have hmul := mul_le_mul_of_nonneg_left (le_trans herr hBm_card)
        (by positivity : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ))
      linarith [hM2_probe J hJ, hsw, hm3_eq]
    -- Step 3B (`m4`): All-Latin on `M3` -> recover fixed `j_i` and `γ_i`
    have h9_lt : 9 ^ P.mWords < P.q / 2 := by
      have h := P.q_ge_two_nine; omega
    have haff_unique := permTest_aff_unique P hq
    let isValidAff (σ : Equiv.Perm (Fin P.q)) : Prop :=
      ∃ j < 9 ^ P.mWords, ∃ γ < P.q, ∀ t : Fin P.q, (σ t).1 = affineMarker P.q j γ t.1
    let Bad_m_inv := Finset.univ.filter (fun i : Fin n_len =>
      ¬ ∃ j < 9 ^ P.mWords, ∃ γ < P.q,
        (∀ t : Fin P.q, (σ1 i mIdx t).1 = affineMarker P.q j γ t.1) ∧
        T.accept (colorMatchVec P.mWords j) = true)
    have hBinv_card : (Bad_m_inv.card : ℝ) ≤ 2 * (n_len : ℝ) * (m3 : ℝ) * (P.epsInv : ℝ) * e0 := by
      have hM3_lat := hM3_probe (permTestJMask P zAll1) hzAll1_valid
      have hpt_Rq : ∀ Rq (hJnz : permTestJMask P zAll1 Rq ≠ 0),
          (P.eps : ℝ) * (1 / 2 : ℝ) * (Bad_m_inv.card : ℝ) ≤
          ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P)) := by
        intro Rq hJnz
        have hraw_v := hzAll1_valid.2.2 Rq hJnz
        have hsig0 := hM2_signal0 (fun i ℓ => (π_op3 ℓ i, sigRawSlot P ℓ)) σ1 π_op3
          (fun _ _ => rfl) zAll1 Rq hJnz
        have hprob_sum : (∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
            ((probeHeightQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ) η) : ℝ) - ((P.B : ℝ) + permTestDs P))) =
            (P.eps : ℝ) * ∑ i : Fin n_len, ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ) η) : ℝ) := by
          simp_rw [(probeHeightQ_disjoint_err_lower T P hm hn hr (fun r => Rq r i)
            (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ) (hraw_v _)).2.1, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          rw [hsig0, zero_add]
        rw [hprob_sum]; refine mul_le_mul_of_nonneg_left ?_ heps_pos.le
        have hpsi_i : ∀ i : Fin n_len, (if i ∈ Bad_m_inv then (1 / 2 : ℝ) else 0) ≤
            ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
              (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ) η) : ℝ) := by
          intro i
          have hpn := probeNoiseProb_props P (fun r => Rq r i) (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ)
          have hnn : ∀ η : ProbeNoiseSpace P, 0 ≤
              (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
              (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ) η) : ℝ) := fun η => by
            unfold probePsiQ
            set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ) η
            have hnear : ∀ ℓ : Fin P.lSig,
                isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
                F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) = 1 := fun ℓ => by
              have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
                  applyDisjointErr (fun r => C3 (Rq r) PUnit.unit i ℓ) (η.1 ℓ) := by
                ext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
              have hdet := hdet_sig_eval (fun i ℓ => (π_op3 ℓ i,
                  sigRawSlot P ℓ)) σ1 zAll1 Rq hJnz i ℓ
              rw [hsig_eq]
              have hpl := hnear_PL _ (η.1 ℓ) hdet.1
              rw [hdet.2.1] at hpl; simpa [zAll1] using hpl
            have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
                isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
              rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
            have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
              intro s; ext r; exact mainRaw_mainIdxEncode P _ _ _ s
            have hraw_lat : ∀ s : Fin 4, isLatinTuple P.q (fun r => Rq r i s) = true := fun s =>
              (maskSlotDist_props hq true).2.2 _ (by
                intro h0; apply hJnz; unfold permTestJMask
                exact Finset.prod_eq_zero (Finset.mem_univ i)
                  (Finset.prod_eq_zero (Finset.mem_univ s) (by simpa [zAll1] using h0)))
            have hnp3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
              rw [hraw_eq 3]; by_contra hnt
              have hp := of_decide_eq_true (by simpa using hnt : isPureTuple P.q hq _ = true)
              have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
              linarith [(hV.1 hp).2.2, (hV.2.1 (hraw_lat 3)).2.2]
            have hzR : (fun k : Fin 3 => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1, by omega⟩)) =
                fun _ => 1 := by
              ext k; rw [hraw_eq]; exact ((V_empQ_pure_latin_and_err hq32 _).2.1 (hraw_lat _)).2.2
            have hzS : (fun ℓ : Fin (3 * (P.nOps - 1) + 1) =>
                F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
                    by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
                fun _ => 1 := funext (fun ℓ => (hnear _).2)
            simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnp3, hzR, hzS]
            cases findAffineDatum P.q P.mWords (probeObservedMarker P xs) with
            | none => positivity
            | some j =>
              unfold psiPolyQ; dsimp only
              have hacc : (0 : ℚ) ≤ 1 - (if T.accept (colorMatchVec P.mWords j) then 1 else 0) := by
                split_ifs <;> norm_num
              have hword : ∑ r : Fin P.mWords, _ = 0 := Finset.sum_eq_zero (fun r _ => by
                split_ifs <;> [rw [hread1 _ _ _ (wordNameIdx_lt T r.1) 0]; rfl] <;> split_ifs <;>
                    norm_num)
              have hrel0 : ∑ idx : Fin (opRelList T).length, _ =
                  0 := Finset.sum_eq_zero (fun idx _ => by
                have hlt := opRelList_lt T ((opRelList T)[idx]) (List.getElem_mem idx.2)
                rw [hread1 _ _ _ hlt.1 0, hread1 _ _ _ hlt.2.1 1, hread1 _ _ _ hlt.2.2 0]
                split_ifs <;> norm_num)
              have hdiag0 : ∑ u : Fin P.nOps, _ = 0 := Finset.sum_eq_zero (fun u _ => by
                rw [hread1 _ _ _ u.2 0, hread1 _ _ _ u.2 2]; split_ifs <;> norm_num)
              have hcol0 : ∑ rd : Fin P.mWords × Fin 3, _ = 0 := Finset.sum_eq_zero (fun rd _ => by
                have hw := wordNameIdx_lt T rd.1.1
                rw [hread1 _ _ _ hw 0, hread1 _ _ _ hw 1,
                    hread1 _ _ _ hw 2]; split_ifs <;> norm_num)
              exact_mod_cast (by linarith : (0 : ℚ) ≤ _)
          by_cases hi : i ∈ Bad_m_inv
          · simp only [hi, ↓reduceIte]
            have hno_err : ∀ η : ProbeNoiseSpace P, η.1 mIdx = none →
                (1 : ℝ) ≤ (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                  (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ) η) : ℝ) := fun η hη => by
              unfold probePsiQ
              set xs := probeNoiseTuple P (fun r => Rq r i) (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ) η
              have hnear : ∀ ℓ : Fin P.lSig,
                  isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ) = true ∧
                  F_empQ P.q (fun r => mainSig P (xs r).1 ℓ) = 1 := fun ℓ => by
                have hsig_eq : (fun r => mainSig P (xs r).1 ℓ) =
                    applyDisjointErr (fun r => C3 (Rq r) PUnit.unit i ℓ) (η.1 ℓ) := by
                  ext r; exact mainSig_mainIdxEncode P _ _ _ ℓ
                have hdet := hdet_sig_eval (fun i ℓ => (π_op3 ℓ i,
                    sigRawSlot P ℓ)) σ1 zAll1 Rq hJnz i ℓ
                rw [hsig_eq]
                have hpl := hnear_PL _ (η.1 ℓ) hdet.1
                rw [hdet.2.1] at hpl; simpa [zAll1] using hpl
              have hnearAll : (List.finRange P.lSig).all (fun ℓ =>
                  isNearPrototypeQ P.q (fun r => mainSig P (xs r).1 ℓ)) = true := by
                rw [List.all_eq_true]; intro ℓ _; exact (hnear ℓ).1
              have hraw_eq : ∀ s : Fin 4, (fun r => mainRaw P (xs r).1 s) = fun r => Rq r i s := by
                intro s; ext r; exact mainRaw_mainIdxEncode P _ _ _ s
              have hraw_lat : ∀ s : Fin 4, isLatinTuple P.q (fun r => Rq r i s) = true := fun s =>
                (maskSlotDist_props hq true).2.2 _ (by
                  intro h0; apply hJnz; unfold permTestJMask
                  exact Finset.prod_eq_zero (Finset.mem_univ i)
                    (Finset.prod_eq_zero (Finset.mem_univ s) (by simpa [zAll1] using h0)))
              have h3_bij : Function.Bijective (fun r => Rq r i 3) :=
                (Fintype.bijective_iff_surjective_and_card _).mpr ⟨of_decide_eq_true (hraw_lat 3),
                    rfl⟩
              have hobs_exact : ∀ t : Fin P.q, probeObservedMarker P xs t.1 = (σ1 i mIdx t).1 := by
                intro t; obtain ⟨r, hr⟩ := h3_bij.2 t
                have huniq : ∀ r' : Fin P.q, ((mainRaw P (xs r').1 3).1 = t.1) ↔ r' = r := by
                  intro r'; have := congrFun (hraw_eq 3) r'
                  dsimp at this; rw [this]; constructor <;> intro h
                  · exact h3_bij.1 (hr.symm ▸ Fin.ext h).symm
                  · subst h; rw [hr]
                have hfind : (List.finRange P.q).find?
                    (fun r' => decide ((mainRaw P (xs r').1 3).1 = t.1)) = some r := by
                  rw [List.find?_eq_some_iff_append]; refine ⟨by simp [huniq r],
                    (List.finRange P.q).take r.1, (List.finRange P.q).drop (r.1 + 1), ?_,
                        fun r' hr' => ?_⟩
                  · have hget : (List.finRange P.q)[r.1]'(by simp) = r := by simp
                    rw [← List.take_append_getElem (List.finRange P.q) (by simp : r.1 < _), hget]
                    simp [List.drop_eq_getElem_cons]
                  · have hlt : r'.1 < r.1 := by
                      rcases List.mem_take_iff_getElem.mp hr' with ⟨k, hk, hkr⟩
                      simp only [List.getElem_finRange] at hkr; omega
                    have hne' : r' ≠ r := fun h => by subst h; omega
                    simp [huniq r', hne']
                unfold probeObservedMarker; rw [hfind]
                have hsig_r : mainSig P (xs r).1 mIdx =
                    applyDisjointErr (fun r' => C3 (Rq r') PUnit.unit i mIdx) (η.1 mIdx) r :=
                  mainSig_mainIdxEncode P _ _ _ mIdx
                rw [hsig_r, hη]; dsimp [applyDisjointErr, C3, π_op3]
                simp [hmIdx_slot, hr]
              have hnp3 : isPureTuple P.q hq (fun r => mainRaw P (xs r).1 3) = false := by
                rw [hraw_eq 3]; by_contra hnt
                have hp := of_decide_eq_true (by simpa using hnt : isPureTuple P.q hq _ = true)
                have hV := V_empQ_pure_latin_and_err hq32 (fun r => Rq r i 3)
                linarith [(hV.1 hp).2.2, (hV.2.1 (hraw_lat 3)).2.2]
              have hzR : (fun k : Fin 3 => F_empQ P.q (fun r => mainRaw P (xs r).1 ⟨k.1,
                  by omega⟩)) =
                  fun _ => 1 := by
                ext k; rw [hraw_eq]; exact ((V_empQ_pure_latin_and_err hq32 _).2.1 (hraw_lat _)).2.2
              have hzS : (fun ℓ : Fin (3 * (P.nOps - 1) + 1) =>
                  F_empQ P.q (fun r => mainSig P (xs r).1 ⟨ℓ.1,
                      by unfold CompilerParams.lSig; exact ℓ.2⟩)) =
                  fun _ => 1 := funext (fun ℓ => (hnear _).2)
              simp only [hnearAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnp3, hzR, hzS]
              cases hfind : findAffineDatum P.q P.mWords (probeObservedMarker P xs) with
              | none => exact_mod_cast P.K_pos
              | some j =>
                unfold findAffineDatum at hfind
                obtain ⟨hj, hγ⟩ := List.find?_some hfind
                have hj_lt : j < 9 ^ P.mWords := List.mem_range.mp hj
                rw [List.any_eq_true] at hγ; obtain ⟨γ, hγm, hlen⟩ := hγ
                have hγ_lt : γ < P.q := List.mem_range.mp hγm
                rw [decide_eq_true_eq] at hlen
                -- Since `σ1 i mIdx` and `affineMarker` are bijections agreeing on ≥ `q - 1` points,
                -- they agree everywhere!
                have hagree : ∀ t : Fin P.q, (σ1 i mIdx t).1 = affineMarker P.q j γ t.1 := by
                  let M_set := Finset.univ.filter (fun t : Fin P.q =>
                    (σ1 i mIdx t).1 = affineMarker P.q j γ t.1)
                  have hM_ge : P.q - 1 ≤ M_set.card := by
                    have hsub : ((List.range P.q).filter (fun t =>
                        affineMarker P.q j γ t = probeObservedMarker P xs t)).toFinset ⊆
                        M_set.image Fin.val := fun t ht => by
                      have hm := List.mem_filter.mp (List.mem_toFinset.mp ht)
                      have hlt := List.mem_range.mp hm.1
                      have heq := of_decide_eq_true hm.2
                      rw [hobs_exact ⟨t, hlt⟩] at heq
                      exact Finset.mem_image.mpr ⟨⟨t, hlt⟩, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, heq.symm⟩, rfl⟩
                    have hnd : ((List.range P.q).filter (fun t =>
                        affineMarker P.q j γ t = probeObservedMarker P xs t)).Nodup :=
                      List.Nodup.filter _ List.nodup_range
                    calc P.q - 1 ≤ _ := hlen
                      _ = ((List.range P.q).filter _).toFinset.card := (List.card_toFinset _).symm
                      _ ≤ (M_set.image Fin.val).card := Finset.card_le_card hsub
                      _ ≤ M_set.card := Finset.card_image_le
                  intro t
                  by_cases ht : t ∈ M_set
                  · exact (Finset.mem_filter.mp ht).2
                  · exfalso
                    have hfull : M_set = Finset.univ.erase t := by
                      have hsub : M_set ⊆ Finset.univ.erase t := fun x hx =>
                        Finset.mem_erase.mpr ⟨fun h => ht (h ▸ hx), Finset.mem_univ _⟩
                      have hcard_eq : M_set.card = (Finset.univ.erase t).card := by
                        have := Finset.card_le_card hsub
                        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at this ⊢
                        omega
                      exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
                    let g_aff : Fin P.q → Fin P.q := fun x =>
                      ⟨affineMarker P.q j γ x.1, Nat.mod_lt _ hq⟩
                    have hbij_aff : Function.Bijective g_aff :=
                      (Fintype.bijective_iff_injective_and_card _).mpr ⟨haff_inj j γ, rfl⟩
                    obtain ⟨x0, hx0⟩ := hbij_aff.2 (σ1 i mIdx t)
                    have hx_ne : x0 ≠ t := by
                      intro h; subst h; exact ht (Finset.mem_filter.mpr
                        ⟨Finset.mem_univ _, congrArg Fin.val hx0 |>.symm⟩)
                    have hx0_m : x0 ∈ M_set := hfull ▸ Finset.mem_erase.mpr ⟨hx_ne,
                        Finset.mem_univ _⟩
                    have hax0 := (Finset.mem_filter.mp hx0_m).2
                    have heq_f : σ1 i mIdx x0 = σ1 i mIdx t := by
                      ext; rw [hax0, ← congrArg Fin.val hx0]
                    exact hx_ne ((σ1 i mIdx).injective heq_f)
                have hacc_f : T.accept (colorMatchVec P.mWords j) = false := by
                  by_contra hnt; apply (Finset.mem_filter.mp hi).2
                  exact ⟨j, hj_lt, γ, hγ_lt, hagree, bool_eq_true_of_ne_false hnt⟩
                unfold psiPolyQ; dsimp only
                have hword : ∑ r : Fin P.mWords, _ = 0 := Finset.sum_eq_zero (fun r _ => by
                  split_ifs <;> [rw [hread1 _ _ _ (wordNameIdx_lt T r.1) 0]; rfl] <;> split_ifs <;>
                      norm_num)
                have hrel0 : ∑ idx : Fin (opRelList T).length, _ =
                    0 := Finset.sum_eq_zero (fun idx _ => by
                  have hlt := opRelList_lt T ((opRelList T)[idx]) (List.getElem_mem idx.2)
                  rw [hread1 _ _ _ hlt.1 0, hread1 _ _ _ hlt.2.1 1, hread1 _ _ _ hlt.2.2 0]
                  split_ifs <;> norm_num)
                have hdiag0 : ∑ u : Fin P.nOps, _ = 0 := Finset.sum_eq_zero (fun u _ => by
                  rw [hread1 _ _ _ u.2 0, hread1 _ _ _ u.2 2]; split_ifs <;> norm_num)
                have hcol0 : ∑ rd : Fin P.mWords × Fin 3, _ =
                    0 := Finset.sum_eq_zero (fun rd _ => by
                  have hw := wordNameIdx_lt T rd.1.1
                  rw [hread1 _ _ _ hw 0, hread1 _ _ _ hw 1,
                      hread1 _ _ _ hw 2]; split_ifs <;> norm_num)
                simp only [hacc_f, ↓reduceIte]; norm_num [hword, hrel0, hdiag0, hcol0]
            have hprob_none : 1 / 2 ≤ ∑ η : ProbeNoiseSpace P,
                if η.1 mIdx = none then probeNoiseProb P η else 0 := by
              rw [hpn.2.1 mIdx none]; dsimp [disjointErrSigDist]
              have hqd := (permTestDeltaL_props P mIdx).2.1; linarith
            calc
              (1 / 2 : ℝ) ≤ ∑ η : ProbeNoiseSpace P,
                    if η.1 mIdx = none then probeNoiseProb P η else 0 := hprob_none
              _ ≤ ∑ η : ProbeNoiseSpace P, probeNoiseProb P η *
                    (probePsiQ T P (probeNoiseTuple P (fun r => Rq r i)
                      (fun ℓ r => C3 (Rq r) PUnit.unit i ℓ) η) : ℝ) :=
                  Finset.sum_le_sum (fun η _ => by
                    by_cases hη : η.1 mIdx = none
                    · simp only [hη, ↓reduceIte]
                      exact le_mul_of_one_le_right (hpn.1.1 η) (hno_err η hη)
                    · simp only [hη, ↓reduceIte]
                      exact mul_nonneg (hpn.1.1 η) (hnn η))
          · simp only [hi, ↓reduceIte]
            exact Finset.sum_nonneg (fun η _ => mul_nonneg (hpn.1.1 η) (hnn η))
        have hsum_i := Finset.sum_le_sum (fun i _ => hpsi_i i)
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          mul_comm _ (1 / 2 : ℝ)] at hsum_i
        have hm := mul_le_mul_of_nonneg_left hsum_i heps_pos.le
        linarith
      calc (Bad_m_inv.card : ℝ)
          = (P.epsInv : ℝ) * 2 * ((P.eps : ℝ) * (1 / 2 : ℝ) * (Bad_m_inv.card : ℝ)) := by
            have : (P.epsInv : ℝ) * (P.eps : ℝ) = 1 := by rw [mul_comm]; exact heps_inv
            calc (Bad_m_inv.card : ℝ) = ((P.epsInv : ℝ) * (P.eps : ℝ)) * (2 * (1 / 2 : ℝ)) *
                (Bad_m_inv.card : ℝ) := by rw [this]; ring
              _ = _ := by ring
        _ ≤ (P.epsInv : ℝ) * 2 * ((n_len : ℝ) * (m3 : ℝ) * e0) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (P.eps : ℝ) * (1 / 2 : ℝ) * (Bad_m_inv.card : ℝ)
                = ∑ Rq, permTestJMask P zAll1 Rq * ∑ _sq : Fin P.q → PUnit, (∏ _r, (1 : ℝ)) *
                    ((P.eps : ℝ) * (1 / 2 : ℝ) * (Bad_m_inv.card : ℝ)) := by simp [hzAll1_valid.1.2]
              _ ≤ _ := le_trans (Finset.sum_le_sum (fun Rq _ => by
                  by_cases hJnz : permTestJMask P zAll1 Rq = 0
                  · simp [hJnz]
                  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ =>
                      mul_le_mul_of_nonneg_left (hpt_Rq Rq hJnz) (by simp))) (hzAll1_valid.1.1 Rq)))
                  hM3_lat
        _ = 2 * (n_len : ℝ) * (m3 : ℝ) * (P.epsInv : ℝ) * e0 := by ring
    -- Build `j_i, γ_i` on every `i : Fin n_len` (replacing `i ∈ Bad_m_inv` with `(0, 0)`)
    let j_i : Fin n_len → ℕ := fun i =>
      if h : ∃ j < 9 ^ P.mWords, ∃ γ < P.q,
          (∀ t : Fin P.q, (σ1 i mIdx t).1 = affineMarker P.q j γ t.1) ∧
          T.accept (colorMatchVec P.mWords j) = true
      then Classical.choose h else 0
    let γ_i : Fin n_len → ℕ := fun i =>
      if h : ∃ j < 9 ^ P.mWords, ∃ γ < P.q,
          (∀ t : Fin P.q, (σ1 i mIdx t).1 = affineMarker P.q j γ t.1) ∧
          T.accept (colorMatchVec P.mWords j) = true
      then Classical.choose (Classical.choose_spec h).2 else 0
    have hjγ_lt : ∀ i, j_i i < 9 ^ P.mWords ∧ γ_i i < P.q := fun i => by
      dsimp [j_i, γ_i]; split_ifs with h
      · exact ⟨(Classical.choose_spec h).1, (Classical.choose_spec (Classical.choose_spec h).2).1⟩
      · exact ⟨pow_pos (by norm_num) _, hq⟩
    let σ4 : Fin n_len → Fin P.lSig → Equiv.Perm (Fin P.q) := fun i ℓ =>
      if ℓ = mIdx then
        Equiv.ofBijective (fun t : Fin P.q => ⟨affineMarker P.q (j_i i) (γ_i i) t.1,
            Nat.mod_lt _ hq⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨haff_inj (j_i i) (γ_i i), rfl⟩)
      else σ1 i ℓ
    let C4 : Word (Fin 4 → Fin P.q) n_len → PUnit → Fin n_len → Fin P.lSig → Fin P.q :=
      fun R _ i ℓ => σ4 i ℓ (R (π_op3 ℓ i) (sigRawSlot P ℓ))
    let M4 : ForcedCenterModel T P n_len := ⟨PUnit, ptPUnitDist, ptHpUnit, C4⟩
    have hM4_probe : ∀ J, IsValidProbeRawJoint P n_len J →
        probeEq44LHS T P n_len M4 J ≤ (n_len : ℝ) * (m4 : ℝ) * e0 := by
      intro J hJ
      have hsw := hswap_same ptPUnitDist ptHpUnit C3 C4 J hJ
      have herr : (∑ i : Fin n_len, ∑ R : Word (Fin 4 → Fin P.q) n_len, ∑ _s : PUnit,
          (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * ptPUnitDist PUnit.unit *
            (if (fun ℓ => C3 R PUnit.unit i ℓ) ≠ (fun ℓ => C4 R PUnit.unit i ℓ)
              then (1 : ℝ) else 0)) ≤ (Bad_m_inv.card : ℝ) := by
        have hpt_i : ∀ i : Fin n_len, (∑ R : Word (Fin 4 → Fin P.q) n_len,
            (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
              (if (fun ℓ => C3 R PUnit.unit i ℓ) ≠ (fun ℓ => C4 R PUnit.unit i ℓ)
                then (1 : ℝ) else 0)) ≤ if i ∈ Bad_m_inv then (1 : ℝ) else 0 := fun i => by
          by_cases hi : i ∈ Bad_m_inv
          · simp only [hi, ↓reduceIte]
            calc _ ≤ ∑ _R : Word (Fin 4 → Fin P.q) n_len, (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) * 1 :=
                  Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
                    (by split_ifs <;> norm_num) (by positivity))
              _ = 1 := by
                  rw [Finset.sum_const, Finset.card_fun, Finset.card_fin, nsmul_eq_mul, mul_one]
                  have : ((P.q ^ 4 : ℕ) ^ n_len : ℝ) * (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) = 1 := by
                    rw [← Nat.cast_pow, ← pow_mul, mul_comm 4 n_len, mul_one_div,
                      div_self (by positivity)]
                  simpa [Word, Fintype.card_fin] using this
          · have hex : ∃ j < 9 ^ P.mWords, ∃ γ < P.q,
                (∀ t : Fin P.q, (σ1 i mIdx t).1 = affineMarker P.q j γ t.1) ∧
                T.accept (colorMatchVec P.mWords j) = true := by
              by_contra hno; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
            have h0 : ∀ R, (fun ℓ => C3 R PUnit.unit i ℓ) =
                (fun ℓ => C4 R PUnit.unit i ℓ) := fun R => by
              ext ℓ; dsimp [C3, C4, σ4]; by_cases hℓ : ℓ = mIdx
              · subst hℓ; simp only [↓reduceIte, Equiv.coe_fn_mk]
                ext; dsimp [j_i, γ_i]; simp only [hex, ↓reduceDIte]
                exact (Classical.choose_spec (Classical.choose_spec hex).2).2.1 _
              · simp [hℓ]
            simp [hi, h0]
        calc
          _ = ∑ i : Fin n_len, ∑ R : Word (Fin 4 → Fin P.q) n_len,
                (1 / ((P.q ^ (n_len * 4) : ℕ) : ℝ)) *
                  (if (fun ℓ => C3 R PUnit.unit i ℓ) ≠ (fun ℓ => C4 R PUnit.unit i ℓ)
                    then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun R _ => by simp
                  [ptPUnitDist]))
          _ ≤ ∑ i : Fin n_len,
              if i ∈ Bad_m_inv then (1 : ℝ) else 0 := Finset.sum_le_sum (fun i _ => hpt_i i)
          _ = (Bad_m_inv.card : ℝ) := by simp
      have hm4_eq : (m4 : ℝ) = (m3 : ℝ) + 2 * (P.B : ℝ) * (P.q : ℝ) * 2 * (m3 : ℝ) *
          (P.epsInv : ℝ) := by
        dsimp [m4]; push_cast; ring
      have hmul := mul_le_mul_of_nonneg_left (le_trans herr hBinv_card)
        (by positivity : 0 ≤ 2 * (P.B : ℝ) * (P.q : ℝ))
      linarith [hM3_probe J hJ, hsw, hm4_eq]
    have hπ3_mIdx : π_op3 mIdx = 1 := by simp [π_op3]
    have hσ4_mIdx : ∀ i t, (σ4 i mIdx t).1 = affineMarker P.q (j_i i) (γ_i i) t.1 := by
      intro i t; dsimp [σ4]; simp only [↓reduceIte]; rfl
    obtain ⟨M_fin, hMfin_le⟩ := permTest_soundness_step4 T P hm hn hr hq hq32 n_len hn_pos m4
      e0 he0_nn π_op3 σ4 mIdx hmIdx_slot hπ3_mIdx j_i γ_i hjγ_lt hσ4_mIdx hM4_probe
    have hacc_Mfin : 1 - (acceptanceFrac T M_fin : ℝ) ≤ (permTestLF T D r0 : ℝ) * u := by
      have hLF_ge_L : ((2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
          ((m4 : ℝ) * (P.epsInv : ℝ)) * ((permTestE2 P : ℝ) / c)) ≤ (permTestLF T D r0 : ℝ) := by
        have hD1 : permTestD1 P = permTestD1 P0 := by
          unfold permTestD1 CompilerParams.lSig CompilerParams.kPow CompilerParams.q
            CompilerParams.Sa CompilerParams.aSig CompilerParams.B CompilerParams.K
            CompilerParams.numPsiTerms CompilerParams.H_buf CompilerParams.h CompilerParams.s0
            CompilerParams.kInv
          simp only [P, P0, compilerParamsOf, hP_exact.1, hP_exact.2.1, hP0_exact.1,
              hP0_exact.2.1]; rfl
        have hE0 : permTestE0 P = permTestE0 P0 := by
          unfold permTestE0 CompilerParams.Sa CompilerParams.aSig CompilerParams.q
            CompilerParams.kPow CompilerParams.B CompilerParams.K CompilerParams.numPsiTerms
            CompilerParams.lSig CompilerParams.s0 CompilerParams.kInv
          simp only [P, P0, compilerParamsOf, hP_exact.1, hP_exact.2.1, hP0_exact.1,
              hP0_exact.2.1]; rfl
        have hE2 : permTestE2 P = permTestE2 P0 := by unfold permTestE2; rw [hE0]
        have hsame_q : P.q = P0.q ∧ P.Sa = P0.Sa ∧ P.B = P0.B ∧ P.Gprod = P0.Gprod ∧
            P.epsInv = P0.epsInv := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [P, P0, compilerParamsOf, CompilerParams.q, CompilerParams.kPow,
              CompilerParams.Sa, CompilerParams.aSig, CompilerParams.B, CompilerParams.K,
              CompilerParams.numPsiTerms, CompilerParams.lSig, CompilerParams.Gprod,
              CompilerParams.epsInv, hP_exact.1, hP_exact.2.1, hP0_exact.1, hP0_exact.2.1] <;> rfl
        have hE2c : (permTestE2 P : ℝ) / c =
            (permTestE2 P : ℝ) * (8 * (permTestD1 P : ℝ) / (r0 : ℝ)) := by
          dsimp [c]; field [hr0R.ne', hD1_pos.ne']
        rw [hE2c]
        have hL_le := le_max_right (1 : ℝ) ((2 + ∑ r : Fin T.words.length,
          (14 + 16 * (T.words[r].length : ℝ))) * ((m4 : ℝ) * (P.epsInv : ℝ)))
        have hmul := mul_le_mul_of_nonneg_right hL_le (by positivity :
          0 ≤ (permTestE2 P : ℝ) * (8 * (permTestD1 P : ℝ) / (r0 : ℝ)))
        have hLF_eq : ((max 1 ((2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
            ((m4 : ℝ) * (P.epsInv : ℝ)))) * ((permTestE2 P : ℝ) * (8 * (permTestD1 P : ℝ) /
                (r0 : ℝ)))) ≤
            (permTestLF T D r0 : ℝ) := by
          unfold permTestLF; dsimp only
          have hP0_r0 : P0.r0 = r0 := hP0_exact.2.1
          have hD1' : ((4 + P0.lSig) * P0.kPow + 16 * (P0.B + 1) + P0.Sa + P0.H_buf + 2) =
              permTestD1 P := by rw [← hD1]; rfl
          have hE0' : (1 + P0.Sa * (P0.lSig + 5) + 4 * (2 * P0.B + P0.s0 / 8) +
              2 * P0.B * P0.q * (P0.lSig + 9)) = permTestE0 P := by rw [← hE0]; rfl
          have hE2' : (1 + P0.Sa * (P0.lSig + 5) + 4 * (2 * P0.B + P0.s0 / 8) +
              2 * P0.B * P0.q * (P0.lSig + 9)) * (1 + 8 * P0.B + 4 * P0.B * P0.q) =
                  permTestE2 P := by
            rw [← hE2]; rfl
          have hm4' : (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7) +
              2 * P0.B * P0.q * (100000 * P0.q ^ 2) * 4 * P0.q *
                (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7)) +
              2 * P0.B * P0.q * P0.lSig * P0.Gprod * 8 * P0.q *
                (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7) +
                  2 * P0.B * P0.q * (100000 * P0.q ^ 2) * 4 * P0.q *
                    (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7))) +
              2 * P0.B * P0.q * 2 *
                (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7) +
                  2 * P0.B * P0.q * (100000 * P0.q ^ 2) * 4 * P0.q *
                    (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7)) +
                  2 * P0.B * P0.q * P0.lSig * P0.Gprod * 8 * P0.q *
                    (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7) +
                      2 * P0.B * P0.q * (100000 * P0.q ^ 2) * 4 * P0.q *
                        (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7)))) *
                P0.epsInv +
              2 * P0.B * P0.q * 2 *
                (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7) +
                  2 * P0.B * P0.q * (100000 * P0.q ^ 2) * 4 * P0.q *
                    (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7)) +
                  2 * P0.B * P0.q * P0.lSig * P0.Gprod * 8 * P0.q *
                    (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7) +
                      2 * P0.B * P0.q * (100000 * P0.q ^ 2) * 4 * P0.q *
                        (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7))) +
                  2 * P0.B * P0.q * 2 *
                    (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7) +
                      2 * P0.B * P0.q * (100000 * P0.q ^ 2) * 4 * P0.q *
                        (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7)) +
                      2 * P0.B * P0.q * P0.lSig * P0.Gprod * 8 * P0.q *
                        (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7) +
                          2 * P0.B * P0.q * (100000 * P0.q ^ 2) * 4 * P0.q *
                            (1 + P0.Sa * (P0.lSig + 3) + 2 * P0.B * P0.q * (P0.lSig + 7)))) *
                    P0.epsInv) * P0.epsInv) = m4 := by
            dsimp only [m4, m3, m2, m1, mCoeff]
            rw [← hsame_q.1, ← hsame_q.2.1, ← hsame_q.2.2.1, ← hsame_q.2.2.2.1, ← hsame_q.2.2.2.2]
            rfl
          push_cast; simp only [hP0_r0, ← hsame_q.2.2.2.2, hD1', hE2']
          exact_mod_cast (by
            have h := le_max_iff.mpr (Or.inr (le_max_right
              (max 1 (max (4 * (5 + 4 * (permTestD1 P : ℚ)) / r0)
                (16 * (permTestD1 P : ℚ) * (permTestE0 P : ℚ) / r0)))
              (max 1 ((2 + (∑ r : Fin T.words.length, (14 + 16 * (T.words[r]).length) : ℚ)) *
                ((m4 : ℚ) * (P.epsInv : ℚ))) *
                ((permTestE2 P : ℚ) * (8 * (permTestD1 P : ℚ) / r0)))))
            simpa [hm4'] using h)
        exact le_trans hmul hLF_eq
      calc 1 - (acceptanceFrac T M_fin : ℝ)
          ≤ (2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
              ((m4 : ℝ) * (P.epsInv : ℝ) * e0) := hMfin_le
        _ = ((2 + ∑ r : Fin T.words.length, (14 + 16 * (T.words[r].length : ℝ))) *
              ((m4 : ℝ) * (P.epsInv : ℝ)) * ((permTestE2 P : ℝ) / c)) * u := by
            dsimp [e0]; ring
        _ ≤ (permTestLF T D r0 : ℝ) * u := mul_le_mul_of_nonneg_right hLF_ge_L hu0.le
    have htv_ge : (acceptanceFrac T M_fin : ℝ) ≤ testValue T := by
      have hbdd : BddAbove { x : ℝ | ∃ M : FinitePermModel T, x = (acceptanceFrac T M : ℝ) } := by
        refine ⟨1, ?_⟩; rintro _ ⟨M', rfl⟩; unfold acceptanceFrac
        have hpos : (0 : ℚ) < (M'.size : ℚ) := Nat.cast_pos.mpr M'.hSize
        have hle : ((Finset.univ.filter (fun v => vertexPasses T M' v = true)).card : ℚ) ≤
            (M'.size : ℚ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M'.size)
        exact_mod_cast (div_le_one hpos).mpr hle
      exact le_csSup hbdd ⟨M_fin, rfl⟩
    linarith

theorem permTest_soundness_core (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0) :
    (rt : ℝ) + ((1 - testValue T) / (permTestLF T D r0 : ℝ)) ^ 2 ≤
      R_J (permTestToLossTable T D r0 rt) D hD0.le := by
  let L := permTestToLossTable T D r0 rt
  have hLF_pos : 0 < (permTestLF T D r0 : ℝ) := by exact_mod_cast permTestLF_pos T D r0
  have htv_le1 : testValue T ≤ 1 := by
    unfold testValue
    exact csSup_le ⟨(acceptanceFrac T ⟨1, zero_lt_one, fun _ => Equiv.refl _⟩ : ℝ), ⟨_, rfl⟩⟩ (by
      rintro _ ⟨M, rfl⟩; unfold acceptanceFrac
      have hpos : (0 : ℚ) < (M.size : ℚ) := Nat.cast_pos.mpr M.hSize
      have hle : ((Finset.univ.filter (fun v => vertexPasses T M v = true)).card : ℚ) ≤
          (M.size : ℚ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M.size)
      exact_mod_cast (div_le_one hpos).mpr hle)
  have hblock : ∀ b : ℕ+, (rt : ℝ) + ((1 - testValue T) / (permTestLF T D r0 : ℝ)) ^ 2 ≤
      log2 (K_J L b D hD0.le : ℝ) / (b.1 : ℝ) := by
    intro b
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    obtain ⟨μ, l, hμ, hl, hcost, hrate, hs_nn⟩ :=
      largest_JCover_eq62_channel T hD0 hD1 hr0 hrt1 hrt2 b
    let s : ℝ := ((b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ - (b.1 : ℝ) * (rt : ℝ)) / (b.1 : ℝ)
    have hs_eq : (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s =
        (b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ := by
      dsimp [s]; field [hb_pos.ne']
    have hs_nonneg : 0 ≤ s := div_nonneg hs_nn hb_pos.le
    have hs_le_logK : (rt : ℝ) + s ≤ log2 (K_J L b D hD0.le : ℝ) / (b.1 : ℝ) := by
      rw [← mul_le_mul_left hb_pos]
      have h1 : (b.1 : ℝ) * ((rt : ℝ) + s) = (b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ := by
        linarith [hs_eq]
      have h2 : (b.1 : ℝ) * (log2 (K_J L b D hD0.le : ℝ) / (b.1 : ℝ)) =
          log2 (K_J L b D hD0.le : ℝ) := by field_simp [hb_pos.ne']
      linarith
    have hsq_le : ((1 - testValue T) / (permTestLF T D r0 : ℝ)) ^ 2 ≤ s := by
      by_cases hs0 : s = 0
      · rw [hs0]
        have htv1 : 1 - testValue T = 0 := by
          have hnn : 0 ≤ 1 - testValue T := by linarith
          by_contra hne
          have hpos : 0 < 1 - testValue T := lt_of_le_of_ne hnn (Ne.symm hne)
          let u := (1 - testValue T) / (2 * (permTestLF T D r0 : ℝ))
          have hu0 : 0 < u := div_pos hpos (by positivity)
          have hle := permTest_soundness_aux T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost hs_eq hu0
            (by rw [hs0]; positivity)
          have heq : (permTestLF T D r0 : ℝ) * u = (1 - testValue T) / 2 := by
            dsimp [u]; field [hLF_pos.ne']
          linarith
        rw [htv1, zero_div, sq_eq_zero_iff]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
        let u := Real.sqrt s
        have hu0 : 0 < u := Real.sqrt_pos.mpr hs_pos
        have hsu : s ≤ u ^ 2 := by dsimp [u]; rw [Real.sq_sqrt hs_pos.le]
        have hle := permTest_soundness_aux T hD0 hD1 hr0 hrt1 hrt2 b hμ hl hcost hs_eq hu0 hsu
        have hdiv : (1 - testValue T) / (permTestLF T D r0 : ℝ) ≤ u := (div_le_iff₀ hLF_pos).mpr
          (by linarith)
        have hnn : 0 ≤ (1 - testValue T) /
            (permTestLF T D r0 : ℝ) := div_nonneg (by linarith) hLF_pos.le
        have hsq := pow_le_pow_left₀ hnn hdiv 2
        simpa [u, Real.sq_sqrt hs_pos.le] using hsq
    linarith
  unfold R_J
  exact le_ciInf hblock

theorem permTest_equality_iff (T : PermTest) {D r0 rt : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0) :
    testValue T = 1 ↔ R_J (permTestToLossTable T D r0 rt) D hD0.le = (rt : ℝ) := by
  have hsound := permTest_soundness_core T hD0 hD1 hr0 hrt1 hrt2
  constructor
  · intro h1
    have hcomp := permTest_completeness_core T h1 hD0 hD1 hr0 hrt1 hrt2
    rw [h1, sub_self, zero_div, zero_pow (by norm_num), add_zero] at hsound
    exact le_antisymm hcomp hsound
  · intro hEq
    rw [hEq] at hsound
    have hsq0 : ((1 - testValue T) / (permTestLF T D r0 : ℝ)) ^ 2 ≤ 0 := by linarith
    have hzero : (1 - testValue T) / (permTestLF T D r0 : ℝ) = 0 := by
      have := le_antisymm hsq0 (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    have hLF_ne : (permTestLF T D r0 : ℝ) ≠ 0 := by exact_mod_cast (permTestLF_pos T D r0).ne'
    have h1m : 1 - testValue T = 0 := (div_eq_zero_iff.mp hzero).resolve_right hLF_ne
    linarith

theorem permTest_gap_transfer (T : PermTest) {D r0 rt gap : ℚ}
    (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) (hrt1 : r0 / 2 ≤ rt) (hrt2 : rt ≤ r0)
    (hgap : 0 < gap) :
    (testValue T = 1 → R_J (permTestToLossTable T D r0 rt) D hD0.le = (rt : ℝ)) ∧
    (testValue T ≤ 1 - (gap : ℝ) →
      (rt : ℝ) + ((gap : ℝ) / (permTestLF T D r0 : ℝ)) ^ 2 ≤
        R_J (permTestToLossTable T D r0 rt) D hD0.le) := by
  refine ⟨(permTest_equality_iff T hD0 hD1 hr0 hrt1 hrt2).mp, fun hle => ?_⟩
  have hsound := permTest_soundness_core T hD0 hD1 hr0 hrt1 hrt2
  have hLF_pos : 0 < (permTestLF T D r0 : ℝ) := by exact_mod_cast permTestLF_pos T D r0
  have hgapR : (gap : ℝ) ≤ 1 - testValue T := by linarith
  have hdiv : (gap : ℝ) / (permTestLF T D r0 : ℝ) ≤
      (1 - testValue T) / (permTestLF T D r0 : ℝ) := div_le_div_of_nonneg_right hgapR hLF_pos.le
  have hsq := pow_le_pow_left₀ (div_nonneg (Rat.cast_nonneg.mpr hgap.le) hLF_pos.le) hdiv 2
  linarith

end SoundnessCore

end UMT2
