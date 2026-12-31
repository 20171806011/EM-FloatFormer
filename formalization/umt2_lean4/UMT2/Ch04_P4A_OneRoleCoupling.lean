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
# UMT-2 Chapter 4 Part 4A: One-Role Coupling & Fiber Entropy Bounds
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

section OneRoleCoupling

lemma prod_pi_isProbDist {α : Type*} [Fintype α] [DecidableEq α]
    (β : α → Type*) [∀ a, Fintype (β a)]
    (p : ∀ a, β a → ℝ) (hp : ∀ a, IsProbDist (p a)) :
    IsProbDist (fun f : ∀ a, β a => ∏ a : α, p a (f a)) := by
  refine ⟨fun f => Finset.prod_nonneg (fun a _ => (hp a).1 (f a)), ?_⟩
  have hsum := (Fintype.prod_sum p).symm
  have h1 : (∏ a : α, ∑ x : β a, p a x) = 1 :=
    Finset.prod_eq_one (fun a _ => (hp a).2)
  linarith [hsum, h1]

lemma prod_pi_eval_marginal {α : Type*} [Fintype α] [DecidableEq α]
    (β : α → Type*) [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]
    (p : ∀ a, β a → ℝ) (hp : ∀ a, IsProbDist (p a)) (a0 : α) (b0 : β a0) :
    (∑ f : ∀ a, β a, if f a0 = b0 then ∏ a : α, p a (f a) else 0) = p a0 b0 := by
  let S_rest := { a : α // a ≠ a0 }
  let e : (β a0 × (∀ s : S_rest, β s.1)) ≃ (∀ a, β a) :=
    { toFun := fun ⟨y, g⟩ a => if h : a = a0 then h ▸ y else g ⟨a, h⟩
      invFun := fun f => (f a0, fun s => f s.1)
      left_inv := fun ⟨y, g⟩ =>
        Prod.ext (by simp) (funext fun ⟨a, ha⟩ => by simp [ha])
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
          (fun ⟨a, ha⟩ _ => by simp [e, ha])).symm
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
    (prod_pi_isProbDist (fun s : { a : α // a ≠ a0 } => β s.1)
      (fun s => p s.1) (fun s => hp s.1)).2
  simp_rw [hrest_one, mul_one]
  rw [Finset.sum_eq_single b0]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma maxStepOp_prop {N : ℕ} (α : Fin N → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (i : Fin N) (p0 q0 : α i → ℝ) (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) :
    ∃ κ : α i × α i → ℝ, IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
      (∑ ab : α i × α i, (if ab.1 ≠ ab.2 then κ ab else 0)) = tvDist p0 q0 ∧
      (∀ f g : α i → ℝ, |probCov κ f g| ≤ 1 * Real.sqrt (probVar p0 f * probVar q0 g)) := by
  obtain ⟨κ, hκ, hml, hmr, hdis⟩ := maximal_coupling hp0 hq0
  have hml' : margLeft κ = p0 := funext hml
  have hmr' : margRight κ = q0 := funext hmr
  refine ⟨κ, hκ, hml', hmr', hdis, fun f g => ?_⟩
  rw [one_mul, ← hml', ← hmr']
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
  have hκ : maxStepOp α i p0 q0 = Classical.choose (maxStepOp_prop α i p0 q0 hp0 hq0) := by
    unfold maxStepOp; simp only [hp0, hq0, and_self, ↓reduceDIte]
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
      (_hp : IsProbDist p) (_hq₁ : IsProbDist q₁) (_hq₂ : IsProbDist q₂)
      {ρ₁ ρ₂ : ℝ} (_hρ₁ : 0 ≤ ρ₁) (_hρ₂ : 0 ≤ ρ₂)
      (op₁ op₂ : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
      (_hop₁ : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := op₁ i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ₁ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (_hop₂ : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := op₂ i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ₂ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (f : ∀ i : Fin N, (α i → ℝ) → ℝ),
      expectedStepSum N α inhab p q₁ op₁ (fun i p0 _ _ => f i p0) =
        expectedStepSum N α inhab p q₂ op₂ (fun i p0 _ _ => f i p0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, α, _, _, inhab, p, q₁, q₂, hp, hq₁, hq₂, ρ₁, ρ₂, hρ₁, hρ₂, op₁, op₂, hop₁, hop₂, f => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x => ∑ a : α (Fin.last n), p (e (a, x))
      let q1_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q₁ (e (b, x'))
      let q2_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x' =>
        ∑ b : α (Fin.last n), q₂ (e (b, x'))
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq1_init : IsProbDist q1_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq₁.1 _), by
        dsimp [q1_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => q₁ (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq₁.2⟩
      have hq2_init : IsProbDist q2_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq₂.1 _), by
        dsimp [q2_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => q₂ (e ax))]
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
        dsimp only
        refine Finset.sum_congr rfl (fun x _ => ?_)
        have hm : ∑ y, γ1 (x, y) = p_init x := by rw [← hγ1.2.1]; rfl
        rw [← Finset.sum_mul, hm]
      have hlast2 : ∑ xy : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc),
          γ2 xy * f (Fin.last n) (p_step xy.1) =
          ∑ x : ∀ i : Fin n, α i.castSucc, p_init x * f (Fin.last n) (p_step x) := by
        rw [Fintype.sum_prod_type]
        dsimp only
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
      (_hp : IsProbDist p) (_hq : ∀ i, IsProbDist (q_marg i))
      {ρ : ℝ} (_hρ : 0 ≤ ρ)
      (op : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
      (_hop : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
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
        prod_pi_isProbDist (fun (i : Fin n) => α i.castSucc) q_marg_init
          (fun i => hq i.castSucc)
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
          rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
          exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
        (fun i => hq i.castSucc) hρ (fun i => op i.castSucc)
        (fun i => hop i.castSucc) (fun i => f i.castSucc)
      dsimp only at hrec
      have hq_pt : ∀ x' : ∀ i : Fin n, α i.castSucc,
          (∑ b : α (Fin.last n), q_prod (Fin.snocEquiv α (b, x'))) = q_prod_init x' :=
        congrFun hq_init_eq
      simp_rw [hq_pt]
      rw [show (fun x' => q_prod_init x') = q_prod_init from rfl, hrec]
      congr 1
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x => ∑ a : α (Fin.last n), p (e (a, x))
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      let γ_init := buildStepCoupling n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_prod_init (fun i => op i.castSucc)
      have hγ_init := buildStepCoupling_prop n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_prod_init hp_init hq_prod_init_prob hρ (fun i => op i.castSucc)
        (fun i => hop i.castSucc)
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
      dsimp only
      by_cases hx' : q_prod_init x' = 0
      · have hzero : ∀ x0, γ_init (x0, x') = 0 := fun x0 => by
          have hsum : ∑ x1, γ_init (x1, x') = q_prod_init x' := by rw [← hγ_init.2.2.1]; rfl
          rw [hx'] at hsum
          exact le_antisymm (le_trans (Finset.single_le_sum (fun x1 _ => hγ_init.1.1 (x1, x'))
            (Finset.mem_univ x0)) hsum.le) (hγ_init.1.1 (x0, x'))
        have hzero_goal : buildStepCoupling n (fun i => α i.castSucc)
            (fun i => inhab i.castSucc)
            (fun x0 => ∑ a : α (Fin.last n), p ((Fin.snocEquiv α) (a, x0))) q_prod_init
            (fun i => op i.castSucc) (x, x') = 0 := hzero x
        rw [hzero_goal, zero_mul, zero_mul]
      · have hq_st : (fun b => if q_prod_init x' = 0 then
            (if b = inhab (Fin.last n) then 1 else 0)
            else q_prod ((Fin.snocEquiv α) (b, x')) / q_prod_init x') = q_marg (Fin.last n) := by
          simp only [hx', ↓reduceIte]
          exact hq_step_eq x' hx'
        rw [hq_st]

private lemma expectedStepSum_congr :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (_hp : IsProbDist p) (_hq : IsProbDist q)
      {ρ : ℝ} (_hρ : 0 ≤ ρ)
      (stepOp : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
      (_hstepOp : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := stepOp i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (c1 c2 : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ) → ℝ)
      (_heq : ∀ i p0 q0, IsProbDist p0 → IsProbDist q0 →
        c1 i p0 q0 (stepOp i p0 q0) = c2 i p0 q0 (stepOp i p0 q0)),
      expectedStepSum N α inhab p q stepOp c1 = expectedStepSum N α inhab p q stepOp c2 :=
  fun N α _ _ inhab p q hp hq _ hρ stepOp hstepOp c1 c2 heq =>
    le_antisymm
      (expectedStepSum_mono N α inhab p q hp hq hρ stepOp hstepOp c1 c2
        (fun i p0 q0 hp0 hq0 => (heq i p0 q0 hp0 hq0).le))
      (expectedStepSum_mono N α inhab p q hp hq hρ stepOp hstepOp c2 c1
        (fun i p0 q0 hp0 hq0 => (heq i p0 q0 hp0 hq0).ge))

private lemma expectedStepSum_kl_unif {N : ℕ} (α : Fin N → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (inhab : ∀ i, α i)
    (p : (∀ i, α i) → ℝ) (hp : IsProbDist p)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (op : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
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
    refine expectedStepSum_congr N α inhab p u_prod hp hu_prod_prob hρ op hop _ _ ?_
    intro i p0 _ hp0 _
    exact hkl_sum i p0 hp0
  rw [hstep_sum_eq]
  have hsub := expectedStepSum_sub N α inhab p u_prod op
    (fun i _ _ _ => log2 (Fintype.card (α i) : ℝ)) (fun _ p0 _ _ => shannonEntropy p0)
  rw [hsub, expectedStepSum_const N α inhab p u_prod hp hu_prod_prob hρ op hop
    (fun i => log2 (Fintype.card (α i) : ℝ)),
    expectedStepSum_entropy_left N α inhab p u_prod hp hu_prod_prob hρ op hop]

noncomputable def stepCondAt :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (_inhab : ∀ i, α i) (_p : (∀ i, α i) → ℝ) (k : Fin N) (_y : ∀ i, α i), α k → ℝ
  | 0, _, _, _, _, _, k, _, _ => Fin.elim0 k
  | n + 1, α, _, _, inhab, p, k, y, a =>
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x => ∑ b : α (Fin.last n), p (e (b, x))
      let y_init : ∀ i : Fin n, α i.castSucc := fun i => y i.castSucc
      Fin.lastCases
        (fun a' => if p_init y_init = 0 then (if a' = inhab (Fin.last n) then 1 else 0)
         else p (e (a', y_init)) / p_init y_init)
        (fun j => stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
          p_init j y_init)
        k a

private lemma stepCondAt_last {n : ℕ} (α : Fin (n + 1) → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (inhab : ∀ i, α i) (p : (∀ i, α i) → ℝ) (y : ∀ i, α i) :
    stepCondAt (n + 1) α inhab p (Fin.last n) y = fun a' =>
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ :=
        fun x => ∑ b : α (Fin.last n), p (e (b, x))
      let y_init : ∀ i : Fin n, α i.castSucc := fun i => y i.castSucc
      if p_init y_init = 0 then (if a' = inhab (Fin.last n) then 1 else 0)
      else p (e (a', y_init)) / p_init y_init := by
  ext a'
  rw [stepCondAt.eq_2]
  simp only [Fin.lastCases_last]

private lemma stepCondAt_castSucc {n : ℕ} (α : Fin (n + 1) → Type*)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (inhab : ∀ i, α i) (p : (∀ i, α i) → ℝ) (j : Fin n) (y : ∀ i, α i) :
    stepCondAt (n + 1) α inhab p j.castSucc y =
      stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        (fun x => ∑ b : α (Fin.last n), p (Fin.snocEquiv α (b, x)))
        j (fun i => y i.castSucc) := by
  ext a'
  rw [stepCondAt.eq_2]
  simp only [Fin.lastCases_castSucc]

private lemma stepCondAt_isProbDist :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p : (∀ i, α i) → ℝ) (_hp : IsProbDist p)
      (k : Fin N) (y : ∀ i, α i),
      IsProbDist (stepCondAt N α inhab p k y)
  | 0, _, _, _, _, _, _, k, _ => Fin.elim0 k
  | n + 1, α, _, _, inhab, p, hp, k, y => by
      let e := Fin.snocEquiv α
      let p_init : (∀ i : Fin n, α i.castSucc) → ℝ := fun x => ∑ b : α (Fin.last n), p (e (b, x))
      have hp_init : IsProbDist p_init := ⟨fun x => Finset.sum_nonneg (fun _ _ => hp.1 _), by
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun bx => p (e bx))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      refine Fin.lastCases ?_ ?_ k
      · rw [stepCondAt_last]
        let y_init : ∀ i : Fin n, α i.castSucc := fun i => y i.castSucc
        dsimp only
        by_cases hy : (∑ b : α (Fin.last n),
            p ((Fin.snocEquiv α) (b, fun i => y i.castSucc))) = 0
        · simp only [hy, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => ?_, ?_⟩
          · simp only [hy, ↓reduceIte]
            exact div_nonneg (hp.1 _) (hp_init.1 y_init)
          · simp only [hy, ↓reduceIte, ← finset_sum_div]
            exact div_self hy
      · intro j
        dsimp [stepCondAt]
        simp only [Fin.lastCases_castSucc]
        exact stepCondAt_isProbDist n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
          p_init hp_init j (fun i => y i.castSucc)

private lemma expectedStepSum_stepCondAt :
    ∀ (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (_hp : IsProbDist p) (_hq : IsProbDist q)
      {ρ : ℝ} (_hρ : 0 ≤ ρ)
      (op : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
      (_hop : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
        let κ := op i p0 q0
        IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
        (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
      (f : ∀ k : Fin N, (α k → ℝ) → ℝ),
      let γ := buildStepCoupling N α inhab p q op
      (∑ xy : (∀ i, α i) × (∀ i, α i), γ xy * ∑ k : Fin N, f k (stepCondAt N α inhab p k xy.1)) =
        expectedStepSum N α inhab p q op (fun k p0 _ _ => f k p0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, f => by simp [expectedStepSum]
  | n + 1, α, _, _, inhab, p, q, hp, hq, ρ, hρ, op, hop, f => by
      intro γ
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
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun bx => q (e bx))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      have hp_s : ∀ x, IsProbDist (p_step x) := fun x => by
        by_cases hx : p_init x = 0
        · simp only [p_step, hx, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => ?_, ?_⟩
          · dsimp [p_step]; simp only [hx, ↓reduceIte]; exact div_nonneg (hp.1 _) (hp_init.1 x)
          · dsimp [p_step]; simp only [hx, ↓reduceIte, ← finset_sum_div]; exact div_self hx
      have hq_s : ∀ x', IsProbDist (q_step x') := fun x' => by
        by_cases hx' : q_init x' = 0
        · simp only [q_step, hx', ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun b => ?_, ?_⟩
          · dsimp [q_step]; simp only [hx', ↓reduceIte]; exact div_nonneg (hq.1 _) (hq_init.1 x')
          · dsimp [q_step]; simp only [hx', ↓reduceIte, ← finset_sum_div]; exact div_self hx'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init (fun i => op i.castSucc)
      let eProd : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
          (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
          ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
      have hcond_eq_cast : ∀ (a : α (Fin.last n)) (x : ∀ i : Fin n, α i.castSucc) (j : Fin n),
          stepCondAt (n + 1) α inhab p j.castSucc (e (a, x)) =
          stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x := by
        intro a x j
        rw [stepCondAt_castSucc]
        have hinit_eq : (fun i : Fin n => e (a, x) i.castSucc) = x := by ext i; simp [e]
        exact congrArg (stepCondAt n (fun i => α i.castSucc)
          (fun i => inhab i.castSucc) p_init j) hinit_eq
      have hcond_eq_last : ∀ (a : α (Fin.last n)) (x : ∀ i : Fin n, α i.castSucc),
          stepCondAt (n + 1) α inhab p (Fin.last n) (e (a, x)) = p_step x := by
        intro a x
        rw [stepCondAt_last]
        have hinit_eq : (fun i : Fin n => e (a, x) i.castSucc) = x := by ext i; simp [e]
        dsimp only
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
          dsimp [γ, buildStepCoupling]
          have hs1 : e.symm ((eProd ((a, x), (b, x'))).1) = (a, x) := e.symm_apply_apply (a, x)
          have hs2 : e.symm ((eProd ((a, x), (b, x'))).2) = (b, x') := e.symm_apply_apply (b, x')
          rw [hs1, hs2]
          rfl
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
          rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ab =>
            op (Fin.last n) (p_step x) (q_step x') ab)]
          exact hk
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
        let t_fn : α (Fin.last n) → α (Fin.last n) → (∀ i : Fin n, α i.castSucc) → ℝ :=
          fun a b x' => γ_init (x, x') * op (Fin.last n) (p_step x) (q_step x') (a, b) *
            ((∑ j : Fin n, f j.castSucc
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)) +
             f (Fin.last n) (p_step x))
        change (∑ a, ∑ b, ∑ x', t_fn a b x') = ∑ x', ∑ b, ∑ a, t_fn a b x'
        calc
          (∑ a, ∑ b, ∑ x', t_fn a b x')
              = ∑ a, ∑ x', ∑ b, t_fn a b x' := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ x', ∑ a, ∑ b, t_fn a b x' := Finset.sum_comm
          _ = ∑ x', ∑ b, ∑ a, t_fn a b x' := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [hreorder]
      have hprod : ∀ (g : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc) → ℝ),
          (∑ x, ∑ x', g (x, x')) = ∑ xx', g xx' :=
        fun g => (Fintype.sum_prod_type g).symm
      simp_rw [hsum_ab, mul_add, Finset.sum_add_distrib]
      rw [hprod (fun xy => γ_init xy * ∑ j : Fin n, f j.castSucc
        (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j xy.1)),
        hprod (fun xy => γ_init xy * f (Fin.last n) (p_step xy.1))]
      dsimp only [expectedStepSum]
      rw [← expectedStepSum_stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => op i.castSucc) (fun i => hop i.castSucc)
        (fun i => f i.castSucc)]

private lemma expectedStepSum_stepCondAt_single
    (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (op : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
    (hop : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
      let κ := op i p0 q0
      IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
      (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
    (k : Fin N) (g : ∀ j : Fin N, (α j → ℝ) → ℝ) :
    let γ := buildStepCoupling N α inhab p q op
    (∑ xy : (∀ i, α i) × (∀ i, α i),
      γ xy * g k (stepCondAt N α inhab p k xy.1)) =
    expectedStepSum N α inhab p q op (fun j p0 _ _ => if j = k then g j p0 else 0) := by
  classical
  intro γ
  have h := expectedStepSum_stepCondAt N α inhab p q hp hq hρ op hop
    (fun j p0 => if j = k then g j p0 else 0)
  have hlhs : (∑ xy : (∀ i, α i) × (∀ i, α i),
      γ xy * ∑ j : Fin N,
        if j = k then g j (stepCondAt N α inhab p j xy.1) else 0) =
      ∑ xy : (∀ i, α i) × (∀ i, α i),
        γ xy * g k (stepCondAt N α inhab p k xy.1) := by
    refine Finset.sum_congr rfl (fun xy _ => ?_)
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
    · intro j _ hj; simp [hj]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  exact hlhs.symm.trans h

lemma boolean_anova_offdiag_corr {q d : ℕ} (hq : 32 ≤ q) {Ξ : Type*} [Fintype Ξ]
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
      have hfun : (fun i : Fin d => if i ∈ (∅ : Finset (Fin d)) then
          diffCoordOp (q := q) (d := d) i else avgCoordOp (q := q) (d := d) i) =
          avgCoordOp (q := q) (d := d) := by funext i; simp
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
      rw [Finset.mul_sum]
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
      have hpow_card : (q : ℝ) ^ (-(d : ℤ)) * ((Fintype.card (Fin d → Fin q) : ℕ) : ℝ) = 1 := by
        simp only [Fintype.card_fun, Fintype.card_fin]
        exact hq_pow
      rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, hpow_card, one_mul]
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
      dsimp [μ]
      exact (hμ_const x x0 q0).trans hval_q0
    · dsimp [μ]; simp only [hy, ↓reduceIte]
      unfold anovaComp
      have hfun : (fun i : Fin d => if i ∈ (∅ : Finset (Fin d)) then
          diffCoordOp (q := q) (d := d) i else avgCoordOp (q := q) (d := d) i) =
          avgCoordOp (q := q) (d := d) := by funext i; simp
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
    have hpt : ∀ x : Fin d → Fin q,
        (∑ y : Fin q, (if y = q0 then p else 0) * (if y = q0 then p else 0)) = p * p := by
      intro x
      rw [Finset.sum_eq_single q0]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hpow_card : (q : ℝ) ^ (-(d : ℤ)) * ((Fintype.card (Fin d → Fin q) : ℕ) : ℝ) = 1 := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact hq_pow
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, hpow_card, one_mul, sq]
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
    rw [Finset.mul_sum]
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
    rw [applyCoordList_sum (offDiagCoordOp (q := q) (d := d))
      (offDiagCoordOp_add (q := q) (d := d))
      (offDiagCoordOp_zero (q := q) (d := d)) Finset.univ (List.finRange d)]
    ext x y
    refine Finset.sum_congr rfl (fun S _ => ?_)
    exact congrFun (congrFun (offDiagCoordOp_anovaComp hq2 S Ybar) x) y
  have hη_anova : vecInnerQ Ybar (applyCoordList offDiagCoordOp (List.finRange d) Ybar) =
      ∑ S : Finset (Fin d), (-lam) ^ S.card * vecNormSqQ (anovaComp S Ybar) := by
    rw [hT_sum]
    have hsumY : Ybar = fun x y => ∑ S : Finset (Fin d), anovaComp S Ybar x y := by
      ext x y; exact (anova_sum_all Ybar x y).symm
    conv_lhs => arg 1; rw [hsumY]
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
      simp_rw [hpt, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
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
          mul_le_mul_of_nonneg_left (by rcases hf01 x s with h | h <;> linarith)
            (mul_nonneg (by positivity) (hξ.1 s))))
      _ = ∑ x : Fin d → Fin q, (q : ℝ) ^ (-(d : ℤ)) * ∑ s : Ξ, ξLaw s := by
        refine Finset.sum_congr rfl (fun x _ => by simp_rw [mul_one, ← Finset.mul_sum])
      _ = 1 := by
        simp_rw [hξ.2, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_pow, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero d hq_ne)]
  have hp_var : 0 ≤ p - p ^ 2 := by nlinarith
  have h1m_lam : 1 ≤ 2 * (1 - lam ^ 2) := by linarith
  have hmul : p * (1 - p) ≤ 2 * (1 - lam ^ 2) * (p * (1 - p)) := by
    nlinarith [hp_var]
  rw [hη_dis_eq]
  have hring : 2 * (1 - lam ^ 2) * (p * (1 - p)) =
      2 * p - 2 * (p ^ 2 + lam ^ 2 * (p - p ^ 2)) := by ring
  linarith [hinner_bound, hmul, hring]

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

lemma compilerParams_D1_bounds (P : CompilerParams) :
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
    have hM0_nat : P.M0 = 2 ^ ((4 + P.lSig) * P.kPow) * P.T_tag := by
      unfold CompilerParams.M0 CompilerParams.q
      rw [← pow_mul, mul_comm P.kPow]
    have h1 : (P.M0 : ℝ) = ((2 ^ ((4 + P.lSig) * P.kPow) : ℕ) : ℝ) * (P.T_tag : ℝ) := by
      rw [hM0_nat, Nat.cast_mul]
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
          have hk_le_q : P.kPow ≤ P.q := (Nat.lt_pow_self (by norm_num : 1 < 2)).le
          have hw : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
          calc
            P.kPow ≤ P.q := hk_le_q
            _ ≤ 64 * P.q := by omega
            _ = 64 * P.q * 1 := (Nat.mul_one _).symm
            _ ≤ 64 * P.q * 2 ^ ℓ := Nat.mul_le_mul_left _ hw)
  have hSa_le_B : P.Sa ≤ P.B := by unfold CompilerParams.B; omega
  have hZa := log2_Z_num_sub_Sa P
  have hlk_ge5 : 5 ≤ P.lSig * P.kPow :=
    le_trans (by omega : 5 ≤ 1 * 5) (Nat.mul_le_mul P.lSig_pos P.five_le_kPow)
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
    have h4l : (4 + (P.lSig : ℝ)) * (P.kPow : ℝ) =
        4 * (P.kPow : ℝ) + (P.lSig : ℝ) * (P.kPow : ℝ) := by ring
    linarith
  · unfold permTestRa; linarith
  · unfold permTestRa; linarith
  · unfold permTestRa; linarith

lemma largest_JCover_eq62_channel (T : PermTest) {D r0 rt : ℚ}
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
    have hneg : ∀ u : Word L.X b.1,
        -(if μ u = 0 then (0 : ℝ) else μ u * log2 (μ u)) =
        if μ u = 0 then 0 else -(μ u * log2 (μ u)) := fun u => by split_ifs <;> ring
    rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl (fun u _ => (hneg u).trans (hpt u)),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hB0_posR.ne', one_mul]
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
  have heq62 := permTest_eq_6_2 T hD0 hD1 hr0 hrt1 hrt2 b (ι := Unit) (fun _ => (1 : ℝ))
    ⟨fun _ => zero_le_one, by simp⟩ (fun _ => μ) (fun _ => hμ_prob) (fun _ => l)
    (fun _ => hl_upper) (D_lim := (D : ℝ)) (K_bound := K_bound) hK_bound_pos
    (by rw [Finset.univ_unique, Finset.sum_singleton, one_mul]; exact hcost)
    (by rw [Finset.univ_unique, Finset.sum_singleton, one_mul, hlog_Kb])
  have hs_tot_nn : 0 ≤ (b.1 : ℝ) * log2 (L.X : ℝ) - shannonEntropy μ - (b.1 : ℝ) * (rt : ℝ) := by
    have h1 := heq62.1
    rw [hlog_Kb] at h1
    linarith
  exact ⟨μ, l, hμ_prob, hl_upper, hcost, hrate_le, hs_tot_nn⟩

private lemma eq63_fib_deficit_aux (P : CompilerParams) (b : ℕ+) (maskR : Fin b.1 → Bool)
    (pFibR : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (hpFibR : IsProbDist pFibR) :
    (b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) - shannonEntropy pFibR ≤
    expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      pFibR pFibR (permTestStepOp P b.1 maskR) (permTestStepSlack P b.1 maskR) +
    ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
      ∑ i : Fin b.1, (if maskR i then (1 : ℝ) else 0) := by
  have hop : ∀ (k : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 k → ℝ),
      IsProbDist p0 → IsProbDist q0 →
      let κ := permTestStepOp P b.1 maskR k p0 q0
      IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
      (∀ f g : stepAlpha P b.1 k → ℝ,
        |probCov κ f g| ≤ (3 / 4 : ℝ) * Real.sqrt (probVar p0 f * probVar q0 g)) :=
    fun k p0 q0 hp0 hq0 => permTestStepOp_prop P b.1 maskR k p0 q0 hp0 hq0
  let logAlph : Fin (b.1 * (P.lSig + 1)) → ℝ := fun k =>
    if k.1 % (P.lSig + 1) < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ)
  let activeCap : Fin (b.1 * (P.lSig + 1)) → ℝ := fun k =>
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
    if maskR i then logAlph k else 0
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
          dsimp [logAlph]; rw [hk_mod j.castSucc]; simp only [Fin.val_castSucc, j.2, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
      have hlast : logAlph (prodStepEquiv P b.1 (i, Fin.last P.lSig)) = log2 (P.T_tag : ℝ) := by
        dsimp [logAlph]; rw [hk_mod (Fin.last P.lSig)]
        simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceIte]
      rw [hhead, hlast]
    rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum_act : (∑ k : Fin (b.1 * (P.lSig + 1)), activeCap k) =
      ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
        ∑ i : Fin b.1, (if maskR i then (1 : ℝ) else 0) := by
    rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type]
    have hrow : ∀ i : Fin b.1,
        (∑ s : Fin (P.lSig + 1), activeCap (prodStepEquiv P b.1 (i, s))) =
        (if maskR i then (1 : ℝ) else 0) *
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
            (Nat.lt_of_lt_of_eq (prodStepEquiv P b.1 (i, s)).2
              (Nat.mul_comm _ _))⟩ : Fin b.1) = i :=
        fun s => by ext; exact hk_div s
      by_cases hm : maskR i
      · simp only [hm, ↓reduceIte, one_mul]
        rw [Fin.sum_univ_castSucc]
        have hhead : (∑ j : Fin P.lSig, activeCap (prodStepEquiv P b.1 (i, j.castSucc))) =
            (P.lSig : ℝ) * (P.kPow : ℝ) := by
          have h1 : ∀ j : Fin P.lSig, activeCap (prodStepEquiv P b.1 (i, j.castSucc)) =
              (P.kPow : ℝ) := fun j => by
            dsimp [activeCap, logAlph]
            rw [hi_eq j.castSucc, hk_mod j.castSucc]
            simp only [hm, ↓reduceIte, Fin.val_castSucc, j.2]
          rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
        have hlast : activeCap (prodStepEquiv P b.1 (i, Fin.last P.lSig)) =
            log2 (P.T_tag : ℝ) := by
          dsimp [activeCap, logAlph]
          rw [hi_eq (Fin.last P.lSig), hk_mod (Fin.last P.lSig)]
          simp only [hm, ↓reduceIte, Fin.val_last, Nat.lt_irrefl]
        rw [hhead, hlast]
      · have hmf : maskR i = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero (fun s _ => ?_)
        dsimp [activeCap]
        rw [hi_eq s, hmf]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_congr rfl (fun i _ => hrow i), ← Finset.sum_mul, mul_comm]
  have hpt : ∀ (k : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 k → ℝ),
      IsProbDist p0 → IsProbDist q0 →
      logAlph k - (shannonEntropy p0 + shannonEntropy q0) / 2 ≤
        permTestStepSlack P b.1 maskR k p0 q0 (permTestStepOp P b.1 maskR k p0 q0) +
          activeCap k := by
    intro k p0 q0 hp0 hq0
    have hsl := permTestStepSlack_lower_props P b.1 maskR k p0 q0 hp0 hq0
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
    by_cases hm : maskR i = true
    · have hact_eq : activeCap k = logAlph k := by
        dsimp [activeCap]
        simp only [show maskR ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = true from hm,
          ↓reduceIte]
      rw [hact_eq]
      have hH_nn : ∀ p' : stepAlpha P b.1 k → ℝ, IsProbDist p' → 0 ≤ shannonEntropy p' := by
        intro p' hp'
        unfold shannonEntropy
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nonneg (fun x _ => ?_)
        by_cases hx : p' x = 0
        · simp only [hx, ↓reduceIte, neg_zero, le_rfl]
        · simp only [hx, ↓reduceIte]
          have hp_pos : 0 < p' x := lt_of_le_of_ne (hp'.1 x) (Ne.symm hx)
          have hp_le1 : p' x ≤ 1 := isProbDist_le_one hp' x
          have hlog_np : log2 (p' x) ≤ 0 := by
            unfold log2
            exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp_pos.le hp_le1) log_two_pos.le
          linarith [mul_nonpos_of_nonneg_of_nonpos hp_pos.le hlog_np]
      linarith [hsl.1, hH_nn p0 hp0, hH_nn q0 hq0]
    · have hmf : maskR i = false := Bool.eq_false_iff.mpr hm
      have hact0 : activeCap k = 0 := by
        dsimp [activeCap]
        simp only [show maskR ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = false from hmf,
          Bool.false_eq_true, ↓reduceIte]
      rw [hact0, add_zero]
      unfold permTestStepSlack permTestTargetConst permTestPairCostTerm
      change logAlph k - (shannonEntropy p0 + shannonEntropy q0) / 2 ≤
        (if maskR i then _ else if k.1 % (P.lSig + 1) < P.lSig then (P.kPow : ℝ)
          else log2 (P.T_tag : ℝ)) - (shannonEntropy p0 + shannonEntropy q0) / 2 +
          (if maskR i then _ else 0)
      simp only [hmf, Bool.false_eq_true, ↓reduceIte, add_zero]
      dsimp [logAlph]
      exact le_rfl
  have hexp_Hl := expectedStepSum_entropy_left (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
    (stepAlphaInhab P b.1) pFibR pFibR hpFibR hpFibR (by norm_num)
    (permTestStepOp P b.1 maskR) hop
  have hexp_Hr := expectedStepSum_entropy_right (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
    (stepAlphaInhab P b.1) pFibR pFibR hpFibR hpFibR (by norm_num)
    (permTestStepOp P b.1 maskR) hop
  have hexp_const := expectedStepSum_const (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
    (stepAlphaInhab P b.1) pFibR pFibR hpFibR hpFibR (by norm_num)
    (permTestStepOp P b.1 maskR) hop logAlph
  have hexp_act := expectedStepSum_const (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
    (stepAlphaInhab P b.1) pFibR pFibR hpFibR hpFibR (by norm_num)
    (permTestStepOp P b.1 maskR) hop activeCap
  have havgH : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) pFibR pFibR (permTestStepOp P b.1 maskR)
      (fun _ p0 q0 _ => (shannonEntropy p0 + shannonEntropy q0) / 2) =
      shannonEntropy pFibR := by
    have h1 : (fun (k : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 k → ℝ)
          (_ : stepAlpha P b.1 k × stepAlpha P b.1 k → ℝ) =>
          (shannonEntropy p0 + shannonEntropy q0) / 2) =
        fun k p0 q0 κ => ((shannonEntropy p0 / 2) + (shannonEntropy q0 / 2)) := by
      funext k p0 q0 κ; ring
    have haddH := expectedStepSum_add (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) pFibR pFibR (permTestStepOp P b.1 maskR)
      (fun _ p0 _ _ => shannonEntropy p0) (fun _ _ q0 _ => shannonEntropy q0)
    have h2 := expectedStepSum_add (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) pFibR pFibR (permTestStepOp P b.1 maskR)
      (fun _ p0 q0 _ => (shannonEntropy p0 + shannonEntropy q0) / 2)
      (fun _ p0 q0 _ => (shannonEntropy p0 + shannonEntropy q0) / 2)
    have hsum_fn : (fun (k : Fin (b.1 * (P.lSig + 1))) (p0 q0 : stepAlpha P b.1 k → ℝ)
          (κ : stepAlpha P b.1 k × stepAlpha P b.1 k → ℝ) =>
          (shannonEntropy p0 + shannonEntropy q0) / 2 +
            (shannonEntropy p0 + shannonEntropy q0) / 2) =
        (fun _ p0 q0 _ => shannonEntropy p0 + shannonEntropy q0) := by
      funext k p0 q0 κ; ring
    rw [hsum_fn, haddH, hexp_Hl, hexp_Hr] at h2
    linarith
  have hsub := expectedStepSum_sub (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
    (stepAlphaInhab P b.1) pFibR pFibR (permTestStepOp P b.1 maskR)
    (fun k _ _ _ => logAlph k) (fun _ p0 q0 _ => (shannonEntropy p0 + shannonEntropy q0) / 2)
  have hadd := expectedStepSum_add (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
    (stepAlphaInhab P b.1) pFibR pFibR (permTestStepOp P b.1 maskR)
    (permTestStepSlack P b.1 maskR) (fun k _ _ _ => activeCap k)
  have hmono := expectedStepSum_mono (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
    (stepAlphaInhab P b.1) pFibR pFibR hpFibR hpFibR (by norm_num)
    (permTestStepOp P b.1 maskR) hop
    (fun k p0 q0 _ => logAlph k - (shannonEntropy p0 + shannonEntropy q0) / 2)
    (fun k p0 q0 κ => permTestStepSlack P b.1 maskR k p0 q0 κ + activeCap k)
    hpt
  rw [hsum_log] at hexp_const
  rw [hsum_act] at hexp_act
  linarith

private lemma eq63_buf_pt_aux (P : CompilerParams) (b : ℕ+)
    (joint : Word P.M0 b.1 × Word P.N_buf b.1 → ℝ) (px : Word P.M0 b.1 → ℝ)
    (pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ)
    (hjoint : IsProbDist joint) (hpx_eq : px = margLeft joint)
    (hpbuf_eq : ∀ x i y, pbuf x i y =
      ∑ v : Word P.N_buf b.1, if v i = y then condProb joint x v else 0)
    (x : Word P.M0 b.1) (i : Fin b.1) (hx : px x ≠ 0) :
    log2 (P.N_buf : ℝ) - shannonEntropy (pbuf x i) ≤
      4 * permTestJp P (pbuf x i) + log2 (P.N_buf : ℝ) * permTestTheta P (pbuf x i) := by
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hlogN_nn : 0 ≤ log2 (P.N_buf : ℝ) := log2_nonneg (by exact_mod_cast hN_pos)
  have hx' : margLeft joint x ≠ 0 := by rw [← hpx_eq]; exact hx
  have hpbuf_eq_i : pbuf x i = fun y =>
      ∑ v : Word P.N_buf b.1, if v i = y then condProb joint x v else 0 :=
    funext (hpbuf_eq x i)
  have hpbuf_i : IsProbDist (pbuf x i) := by
    rw [hpbuf_eq_i]
    exact marginal_isProbDist (condProb_isProbDist hjoint hx') i
  have hH_nn : 0 ≤ shannonEntropy (pbuf x i) := by
    unfold shannonEntropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg (fun y _ => ?_)
    by_cases hy : pbuf x i y = 0
    · simp only [hy, ↓reduceIte, neg_zero, le_rfl]
    · simp only [hy, ↓reduceIte]
      have hy_pos : 0 < pbuf x i y := lt_of_le_of_ne (hpbuf_i.1 y) (Ne.symm hy)
      have hy_le1 : pbuf x i y ≤ 1 := isProbDist_le_one hpbuf_i y
      have hlog_np : log2 (pbuf x i y) ≤ 0 := by
        unfold log2
        exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hy_pos.le hy_le1) log_two_pos.le
      linarith [mul_nonpos_of_nonneg_of_nonpos hy_pos.le hlog_np]
  unfold permTestJp permTestCb permTestLp permTestTheta
  by_cases hth : bufBayesLoss P (pbuf x i) ≤ (P.h : ℝ)
  · simp only [hth, ↓reduceIte]
    linarith
  · simp only [hth, ↓reduceIte]
    exact le_of_eq (by ring)

private lemma eq63_theta_tri_aux (P : CompilerParams) (b : ℕ+)
    (px : Word P.M0 b.1 → ℝ) (pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ)
    (eRF : Word P.M0 b.1 ≃
      (Fin b.1 → Fin 4 → Fin P.q) × (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k))
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (hpx_prob : IsProbDist px) (hpRaw_prob : IsProbDist pRaw)
    (hpFib_prob : ∀ R, IsProbDist (pFib R))
    (hpRaw_eq : ∀ R, pRaw R = ∑ y, px (eRF.symm (R, y)))
    (hpFib_eq : ∀ R y, pRaw R ≠ 0 → pFib R y = px (eRF.symm (R, y)) / pRaw R) :
    ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestTheta P (pbuf x i) ≤
      (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0)) +
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
        ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
            (if S_mask R i then (1 : ℝ) else 0)| := by
  have hL : (∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestTheta P (pbuf x i)) =
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
        ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * permTestTheta P (pbuf (eRF.symm (R, y)) i) := by
    rw [← Equiv.sum_comp eRF.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    have hterm : ∀ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        px (eRF.symm (R, y)) = pRaw R * pFib R y := fun y => by
      by_cases hR : pRaw R = 0
      · have h0 : px (eRF.symm (R, y)) = 0 := by
          have hsum : ∑ y', px (eRF.symm (R, y')) = pRaw R := (hpRaw_eq R).symm
          rw [hR] at hsum
          exact le_antisymm (le_trans (Finset.single_le_sum
            (fun y' _ => hpx_prob.1 (eRF.symm (R, y'))) (Finset.mem_univ y)) hsum.le)
            (hpx_prob.1 _)
        rw [h0, hR, zero_mul]
      · rw [hpFib_eq R y hR, mul_div_cancel₀ _ hR]
    simp_rw [hterm, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hL]
  have hpt : ∀ R : Fin b.1 → Fin 4 → Fin P.q, ∀ i : Fin b.1,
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

private lemma eq63_buf_bound_aux (P : CompilerParams) (b : ℕ+)
    (joint : Word P.M0 b.1 × Word P.N_buf b.1 → ℝ)
    (px : Word P.M0 b.1 → ℝ)
    (pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ)
    (eRF : Word P.M0 b.1 ≃
      (Fin b.1 → Fin 4 → Fin P.q) × (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k))
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (hjoint : IsProbDist joint) (hpx_prob : IsProbDist px) (hpx_eq : px = margLeft joint)
    (hpRaw_prob : IsProbDist pRaw) (hpFib_prob : ∀ R, IsProbDist (pFib R))
    (hpbuf_eq : ∀ x i y, pbuf x i y =
      ∑ v : Word P.N_buf b.1, if v i = y then condProb joint x v else 0)
    (hpRaw_eq : ∀ R, pRaw R = ∑ y, px (eRF.symm (R, y)))
    (hpFib_eq : ∀ R y, pRaw R ≠ 0 → pFib R y = px (eRF.symm (R, y)) / pRaw R) :
    (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
      ∑ x : Word P.M0 b.1, px x * shannonEntropy (condProb joint x) ≤
    (∑ x : Word P.M0 b.1, px x * ((∑ i : Fin b.1, shannonEntropy (pbuf x i)) -
      shannonEntropy (condProb joint x))) +
    4 * (∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestJp P (pbuf x i)) +
    log2 (P.N_buf : ℝ) * (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
      ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0)) +
    log2 (P.N_buf : ℝ) * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
      ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
          (if S_mask R i then (1 : ℝ) else 0)| := by
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hlogN_nn : 0 ≤ log2 (P.N_buf : ℝ) := log2_nonneg (by exact_mod_cast hN_pos)
  have hbuf_pt := fun x i hx => eq63_buf_pt_aux P b joint px pbuf hjoint hpx_eq hpbuf_eq x i hx
  have htheta_tri := eq63_theta_tri_aux P b px pbuf eRF pRaw pFib S_mask hpx_prob hpRaw_prob
    hpFib_prob hpRaw_eq hpFib_eq
  have hconst : (b.1 : ℝ) * log2 (P.N_buf : ℝ) =
      ∑ x : Word P.M0 b.1, px x * ∑ _i : Fin b.1, log2 (P.N_buf : ℝ) := by
    simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hpx_prob.2,
      one_mul]
  have hlhs : (b.1 : ℝ) * log2 (P.N_buf : ℝ) -
      ∑ x : Word P.M0 b.1, px x * shannonEntropy (condProb joint x) =
      (∑ x : Word P.M0 b.1, px x * ((∑ i : Fin b.1, shannonEntropy (pbuf x i)) -
        shannonEntropy (condProb joint x))) +
      ∑ x : Word P.M0 b.1, px x *
        ∑ i : Fin b.1, (log2 (P.N_buf : ℝ) - shannonEntropy (pbuf x i)) := by
    rw [hconst]
    simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  have hsum_buf : ∑ x : Word P.M0 b.1, px x *
      ∑ i : Fin b.1, (log2 (P.N_buf : ℝ) - shannonEntropy (pbuf x i)) ≤
      4 * (∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestJp P (pbuf x i)) +
      log2 (P.N_buf : ℝ) *
        ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestTheta P (pbuf x i) := by
    calc
      ∑ x : Word P.M0 b.1, px x *
          ∑ i : Fin b.1, (log2 (P.N_buf : ℝ) - shannonEntropy (pbuf x i))
          ≤ ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1,
              (4 * permTestJp P (pbuf x i) + log2 (P.N_buf : ℝ) *
                  permTestTheta P (pbuf x i)) := by
            refine Finset.sum_le_sum (fun x _ => ?_)
            by_cases hx : px x = 0
            · rw [hx, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hbuf_pt x i hx))
                (hpx_prob.1 x)
      _ = 4 * (∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestJp P (pbuf x i)) +
            log2 (P.N_buf : ℝ) *
              ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestTheta P (pbuf x i) := by
            have hpt_x : ∀ x : Word P.M0 b.1,
                px x * ∑ i : Fin b.1, (4 * permTestJp P (pbuf x i) +
                  log2 (P.N_buf : ℝ) * permTestTheta P (pbuf x i)) =
                4 * (px x * ∑ i : Fin b.1, permTestJp P (pbuf x i)) +
                log2 (P.N_buf : ℝ) * (px x * ∑ i : Fin b.1, permTestTheta P (pbuf x i)) := by
              intro x
              rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]
              ring
            rw [Finset.sum_congr rfl (fun x _ => hpt_x x), Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
  have hmul_tri := mul_le_mul_of_nonneg_left htheta_tri hlogN_nn
  rw [mul_add] at hmul_tri
  linarith

private lemma eq63_active_mass_arith
    {bReal D1 rt u s kPow lSig logT logN logM0 hPx hCond hRawDeficit hSlack
      gammaCorr gammaBuf diffSum actSum : ℝ}
    (hb_pos : 0 < bReal) (hD1_pos : 0 < D1) (hlogN_nn : 0 ≤ logN) (hsu1 : s ≤ u)
    (hdiff_nn : 0 ≤ diffSum) (hS_nn : 0 ≤ actSum)
    (hgc_nn : 0 ≤ gammaCorr) (hgb_nn : 0 ≤ gammaBuf)
    (hraw_nn : 0 ≤ hRawDeficit) (hslack_nn : 0 ≤ hSlack)
    (hlogN_le_D1 : logN ≤ D1) (hsum_le_D1 : lSig * kPow + logT + logN ≤ D1)
    (heq62_main : gammaCorr + gammaBuf + hRawDeficit + (hSlack + (1 / 4 : ℝ) * diffSum) ≤
      bReal * s)
    (hmain_def : bReal * logM0 - hPx ≤
      hRawDeficit + hSlack + (lSig * kPow + logT) * actSum)
    (hbuf_def : bReal * logN - hCond ≤
      gammaCorr + 4 * gammaBuf + logN * actSum + logN * diffSum)
    (htot_eq : bReal * rt + bReal * s = (bReal * logM0 - hPx) + (bReal * logN - hCond)) :
    bReal * (rt - (5 + 4 * D1) * u) / D1 ≤ actSum := by
  have hdiff_le4 : diffSum ≤ 4 * (bReal * s) := by
    have h1 : (1 / 4 : ℝ) * diffSum ≤ bReal * s := by linarith
    linarith
  have hcomb_1 : hRawDeficit + hSlack + gammaCorr + 4 * gammaBuf ≤ 4 * (bReal * s) := by
    have hgb_le : gammaBuf ≤ bReal * s := by linarith
    linarith
  have hdiff_bound_D1 : logN * diffSum ≤ D1 * (4 * (bReal * s)) := by
    calc
      logN * diffSum ≤ logN * (4 * (bReal * s)) :=
        mul_le_mul_of_nonneg_left hdiff_le4 hlogN_nn
      _ ≤ D1 * (4 * (bReal * s)) :=
        mul_le_mul_of_nonneg_right hlogN_le_D1 (by linarith)
  have hD1_sum_coeff : (lSig * kPow + logT + logN) * actSum ≤ D1 * actSum :=
    mul_le_mul_of_nonneg_right hsum_le_D1 hS_nn
  have hbs_le : bReal * s ≤ bReal * u :=
    mul_le_mul_of_nonneg_left hsu1 hb_pos.le
  have hD1_bs : D1 * (bReal * s) ≤ D1 * (bReal * u) :=
    mul_le_mul_of_nonneg_left hbs_le hD1_pos.le
  have hD1_sum_split : (lSig * kPow + logT) * actSum + logN * actSum ≤ D1 * actSum := by
    rw [← add_mul]; exact hD1_sum_coeff
  have hgoal_rew : bReal * (rt - (5 + 4 * D1) * u) =
      bReal * rt - 5 * (bReal * u) - 4 * (D1 * (bReal * u)) := by ring
  have hdiff_rew : D1 * (4 * (bReal * s)) = 4 * (D1 * (bReal * s)) := by ring
  have hfinal_mul : bReal * (rt - (5 + 4 * D1) * u) ≤ D1 * actSum := by
    rw [hgoal_rew]
    linarith
  rw [div_le_iff₀ hD1_pos]
  linarith [mul_comm D1 actSum]

private lemma eq63_main_deficit_aux (P : CompilerParams) (b : ℕ+)
    (px : Word P.M0 b.1 → ℝ)
    (eRF : Word P.M0 b.1 ≃
      (Fin b.1 → Fin 4 → Fin P.q) × (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k))
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (hpx_prob : IsProbDist px) (hpRaw_prob : IsProbDist pRaw)
    (hpFib_prob : ∀ R, IsProbDist (pFib R))
    (hpRaw_eq : ∀ R, pRaw R = margLeft (fun Ry => px (eRF.symm Ry)) R)
    (hpFib_eq : ∀ R y, pRaw R ≠ 0 →
      pFib R y = condProb (fun Ry => px (eRF.symm Ry)) R y) :
    (b.1 : ℝ) * log2 (P.M0 : ℝ) - shannonEntropy px ≤
      ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) +
      (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
          (permTestStepSlack P b.1 (S_mask R))) +
      ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
        ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
          ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
  have hpx_rf : IsProbDist (fun Ry : (Fin b.1 → Fin 4 → Fin P.q) ×
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) => px (eRF.symm Ry)) :=
    ⟨fun _ => hpx_prob.1 _, (Fintype.sum_equiv eRF.symm _ _ (fun _ => rfl)).trans hpx_prob.2⟩
  have hH_px : shannonEntropy px =
      shannonEntropy pRaw + ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * shannonEntropy (pFib R) := by
    have h1 : shannonEntropy (fun Ry => px (eRF.symm Ry)) = shannonEntropy px :=
      shannonEntropy_equiv_invariant eRF.symm px
    have hmarg : margLeft (fun Ry => px (eRF.symm Ry)) = pRaw := funext (fun R => (hpRaw_eq R).symm)
    rw [← h1, entropy_chain_rule hpx_rf, hmarg]
    congr 1
    refine Finset.sum_congr rfl (fun R _ => ?_)
    by_cases hR : pRaw R = 0
    · simp only [hR, zero_mul]
    · have hfn : condProb (fun Ry => px (eRF.symm Ry)) R = pFib R :=
        funext (fun y => (hpFib_eq R y hR).symm)
      rw [hfn]
  have hlogM0 : log2 (P.M0 : ℝ) = 4 * (P.kPow : ℝ) +
      ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) := by
    have hM0_nat : P.M0 = 2 ^ ((4 + P.lSig) * P.kPow) * P.T_tag := by
      unfold CompilerParams.M0 CompilerParams.q
      rw [← pow_mul, mul_comm P.kPow]
    have h1 : (P.M0 : ℝ) = ((2 ^ ((4 + P.lSig) * P.kPow) : ℕ) : ℝ) * (P.T_tag : ℝ) := by
      rw [hM0_nat, Nat.cast_mul]
    rw [h1, log2_mul_pos (by positivity) (Nat.cast_pos.mpr P.T_tag_pos), log2_two_pow]
    push_cast; ring
  have hfib_deficit : ∀ R : Fin b.1 → Fin 4 → Fin P.q,
      (b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) - shannonEntropy (pFib R) ≤
      expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R)) +
      ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
        ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) :=
    fun R => eq63_fib_deficit_aux P b (S_mask R) (pFib R) (hpFib_prob R)
  rw [hH_px, hlogM0, mul_add]
  have hfib_sum : ∑ R : Fin b.1 → Fin 4 → Fin P.q,
      pRaw R * ((b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) -
        shannonEntropy (pFib R)) ≤
      (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
          (permTestStepSlack P b.1 (S_mask R))) +
      ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
        ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
          ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
    calc
      ∑ R : Fin b.1 → Fin 4 → Fin P.q,
          pRaw R * ((b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) -
            shannonEntropy (pFib R))
          ≤ ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
              (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
                (permTestStepSlack P b.1 (S_mask R)) +
              ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) *
                ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left (hfib_deficit R)
              (hpRaw_prob.1 R))
      _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun R _ => by ring)
  have hconst_R : ∑ R : Fin b.1 → Fin 4 → Fin P.q,
      pRaw R * ((b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ))) =
      (b.1 : ℝ) * ((P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ)) := by
    rw [← Finset.sum_mul, hpRaw_prob.2, one_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hconst_R] at hfib_sum
  have hmul4 : (b.1 : ℝ) * (4 * (P.kPow : ℝ)) = (b.1 : ℝ) * 4 * (P.kPow : ℝ) := by ring
  linarith

private lemma eq63_active_mass_core (P : CompilerParams) (b : ℕ+) {X_num : ℕ}
    (hX_eq : X_num = P.M0 * P.N_buf) (rt s u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) (hsu : s ≤ u ^ 2)
    (μ : Word X_num b.1 → ℝ) (hμ : IsProbDist μ)
    (eMB : Word X_num b.1 ≃ Word P.M0 b.1 × Word P.N_buf b.1)
    (px : Word P.M0 b.1 → ℝ)
    (pbuf : Word P.M0 b.1 → Fin b.1 → Fin P.N_buf → ℝ)
    (eRF : Word P.M0 b.1 ≃
      (Fin b.1 → Fin 4 → Fin P.q) × (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k))
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    (hpx_eq : px = margLeft (fun xy => μ (eMB.symm xy)))
    (hpbuf_eq : ∀ x i y, pbuf x i y =
      ∑ v : Word P.N_buf b.1, if v i = y then condProb (fun xy => μ (eMB.symm xy)) x v else 0)
    (hpRaw_eq : ∀ R, pRaw R = margLeft (fun Ry => px (eRF.symm Ry)) R)
    (hpFib_eq : ∀ R y, pRaw R ≠ 0 →
      pFib R y = condProb (fun Ry => px (eRF.symm Ry)) R y)
    (hpFib_zero : ∀ R y, pRaw R = 0 →
      pFib R y = if y = stepAlphaInhab P b.1 then 1 else 0)
    (hs_eq : (b.1 : ℝ) * rt + (b.1 : ℝ) * s = (b.1 : ℝ) * log2 (X_num : ℝ) - shannonEntropy μ)
    (hgc_nn : 0 ≤ ∑ x : Word P.M0 b.1, px x *
      ((∑ i : Fin b.1, shannonEntropy (pbuf x i)) -
        shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x)))
    (hgb_nn : 0 ≤ ∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestJp P (pbuf x i))
    (hraw_nn : 0 ≤ (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw)
    (hslack_nn : 0 ≤ ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
      expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R)))
    (heq62_main : (∑ x : Word P.M0 b.1, px x *
        ((∑ i : Fin b.1, shannonEntropy (pbuf x i)) -
          shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x))) +
      (∑ x : Word P.M0 b.1, px x * ∑ i : Fin b.1, permTestJp P (pbuf x i)) +
      ((b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw) +
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
          (permTestStepSlack P b.1 (S_mask R)) +
        (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
          pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
            (if S_mask R i then (1 : ℝ) else 0)|) ≤ (b.1 : ℝ) * s) :
    (b.1 : ℝ) * (rt - (5 + 4 * (permTestD1 P : ℝ)) * u) / (permTestD1 P : ℝ) ≤
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
  have hq_pos : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  have hN_pos : 0 < P.N_buf := P.N_buf_bounds.1
  have hM0_pos : 0 < P.M0 := by
    unfold CompilerParams.M0; exact Nat.mul_pos (pow_pos hq_pos _) P.T_tag_pos
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hu_sq : u ^ 2 ≤ u := calc
    u ^ 2 = u * u := sq u
    _ ≤ 1 * u := mul_le_mul_of_nonneg_right hu1 hu0.le
    _ = u := one_mul u
  have hsu1 : s ≤ u := le_trans hsu hu_sq
  have hjoint : IsProbDist (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 => μ (eMB.symm xy)) :=
    ⟨fun _ => hμ.1 _, (Fintype.sum_equiv eMB.symm _ _ (fun _ => rfl)).trans hμ.2⟩
  have hpx_prob : IsProbDist px := by rw [hpx_eq]; exact margLeft_isProbDist hjoint
  have hpx_rf : IsProbDist (fun Ry : (Fin b.1 → Fin 4 → Fin P.q) ×
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) => px (eRF.symm Ry)) :=
    ⟨fun _ => hpx_prob.1 _, (Fintype.sum_equiv eRF.symm _ _ (fun _ => rfl)).trans hpx_prob.2⟩
  have hpRaw_prob : IsProbDist pRaw := by
    have hm : pRaw = margLeft (fun Ry => px (eRF.symm Ry)) := funext hpRaw_eq
    rw [hm]; exact margLeft_isProbDist hpx_rf
  have hpFib_prob : ∀ R, IsProbDist (pFib R) := fun R => by
    by_cases hR : pRaw R = 0
    · have hsub : pFib R = fun y => if y = stepAlphaInhab P b.1 then 1 else 0 :=
        funext (fun y => hpFib_zero R y hR)
      rw [hsub]; exact isProbDist_dirac_step _
    · have hsub : pFib R = condProb (fun Ry => px (eRF.symm Ry)) R :=
        funext (fun y => hpFib_eq R y hR)
      rw [hsub]
      have hR' : margLeft (fun Ry => px (eRF.symm Ry)) R ≠ 0 := by
        rw [← hpRaw_eq R]; exact hR
      exact condProb_isProbDist hpx_rf hR'
  have hD1_bnd := compilerParams_D1_bounds P
  have hH_μ : shannonEntropy μ =
      shannonEntropy px + ∑ x : Word P.M0 b.1,
        px x * shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x) := by
    have h1 : shannonEntropy (fun xy : Word P.M0 b.1 × Word P.N_buf b.1 => μ (eMB.symm xy)) =
        shannonEntropy μ := shannonEntropy_equiv_invariant eMB.symm μ
    rw [← h1, entropy_chain_rule hjoint, ← hpx_eq]
  have hmain_def := eq63_main_deficit_aux P b px eRF pRaw pFib S_mask hpx_prob hpRaw_prob
    hpFib_prob hpRaw_eq hpFib_eq
  have hlogN_nn : 0 ≤ log2 (P.N_buf : ℝ) := log2_nonneg (by exact_mod_cast hN_pos)
  have hbuf_def := eq63_buf_bound_aux P b (fun xy => μ (eMB.symm xy)) px pbuf eRF pRaw pFib S_mask
    hjoint hpx_prob hpx_eq hpRaw_prob hpFib_prob hpbuf_eq hpRaw_eq
    (fun R y hR => by
      rw [hpFib_eq R y hR]; unfold condProb; rw [← hpRaw_eq R]; simp only [hR, ↓reduceIte])
  let diffSum : ℝ := ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
      ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
          (if S_mask R i then (1 : ℝ) else 0)|
  have hdiff_nn : 0 ≤ diffSum :=
    Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R)
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun y _ =>
        mul_nonneg ((hpFib_prob R).1 y) (abs_nonneg _)))))
  have hsplit_main : ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
      (expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R)) +
      (1 / 4 : ℝ) * ∑ i : Fin b.1, ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * |permTestTheta P (pbuf (eRF.symm (R, y)) i) -
          (if S_mask R i then (1 : ℝ) else 0)|) =
      (∑ R, pRaw R * expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R))) +
      (1 / 4 : ℝ) * diffSum := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun R _ => by ring)
  rw [hsplit_main] at heq62_main
  have hS_nn : 0 ≤ ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
      ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) :=
    Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw_prob.1 R)
      (Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)))
  have hlogMN : log2 (X_num : ℝ) = log2 (P.M0 : ℝ) + log2 (P.N_buf : ℝ) := by
    rw [hX_eq, Nat.cast_mul]
    exact log2_mul_pos (Nat.cast_pos.mpr hM0_pos) (Nat.cast_pos.mpr hN_pos)
  have htot_eq : (b.1 : ℝ) * rt + (b.1 : ℝ) * s =
      ((b.1 : ℝ) * log2 (P.M0 : ℝ) - shannonEntropy px) +
      ((b.1 : ℝ) * log2 (P.N_buf : ℝ) -
        ∑ x : Word P.M0 b.1, px x * shannonEntropy (condProb (fun xy => μ (eMB.symm xy)) x)) := by
    rw [hs_eq, hlogMN, hH_μ]; ring
  have hD1_posR : 0 < (permTestD1 P : ℝ) := by exact_mod_cast hD1_bnd.1
  exact eq63_active_mass_arith hb_pos hD1_posR hlogN_nn hsu1 hdiff_nn hS_nn hgc_nn hgb_nn
    hraw_nn hslack_nn hD1_bnd.2.2.1 hD1_bnd.2.2.2.1 heq62_main hmain_def hbuf_def htot_eq

lemma eq63_active_mass_bound (T : PermTest) {D r0 rt : ℚ}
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
    let pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ := margLeft (fun Ry => px (eRF.symm Ry))
    let pFib : (Fin b.1 → Fin 4 → Fin P.q) →
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ := fun R y =>
      if pRaw R = 0 then (if y = stepAlphaInhab P b.1 then 1 else 0)
      else condProb (fun Ry => px (eRF.symm Ry)) R y
    let S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool := fun R i =>
      decide (1 / 2 ≤ ∑ y : ∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k,
        pFib R y * permTestTheta P (pbuf (eRF.symm (R, y)) i))
    let D1 : ℝ := (permTestD1 P : ℝ)
    0 ≤ s ∧
    (b.1 : ℝ) * ((rt : ℝ) - (5 + 4 * D1) * u) / D1 ≤
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
  intro P eMB px pbuf eRF pRaw pFib S_mask D1
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  let K_bound : ℝ := (2 : ℝ) ^ ((b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s)
  have hK_pos : 0 < K_bound := Real.rpow_pos_of_pos (by norm_num) _
  have hlogK : log2 K_bound = (b.1 : ℝ) * (rt : ℝ) + (b.1 : ℝ) * s := by
    unfold log2 K_bound
    rw [Real.log_rpow (by norm_num)]
    field_simp [log_two_pos.ne']
  have heq62 := permTest_eq_6_2 T hD0 hD1 hr0 hrt1 hrt2 b (ι := Unit) (fun _ => (1 : ℝ))
    ⟨fun _ => zero_le_one, by simp⟩ (fun _ => μ) (fun _ => hμ) (fun _ => l) (fun _ => hl)
    (D_lim := (D : ℝ)) (K_bound := K_bound) hK_pos
    (by rw [Finset.univ_unique, Finset.sum_singleton, one_mul]; exact hcost)
    (by rw [Finset.univ_unique, Finset.sum_singleton, one_mul, hlogK]; exact hs_eq.symm.le)
  dsimp only at heq62
  have hs_tot_eq : log2 K_bound - (b.1 : ℝ) * (rt : ℝ) +
      (b.1 : ℝ) * (P.denom : ℝ) * ((D : ℝ) - (D : ℝ)) = (b.1 : ℝ) * s := by
    rw [hlogK]; ring
  rw [hs_tot_eq] at heq62
  have hs_nn : 0 ≤ s := nonneg_of_mul_nonneg_right heq62.1 hb_pos
  have hX_eq : (permTestToLossTable T D r0 rt).X = P.M0 * P.N_buf := by
    rw [permTestToLossTable_X]; rfl
  have heq62_main := heq62.2.2.2.2
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at heq62_main
  have hgc_gb := heq62.2.1 Unit.unit
  refine ⟨hs_nn, eq63_active_mass_core P b hX_eq (rt : ℝ) s u hu0 hu1 hsu μ hμ eMB px pbuf
    eRF pRaw pFib S_mask rfl (fun _ _ _ => rfl) (fun _ => rfl)
    (fun R y hR => by dsimp only [pFib]; simp only [hR, ↓reduceIte])
    (fun R y hR => by dsimp only [pFib]; simp only [hR, ↓reduceIte]) hs_eq
    hgc_gb.1 hgc_gb.2 (heq62.2.2.1 Unit.unit)
    (Finset.sum_nonneg (fun R _ => mul_nonneg
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hμ.1 _)))
      (heq62.2.2.2.1 Unit.unit R)))
    heq62_main⟩

noncomputable def rawSlotFlatEquiv (q b : ℕ) :
    (Fin b → Fin 4 → Fin q) ≃ (Fin (b * 4) → Fin q) where
  toFun R k := R ⟨k.1 / 4, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
    ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
  invFun v i s := v ⟨i.1 * 4 + s.1, by
    calc
      i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
      _ = (i.1 + 1) * 4 := by ring
      _ ≤ b * 4 := Nat.mul_le_mul_right _ i.2⟩
  left_inv R := by
    funext i s
    have hdiv : (i.1 * 4 + s.1) / 4 = i.1 := by
      rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
        Nat.div_eq_of_lt s.2, zero_add]
    have hmod : (i.1 * 4 + s.1) % 4 = s.1 := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
    have h1 : ∀ {m : ℕ} (hm : m = i.1) (hm2 : m < b), (⟨m, hm2⟩ : Fin b) = i :=
      fun hm _ => Fin.ext hm
    have h2 : ∀ {m : ℕ} (hm : m = s.1) (hm2 : m < 4), (⟨m, hm2⟩ : Fin 4) = s :=
      fun hm _ => Fin.ext hm
    exact congrArg₂ R (h1 hdiv _) (h2 hmod _)
  right_inv v := by
    funext k
    have hk : k.1 / 4 * 4 + k.1 % 4 = k.1 := by
      have := Nat.div_add_mod k.1 4; omega
    have hfin : ∀ {m : ℕ} (hm : m = k.1) (hm2 : m < b * 4), (⟨m, hm2⟩ : Fin (b * 4)) = k :=
      fun hm _ => Fin.ext hm
    exact congrArg v (hfin hk _)

lemma oneRole_raw_coupling_bound (P : CompilerParams) (b : ℕ+)
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ) (hpRaw : IsProbDist pRaw) :
    let eFlat := rawSlotFlatEquiv P.q b.1
    let pFlat : (Fin (b.1 * 4) → Fin P.q) → ℝ := fun v => pRaw (eFlat.symm v)
    let uFlat : (Fin (b.1 * 4) → Fin P.q) → ℝ := fun _ =>
      1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)
    let γFlat := buildStepCoupling (b.1 * 4) (fun _ => Fin P.q)
      (fun _ => ⟨0, lt_of_lt_of_le (by norm_num) P.q_ge_32⟩) pFlat uFlat
      (maxStepOp (fun _ : Fin (b.1 * 4) => Fin P.q))
    let γRaw : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q) → ℝ := fun RR' =>
      γFlat (eFlat RR'.1, eFlat RR'.2)
    IsProbDist γRaw ∧
    margLeft γRaw = pRaw ∧
    (∀ R' : Fin b.1 → Fin 4 → Fin P.q,
      margRight γRaw R' = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ)) ∧
    ∑ RR' : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q),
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
  let heProd : ((Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q)) ≃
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
  have hmr : ∀ R' : Fin b.1 → Fin 4 → Fin P.q,
      margRight γRaw R' = 1 / ((P.q ^ (b.1 * 4) : ℕ) : ℝ) := by
    intro R'
    unfold margRight
    have hsum : ∑ R, γRaw (R, R') = ∑ v, γFlat (v, eFlat R') :=
      Fintype.sum_equiv eFlat _ _ (fun _ => rfl)
    rw [hsum]
    have h1 := congrFun hγFlat.2.2.1 (eFlat R')
    exact h1
  refine ⟨hγRaw_prob, hml, hmr, ?_⟩
  have hslot_le : ∀ R R' : Fin b.1 → Fin 4 → Fin P.q,
      (∑ i : Fin b.1, (if R i ≠ R' i then (1 : ℝ) else 0)) ≤
      ∑ k : Fin (b.1 * 4), (if eFlat R k ≠ eFlat R' k then (1 : ℝ) else 0) := by
    intro R R'
    have hsub : ∀ i : Fin b.1, (if R i ≠ R' i then (1 : ℝ) else 0) ≤
        ∑ s : Fin 4, (if R i s ≠ R' i s then (1 : ℝ) else 0) := by
      intro i
      by_cases hi : R i = R' i
      · have h0 : (if R i ≠ R' i then (1 : ℝ) else 0) = 0 := by simp [hi]
        rw [h0]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      · have hex : ∃ s : Fin 4, R i s ≠ R' i s := by
          by_contra hall
          exact hi (funext (fun s => by by_contra hne; exact hall ⟨s, hne⟩))
        obtain ⟨s0, hs0⟩ := hex
        have h1 : (if R i ≠ R' i then (1 : ℝ) else 0) = 1 := by simp [hi]
        rw [h1]
        have hite_nn : ∀ s : Fin 4, (0 : ℝ) ≤ (if R i s ≠ R' i s then 1 else 0) :=
          fun s => by split_ifs <;> norm_num
        calc
          (1 : ℝ) = if R i s0 ≠ R' i s0 then (1 : ℝ) else 0 := by simp [hs0]
          _ ≤ ∑ s : Fin 4, (if R i s ≠ R' i s then (1 : ℝ) else 0) :=
            Finset.single_le_sum (fun s _ => hite_nn s) (Finset.mem_univ s0)
    have hsum4 : (∑ k : Fin (b.1 * 4), (if eFlat R k ≠ eFlat R' k then (1 : ℝ) else 0)) =
        ∑ i : Fin b.1, ∑ s : Fin 4, (if R i s ≠ R' i s then (1 : ℝ) else 0) := by
      let e4 : Fin b.1 × Fin 4 ≃ Fin (b.1 * 4) :=
        { toFun := fun ⟨i, s⟩ => ⟨i.1 * 4 + s.1, by
            calc
              i.1 * 4 + s.1 < i.1 * 4 + 4 := Nat.add_lt_add_left s.2 _
              _ = (i.1 + 1) * 4 := by ring
              _ ≤ b.1 * 4 := Nat.mul_le_mul_right _ i.2⟩
          invFun := fun k => (⟨k.1 / 4,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩,
            ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩)
          left_inv := fun ⟨i, s⟩ => by
            have hdiv : (i.1 * 4 + s.1) / 4 = i.1 := by
              rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
                Nat.div_eq_of_lt s.2, zero_add]
            have hmod : (i.1 * 4 + s.1) % 4 = s.1 := by
              rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
            exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
          right_inv := fun k => by
            have hk : k.1 / 4 * 4 + k.1 % 4 = k.1 := by
              have := Nat.div_add_mod k.1 4; omega
            exact Fin.ext hk }
      rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun s _ => ?_))
      have hk1 : eFlat R (e4 (i, s)) = R i s := by
        have hdiv : (i.1 * 4 + s.1) / 4 = i.1 := by
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
            Nat.div_eq_of_lt s.2, zero_add]
        have hmod : (i.1 * 4 + s.1) % 4 = s.1 := by
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        have h1 : ∀ {m : ℕ} (hm : m = i.1) (hm2 : m < b.1), (⟨m, hm2⟩ : Fin b.1) = i :=
          fun hm _ => Fin.ext hm
        have h2 : ∀ {m : ℕ} (hm : m = s.1) (hm2 : m < 4), (⟨m, hm2⟩ : Fin 4) = s :=
          fun hm _ => Fin.ext hm
        exact congrArg₂ R (h1 hdiv _) (h2 hmod _)
      have hk2 : eFlat R' (e4 (i, s)) = R' i s := by
        have hdiv : (i.1 * 4 + s.1) / 4 = i.1 := by
          rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < 4),
            Nat.div_eq_of_lt s.2, zero_add]
        have hmod : (i.1 * 4 + s.1) % 4 = s.1 := by
          rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.2]
        have h1 : ∀ {m : ℕ} (hm : m = i.1) (hm2 : m < b.1), (⟨m, hm2⟩ : Fin b.1) = i :=
          fun hm _ => Fin.ext hm
        have h2 : ∀ {m : ℕ} (hm : m = s.1) (hm2 : m < 4), (⟨m, hm2⟩ : Fin 4) = s :=
          fun hm _ => Fin.ext hm
        exact congrArg₂ R' (h1 hdiv _) (h2 hmod _)
      rw [hk1, hk2]
    rw [hsum4]
    exact Finset.sum_le_sum (fun i _ => hsub i)
  have hsum_le_flat : (∑ RR' : (Fin b.1 → Fin 4 → Fin P.q) × (Fin b.1 → Fin 4 → Fin P.q),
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
    refine expectedStepSum_congr (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat uFlat hpFlat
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
    ⟨fun _ => by positivity, by dsimp [u_marg]; simp [(Nat.cast_pos.mpr hq_pos).ne']⟩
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
      have hL1 := expectedStepSum_stepCondAt_single (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
        pFlat uFlat hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        k (fun _ p0 => tvDist p0 (u_marg k))
      have hL2 := expectedStepSum_stepCondAt_single (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
        pFlat uFlat hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        k (fun _ p0 => klDiv p0 (u_marg k))
      rw [← hL1]
      have hcs := finset_cauchy_schwarz Finset.univ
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
        rw [Finset.sum_congr rfl (fun xy _ => Real.sq_sqrt (hγFlat.1.1 xy))]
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
              dsimp [stepKL]
              rw [Finset.sum_congr rfl (fun xy _ => mul_left_comm _ _ _), ← Finset.mul_sum, ← hL2]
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
      exact (expectedStepSum_stepCondAt_single (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
        pFlat uFlat hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        k (fun _ p0 => tvDist p0 (u_marg k))).trans rfl
    rw [hsum_tv_eq]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hsqrt := Real.sqrt_le_sqrt (h_step_sq k)
    have hTV_nn : 0 ≤ stepTV k := by
      have hLk := expectedStepSum_stepCondAt_single (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
        pFlat uFlat hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        k (fun _ p0 => tvDist p0 (u_marg k))
      dsimp [stepTV]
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
      rw [hswap]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp [stepKL]
      exact (expectedStepSum_stepCondAt_single (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
        pFlat uFlat hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        k (fun _ p0 => klDiv p0 (u_marg k))).symm
    have hkl_val : klDiv pFlat uFlat = (b.1 : ℝ) * 4 * (P.kPow : ℝ) - shannonEntropy pRaw := by
      have hH_inv : shannonEntropy pFlat = shannonEntropy pRaw :=
        shannonEntropy_equiv_invariant eFlat.symm pRaw
      unfold klDiv uFlat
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
        rw [neg_neg]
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
      have hLk := expectedStepSum_stepCondAt_single (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0)
        pFlat uFlat hpFlat huFlat_prob zero_le_one (maxStepOp (fun _ => Fin P.q))
        (fun j p0 q0 hp0 hq0 => maxStepOp_valid (fun _ => Fin P.q) j p0 q0 hp0 hq0)
        k (fun _ p0 => klDiv p0 (u_marg k))
      dsimp [stepKL]
      rw [← hLk]
      exact Finset.sum_nonneg (fun xy _ => mul_nonneg (hγFlat.1.1 xy) (klDiv_nonneg
        (stepCondAt_isProbDist (b.1 * 4) (fun _ => Fin P.q) (fun _ => q0) pFlat hpFlat k xy.1)
        (hu_marg_prob k) (fun _ _ => one_div_pos.mpr (Nat.cast_pos.mpr hq_pos))))
    have hcs := finset_cauchy_schwarz Finset.univ (fun _ : Fin (b.1 * 4) => (1 : ℝ))
      (fun k : Fin (b.1 * 4) => Real.sqrt ((1 / 2 : ℝ) * stepKL k))
    have h1 : (∑ _k : Fin (b.1 * 4), (1 : ℝ) ^ 2) = 4 * (b.1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_pow, mul_one, Nat.cast_mul]; ring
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
    have he0 : probExp p (fun x => θ x - 0) = eθ := by dsimp [eθ]; unfold probExp; simp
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
      dsimp only; rw [← Finset.sum_mul, hmx]
    have hvg_eq : probVar p θ = ∑ xy : Ω × Ω, γ xy * (θ xy.2 - eθ) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      unfold probVar
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hmy : ∑ x : Ω, γ (x, y) = p y := by rw [← hmr]; rfl
      dsimp only; rw [← Finset.sum_mul, hmy]
    have he1 : probExp (margLeft γ) (fun x => θ x - eθ) = 0 := by
      rw [hml]; unfold probExp
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
      change eθ - eθ = 0; ring
    have he2 : probExp (margRight γ) (fun y => θ y - eθ) = 0 := by
      rw [hmr]; unfold probExp
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
      change eθ - eθ = 0; ring
    rw [he1, zero_mul, sub_zero] at hcov_eq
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
      (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (_hp : IsProbDist p) (_hq : IsProbDist q)
      {ρ : ℝ} (_hρ : 0 ≤ ρ)
      (op : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
      (_hop : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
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
      intro γ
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
        dsimp [p_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ax => p (e ax))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2⟩
      have hq_init : IsProbDist q_init := ⟨fun x' => Finset.sum_nonneg (fun _ _ => hq.1 _), by
        dsimp [q_init]; rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun bx => q (e bx))]
        exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hq.2⟩
      have hp_s : ∀ x, IsProbDist (p_step x) := fun x => by
        by_cases hx : p_init x = 0
        · simp only [p_step, hx, ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun a => ?_, ?_⟩
          · dsimp [p_step]; simp only [hx, ↓reduceIte]; exact div_nonneg (hp.1 _) (hp_init.1 x)
          · dsimp [p_step]; simp only [hx, ↓reduceIte, ← finset_sum_div]; exact div_self hx
      have hq_s : ∀ x', IsProbDist (q_step x') := fun x' => by
        by_cases hx' : q_init x' = 0
        · simp only [q_step, hx', ↓reduceIte]; exact isProbDist_dirac_step _
        · refine ⟨fun b => ?_, ?_⟩
          · dsimp [q_step]; simp only [hx', ↓reduceIte]; exact div_nonneg (hq.1 _) (hq_init.1 x')
          · dsimp [q_step]; simp only [hx', ↓reduceIte, ← finset_sum_div]; exact div_self hx'
      let γ_init := buildStepCoupling n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init (fun i => op i.castSucc)
      let eProd : ((α (Fin.last n) × (∀ i : Fin n, α i.castSucc)) ×
          (α (Fin.last n) × (∀ i : Fin n, α i.castSucc))) ≃
          ((∀ i, α i) × (∀ i, α i)) := Equiv.prodCongr e e
      have hcond_eq_cast_p : ∀ (a : α (Fin.last n)) (x : ∀ i : Fin n, α i.castSucc) (j : Fin n),
          stepCondAt (n + 1) α inhab p j.castSucc (e (a, x)) =
          stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x := by
        intro a x j
        rw [stepCondAt_castSucc]
        have hinit_eq : (fun i : Fin n => e (a, x) i.castSucc) = x := by ext i; simp [e]
        exact congrArg (stepCondAt n (fun i => α i.castSucc)
          (fun i => inhab i.castSucc) p_init j) hinit_eq
      have hcond_eq_cast_q : ∀ (b : α (Fin.last n)) (x' : ∀ i : Fin n, α i.castSucc) (j : Fin n),
          stepCondAt (n + 1) α inhab q j.castSucc (e (b, x')) =
          stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j x' := by
        intro b x' j
        rw [stepCondAt_castSucc]
        have hinit_eq : (fun i : Fin n => e (b, x') i.castSucc) = x' := by ext i; simp [e]
        exact congrArg (stepCondAt n (fun i => α i.castSucc)
          (fun i => inhab i.castSucc) q_init j) hinit_eq
      have hcond_eq_last_p : ∀ (a : α (Fin.last n)) (x : ∀ i : Fin n, α i.castSucc),
          stepCondAt (n + 1) α inhab p (Fin.last n) (e (a, x)) = p_step x := by
        intro a x
        rw [stepCondAt_last]
        have hinit_eq : (fun i : Fin n => e (a, x) i.castSucc) = x := by ext i; simp [e]
        dsimp only
        rw [hinit_eq]
      have hcond_eq_last_q : ∀ (b : α (Fin.last n)) (x' : ∀ i : Fin n, α i.castSucc),
          stepCondAt (n + 1) α inhab q (Fin.last n) (e (b, x')) = q_step x' := by
        intro b x'
        rw [stepCondAt_last]
        have hinit_eq : (fun i : Fin n => e (b, x') i.castSucc) = x' := by ext i; simp [e]
        dsimp only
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
          dsimp [γ, buildStepCoupling]
          have hs1 : e.symm ((eProd ((a, x), (b, x'))).1) = (a, x) := e.symm_apply_apply (a, x)
          have hs2 : e.symm ((eProd ((a, x), (b, x'))).2) = (b, x') := e.symm_apply_apply (b, x')
          rw [hs1, hs2]
          rfl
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
          rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun ab =>
            op (Fin.last n) (p_step x) (q_step x') ab)]
          exact hk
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
        let t_fn : α (Fin.last n) → α (Fin.last n) → (∀ i : Fin n, α i.castSucc) → ℝ :=
          fun a b x' => γ_init (x, x') * op (Fin.last n) (p_step x) (q_step x') (a, b) *
            ((∑ j : Fin n, f j.castSucc
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j x)
              (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j x')) +
             f (Fin.last n) (p_step x) (q_step x'))
        change (∑ a, ∑ b, ∑ x', t_fn a b x') = ∑ x', ∑ b, ∑ a, t_fn a b x'
        calc
          (∑ a, ∑ b, ∑ x', t_fn a b x')
              = ∑ a, ∑ x', ∑ b, t_fn a b x' := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ x', ∑ a, ∑ b, t_fn a b x' := Finset.sum_comm
          _ = ∑ x', ∑ b, ∑ a, t_fn a b x' := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [hreorder]
      have hprod : ∀ (g : (∀ i : Fin n, α i.castSucc) × (∀ i : Fin n, α i.castSucc) → ℝ),
          (∑ x, ∑ x', g (x, x')) = ∑ xx', g xx' :=
        fun g => (Fintype.sum_prod_type g).symm
      simp_rw [hsum_ab, mul_add, Finset.sum_add_distrib]
      rw [hprod (fun xy => γ_init xy * ∑ j : Fin n, f j.castSucc
        (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) p_init j xy.1)
        (stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc) q_init j xy.2)),
        hprod (fun xy => γ_init xy * f (Fin.last n) (p_step xy.1) (q_step xy.2))]
      dsimp only [expectedStepSum]
      rw [← expectedStepSum_both_stepCondAt n (fun i => α i.castSucc) (fun i => inhab i.castSucc)
        p_init q_init hp_init hq_init hρ (fun i => op i.castSucc) (fun i => hop i.castSucc)
        (fun i => f i.castSucc)]

private lemma expectedStepSum_both_stepCondAt_single
    (N : ℕ) (α : Fin N → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (inhab : ∀ i, α i) (p q : (∀ i, α i) → ℝ) (hp : IsProbDist p) (hq : IsProbDist q)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (op : ∀ (i : Fin N), (α i → ℝ) → (α i → ℝ) → (α i × α i → ℝ))
    (hop : ∀ (i : Fin N) (p0 q0 : α i → ℝ), IsProbDist p0 → IsProbDist q0 →
      let κ := op i p0 q0
      IsProbDist κ ∧ margLeft κ = p0 ∧ margRight κ = q0 ∧
      (∀ f g : α i → ℝ, |probCov κ f g| ≤ ρ * Real.sqrt (probVar p0 f * probVar q0 g)))
    (k : Fin N) (g : ∀ j : Fin N, (α j → ℝ) → (α j → ℝ) → ℝ) :
    let γ := buildStepCoupling N α inhab p q op
    (∑ xy : (∀ i, α i) × (∀ i, α i),
      γ xy * g k (stepCondAt N α inhab p k xy.1) (stepCondAt N α inhab q k xy.2)) =
    expectedStepSum N α inhab p q op (fun j p0 q0 _ => if j = k then g j p0 q0 else 0) := by
  classical
  intro γ
  have h := expectedStepSum_both_stepCondAt N α inhab p q hp hq hρ op hop
    (fun j p0 q0 => if j = k then g j p0 q0 else 0)
  have hlhs : (∑ xy : (∀ i, α i) × (∀ i, α i),
      γ xy * ∑ j : Fin N, if j = k then
        g j (stepCondAt N α inhab p j xy.1) (stepCondAt N α inhab q j xy.2) else 0) =
      ∑ xy : (∀ i, α i) × (∀ i, α i),
        γ xy * g k (stepCondAt N α inhab p k xy.1) (stepCondAt N α inhab q k xy.2) := by
    refine Finset.sum_congr rfl (fun xy _ => ?_)
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
    · intro j _ hj; simp [hj]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  exact hlhs.symm.trans h

noncomputable def stepDetCenter (P : CompilerParams) (b : ℕ) (_mask : Fin b → Bool)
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
    (hm : mask ⟨k.1 / (P.lSig + 1),
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = true)
    (hs : k.1 % (P.lSig + 1) < P.lSig) :
    let e := stepAlphaEquivSig P b.1 hs
    let cStar := stepDetCenter P b.1 mask pFibR k
    let _γ := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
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
          have hsum1 := hp0.2
          rw [← Finset.add_sum_erase Finset.univ (stepCondAt (b.1 * (P.lSig + 1))
            (stepAlpha P b.1) (stepAlphaInhab P b.1) pFibR k y) (Finset.mem_univ (e.symm c0))]
            at hsum1
          have hle := Finset.single_le_sum (fun x _ => hp0.1 x)
            (Finset.mem_erase.mpr ⟨hne_symm, Finset.mem_univ _⟩)
          linarith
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
  have hq_sum_nn : 0 ≤ ∑ c : Fin P.q, q_c c := Finset.sum_nonneg (fun _ _ => hq_nn _)
  have hexc_le1 : exc ≤ 1 := by linarith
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
      have hex : ∃ c : Fin P.q,
          (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k y₁ (e.symm c) ∧
          (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k y₂ (e.symm c) := ⟨c0, hc1, hc2⟩
      have h0 : (if ¬ ∃ c : Fin P.q,
          (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k y₁ (e.symm c) ∧
          (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k y₂ (e.symm c) then (1 : ℝ) else 0) = 0 := by
        simp [hex]
      rw [h0, mul_zero]
      have hθ_nn : ∀ c y, 0 ≤ θ_c c y := fun c y => by
        dsimp [θ_c]; split_ifs <;> norm_num
      have hagree : ∀ c : Fin P.q, θ_c c y₁ = θ_c c y₂ := fun c => by
        by_cases hc : c = c0
        · subst hc; dsimp [θ_c]; simp [hc1, hc2]
        · have h1_zero : θ_c c y₁ = 0 := by
            have hle1 : ∑ c' : Fin P.q, θ_c c' y₁ ≤ 1 := hθ_sum_le1 y₁
            have hc0_1 : θ_c c0 y₁ = 1 := by dsimp [θ_c]; simp [hc1]
            have hpair_le : θ_c c0 y₁ + θ_c c y₁ ≤ 1 := by
              rw [← Finset.add_sum_erase Finset.univ (fun c' => θ_c c' y₁) (Finset.mem_univ c0)]
                at hle1
              have hle_c := Finset.single_le_sum (fun c' _ => hθ_nn c' y₁)
                (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩)
              linarith
            have hθ_c1 := hθ_nn c y₁
            linarith
          have h2_zero : θ_c c y₂ = 0 := by
            have hle2 : ∑ c' : Fin P.q, θ_c c' y₂ ≤ 1 := hθ_sum_le1 y₂
            have hc0_2 : θ_c c0 y₂ = 1 := by dsimp [θ_c]; simp [hc2]
            have hpair_le : θ_c c0 y₂ + θ_c c y₂ ≤ 1 := by
              rw [← Finset.add_sum_erase Finset.univ (fun c' => θ_c c' y₂) (Finset.mem_univ c0)]
                at hle2
              have hle_c := Finset.single_le_sum (fun c' _ => hθ_nn c' y₂)
                (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩)
              linarith
            have hθ_c2 := hθ_nn c y₂
            linarith
          rw [h1_zero, h2_zero]
      have hsum1 : ∑ c : Fin P.q, θ_c c y₁ = 1 := by
        have hle := hθ_sum_le1 y₁
        have hc0_1 : θ_c c0 y₁ = 1 := by dsimp [θ_c]; simp [hc1]
        have hge : 1 ≤ ∑ c : Fin P.q, θ_c c y₁ :=
          hc0_1 ▸ Finset.single_le_sum (fun c' _ => hθ_nn c' y₁) (Finset.mem_univ c0)
        linarith
      have hsum2 : ∑ c : Fin P.q, θ_c c y₂ = 1 := by
        rw [← Finset.sum_congr rfl (fun c _ => hagree c)]
        exact hsum1
      have hdiff0 : ∑ c : Fin P.q, |θ_c c y₁ - θ_c c y₂| = 0 :=
        Finset.sum_eq_zero (fun c _ => by rw [hagree c, sub_self, abs_zero])
      have hex1_0 : exc_fn y₁ = 0 := by dsimp [exc_fn]; rw [hsum1, sub_self]
      have hex2_0 : exc_fn y₂ = 0 := by dsimp [exc_fn]; rw [hsum2, sub_self]
      rw [hdiff0, hex1_0, hex2_0]
      norm_num
    · have h1 : (if ¬ ∃ c : Fin P.q,
          (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k y₁ (e.symm c) ∧
          (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) pFibR k y₂ (e.symm c) then (1 : ℝ) else 0) = 1 := by
        simp [hcommon]
      rw [h1, mul_one]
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
    have hsum_F_eq : ∀ yy' : (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) ×
          (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j),
        (∑ j : Fin (b.1 * (P.lSig + 1)),
          F_ind j
            (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
              pFibR j yy'.1)
            (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
              pFibR j yy'.2)) =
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
      · exact (permTestStepSlack_lower_props P b.1 mask j p0 q0 hp0 hq0).1
      · exact hsl.2 (not_exists.mp hno)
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
    rw [hQ] at hsq_le
    rw [hsplit, hQ]
    have hring : (1 - exc) * (1 - q_c cStar) = (1 - exc) - q_c cStar * (1 - exc) := by ring
    linarith [hsq_le, hring]
  have h1m_le : 1 - q_c cStar ≤ (1 - exc) * (1 - q_c cStar) + 4 * exc := by
    have hex_ge0 : 0 ≤ exc * (3 + q_c cStar) := mul_nonneg hexc_nn (by linarith [hqStar_bnd.1])
    linarith
  change 1 - q_c cStar ≤ _
  linarith

noncomputable def idealFibStepMarg (P : CompilerParams) (b : ℕ) (mask : Fin b → Bool)
    (pFibR : (∀ k : Fin (b * (P.lSig + 1)), stepAlpha P b k) → ℝ)
    (k : Fin (b * (P.lSig + 1))) : stepAlpha P b k → ℝ :=
  let i : Fin b := ⟨k.1 / (P.lSig + 1),
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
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
  · have hcard : Fintype.card (stepAlpha P b k) = P.T_tag :=
      (Fintype.card_congr (stepAlphaEquivTag P b hs)).trans (Fintype.card_fin _)
    refine ⟨fun _ => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one_div,
      div_self (Nat.cast_pos.mpr hT_pos).ne']
  · have hne : Nonempty (stepAlpha P b k) := ⟨stepAlphaInhab P b k⟩
    have hc_pos : (0 : ℝ) < (Fintype.card (stepAlpha P b k) : ℝ) :=
      Nat.cast_pos.mpr (@Fintype.card_pos _ _ hne)
    refine ⟨fun _ => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hc_pos.ne']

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

lemma oneRole_fib_coupling_and_H_bound (P : CompilerParams) (b : ℕ+)
    (pRaw : (Fin b.1 → Fin 4 → Fin P.q) → ℝ) (hpRaw : IsProbDist pRaw)
    (pFib : (Fin b.1 → Fin 4 → Fin P.q) →
      (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ)
    (hpFib : ∀ R, IsProbDist (pFib R))
    (S_mask : (Fin b.1 → Fin 4 → Fin P.q) → Fin b.1 → Bool)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hsl_bound : (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
      expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (permTestStepOp P b.1 (S_mask R))
        (permTestStepSlack P b.1 (S_mask R))) ≤ (b.1 : ℝ) * u ^ 2) :
    let pIdealFib : (Fin b.1 → Fin 4 → Fin P.q) →
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ := fun R y =>
      ∏ k : Fin (b.1 * (P.lSig + 1)), idealFibStepMarg P b.1 (S_mask R) (pFib R) k (y k)
    let γFib : (Fin b.1 → Fin 4 → Fin P.q) →
        ((∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
         (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) → ℝ) := fun R =>
      buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pIdealFib R) (maxStepOp (stepAlpha P b.1))
    (∀ R, IsProbDist (pIdealFib R) ∧ IsProbDist (γFib R) ∧
      margLeft (γFib R) = pFib R ∧ margRight (γFib R) = pIdealFib R) ∧
    (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
      ∑ yy' : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
        γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
          (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u ∧
    ((b.1 : ℝ) * 4 * (P.kPow : ℝ) +
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * shannonEntropy (pFib R)) ≤
      (b.1 : ℝ) * log2 (P.M0 : ℝ) -
        permTestRa P * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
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
  let stepSlack : (Fin b.1 → Fin 4 → Fin P.q) → Fin (b.1 * (P.lSig + 1)) → ℝ := fun R k =>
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
    have hcond_k : ∀ k, stepSlack R k = ∑ yy' :
        (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) ×
        (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j), γp yy' *
        permTestStepSlack P b.1 (S_mask R) k
          (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1) (pFib R) k
            yy'.1)
          (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1) (pFib R) k
            yy'.2)
          (opSlack R k
            (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1) (pFib R) k
              yy'.1)
            (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1) (pFib R) k
              yy'.2)) := by
      intro k
      have hk := expectedStepSum_both_stepCondAt_single (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num)
        (opSlack R) (hopSlack R) k
        (fun j p0 q0 => permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0))
      have hstep_eq : stepSlack R k = expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib R) (pFib R) (opSlack R) (fun j p0 q0 _ =>
            if j = k then permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0) else 0) :=
        expectedStepSum_congr _ _ _ _ _ (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
          _ _ (fun _ _ _ _ _ => rfl)
      exact hstep_eq.trans hk.symm
    have hsum_all : (∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k) =
        expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (opSlack R) (fun j p0 q0 _ =>
            permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0)) := by
      simp_rw [hcond_k]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact hcond_full
    have hop_eq : expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (opSlack R) (fun j p0 q0 _ =>
          permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0)) =
        expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) (pFib R) (opSlack R) (permTestStepSlack P b.1 (S_mask R)) := by
      refine expectedStepSum_congr (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R) _ _ ?_
      intro j p0 q0 _ _; rfl
    exact hsum_all.trans hop_eq
  -- Now define per-step ordinary TV term, exceptional term, and mode change term
  let ordTerm : (Fin b.1 → Fin 4 → Fin P.q) → Fin (b.1 * (P.lSig + 1)) → ℝ := fun R k =>
    let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R)
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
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
  let excTerm : (Fin b.1 → Fin 4 → Fin P.q) → Fin (b.1 * (P.lSig + 1)) → ℝ := fun R k =>
    let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R)
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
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
  let modeTerm : (Fin b.1 → Fin 4 → Fin P.q) → Fin (b.1 * (P.lSig + 1)) → ℝ := fun R k =>
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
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
    let f_ord : (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) ×
        (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) → ℝ := fun yy' =>
      let p0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) k yy'.1
      let q0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
        (pFib R) k yy'.2
      let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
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
          (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib R) k yy'.1)
          (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib R) k yy'.2)
          (opSlack R k
            (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
              (pFib R) k yy'.1)
            (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
              (pFib R) k yy'.2)) := by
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
      let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
      dsimp only [f_ord]
      by_cases hm : S_mask R i = true
      · have hm' : S_mask R ⟨k.1 / (P.lSig + 1),
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = true := hm
        by_cases hs : k.1 % (P.lSig + 1) < P.lSig
        · simp only [hm', ↓reduceDIte, hs]
          set cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
          split_ifs with hcommon
          · have hkl := (hsl.2.1 hm hs).1 cStar hcommon
            have htv_eq : tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) =
                tvDist (fun x => p0 ((stepAlphaEquivSig P b.1 hs).symm x))
                  (gibbsSigCenterProb P ⟨k.1 % (P.lSig + 1), hs⟩ cStar) := by
              unfold tvDist idealFibStepMarg
              simp only [hm', ↓reduceIte, hs, ↓reduceDIte]
              exact congrArg ((1 / 2 : ℝ) * ·)
                (Fintype.sum_equiv (stepAlphaEquivSig P b.1 hs).symm _ _
                  (fun _ => by rw [Equiv.apply_symm_apply])).symm
            have hp0' : IsProbDist (fun x => p0 ((stepAlphaEquivSig P b.1 hs).symm x)) :=
              ⟨fun _ => hp0.1 _, (Fintype.sum_equiv (stepAlphaEquivSig P b.1 hs).symm _ _
                (fun _ => rfl)).trans hp0.2⟩
            have hg := gibbsSigCenterProb_prop P ⟨k.1 % (P.lSig + 1), hs⟩ cStar hp0'
            have hpk := klDiv_ge_two_sq_tv hp0' hg.1 (fun x _ => hg.2.1 x)
            rw [htv_eq]; linarith
          · norm_num; exact hsl.1
        · simp only [hm', ↓reduceDIte, hs]
          split_ifs with htag
          · have hkl := (hsl.2.2.1 hm hs).1 htag
            have htv_eq : tvDist p0 (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) =
                tvDist (fun t => p0 ((stepAlphaEquivTag P b.1 hs).symm t))
                  (fun _ => 1 / (P.T_tag : ℝ)) := by
              unfold tvDist idealFibStepMarg
              simp only [hm', ↓reduceIte, hs, ↓reduceDIte]
              exact congrArg ((1 / 2 : ℝ) * ·)
                (Fintype.sum_equiv (stepAlphaEquivTag P b.1 hs).symm _ _
                  (fun _ => rfl)).symm
            have hp0' : IsProbDist (fun t => p0 ((stepAlphaEquivTag P b.1 hs).symm t)) :=
              ⟨fun _ => hp0.1 _, (Fintype.sum_equiv (stepAlphaEquivTag P b.1 hs).symm _ _
                (fun _ => rfl)).trans hp0.2⟩
            have hu' : IsProbDist (fun _ : Fin P.T_tag => 1 / (P.T_tag : ℝ)) :=
              ⟨fun _ => by positivity, by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                  mul_one_div_cancel (Nat.cast_pos.mpr hT_pos).ne']⟩
            have hpk := klDiv_ge_two_sq_tv hp0' hu'
              (fun _ _ => one_div_pos.mpr (Nat.cast_pos.mpr hT_pos))
            rw [htv_eq]; linarith
          · norm_num; exact hsl.1
      · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
        have hmf' : S_mask R ⟨k.1 / (P.lSig + 1),
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = false := hmf
        simp only [hmf', Bool.false_eq_true, ↓reduceDIte]
        have hne : Nonempty (stepAlpha P b.1 k) := ⟨stepAlphaInhab P b.1 k⟩
        have hkl_unif_eq : klDiv p0 (fun _ => 1 / (Fintype.card (stepAlpha P b.1 k) : ℝ)) =
            log2 (Fintype.card (stepAlpha P b.1 k) : ℝ) - shannonEntropy p0 := by
          have hc_pos : (0 : ℝ) <
              (Fintype.card (stepAlpha P b.1 k) : ℝ) :=
            Nat.cast_pos.mpr (@Fintype.card_pos _ _ hne)
          unfold klDiv shannonEntropy
          have hpt : ∀ x : stepAlpha P b.1 k, (if p0 x = 0 then (0 : ℝ) else
              p0 x * log2 (p0 x / (1 / (Fintype.card (stepAlpha P b.1 k) : ℝ)))) =
              (if p0 x = 0 then 0 else p0 x * log2 (p0 x)) +
                p0 x * log2 (Fintype.card (stepAlpha P b.1 k) : ℝ) := by
            intro x; by_cases hx : p0 x = 0
            · simp [hx]
            · simp only [hx, ↓reduceIte]
              have hx_pos : 0 < p0 x := lt_of_le_of_ne (hp0.1 x) (Ne.symm hx)
              rw [div_div_eq_mul_div, div_one, log2_mul_pos hx_pos hc_pos]; ring
          rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, ← Finset.sum_mul,
            hp0.2, one_mul]; ring
        have hpk := klDiv_ge_two_sq_tv hp0 (idealFibStepMarg_isProbDist P b.1 (S_mask R) (pFib R) k)
          (fun x _ => idealFibStepMarg_pos P b.1 (S_mask R) (pFib R) k x)
        have hid_unif : idealFibStepMarg P b.1 (S_mask R) (pFib R) k =
            fun _ => 1 / (Fintype.card (stepAlpha P b.1 k) : ℝ) := by
          ext a; unfold idealFibStepMarg; simp only [hmf', Bool.false_eq_true, ↓reduceIte]
        rw [hid_unif, hkl_unif_eq] at hpk
        rw [hid_unif]
        by_cases hs : k.1 % (P.lSig + 1) < P.lSig
        · have hcard : (Fintype.card (stepAlpha P b.1 k) : ℝ) = (P.q : ℝ) := by
            rw [Fintype.card_congr (stepAlphaEquivSig P b.1 hs), Fintype.card_fin]
          have hlogq : log2 (P.q : ℝ) = (P.kPow : ℝ) := by
            unfold CompilerParams.q; exact log2_two_pow P.kPow
          rw [hcard, hlogq] at hpk
          rw [hcard]
          linarith [((hsl.2.2.2 hmf).1 hs).1]
        · have hcard : (Fintype.card (stepAlpha P b.1 k) : ℝ) = (P.T_tag : ℝ) := by
            rw [Fintype.card_congr (stepAlphaEquivTag P b.1 hs), Fintype.card_fin]
          rw [hcard] at hpk
          rw [hcard]
          linarith [((hsl.2.2.2 hmf).2 hs).1]
    have hcs := finset_cauchy_schwarz Finset.univ
      (fun yy' : (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) ×
        (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) => Real.sqrt (γp yy'))
      (fun yy' => Real.sqrt (γp yy') * f_ord yy')
    have hl : (∑ yy', Real.sqrt (γp yy') * (Real.sqrt (γp yy') * f_ord yy')) = ordTerm R k := by
      refine Finset.sum_congr rfl (fun yy' _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hγp.1.1 yy')])
    have hr1 : (∑ yy', (Real.sqrt (γp yy')) ^ 2) = 1 := by
      rw [Finset.sum_congr rfl (fun yy' _ => Real.sq_sqrt (hγp.1.1 yy'))]; exact hγp.1.2
    have hr2 : (∑ yy', (Real.sqrt (γp yy') * f_ord yy') ^ 2) ≤ stepSlack R k := by
      have hk_cond := expectedStepSum_both_stepCondAt_single (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R)
        (hopSlack R) k
        (fun j p0 q0 => permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0))
      have hstep_eq : stepSlack R k = expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib R) (pFib R) (opSlack R) (fun j p0 q0 _ =>
            if j = k then permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0) else 0) :=
        expectedStepSum_congr _ _ _ _ _ (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
          _ _ (fun _ _ _ _ _ => rfl)
      rw [hstep_eq, ← hk_cond]
      calc
        ∑ yy', (Real.sqrt (γp yy') * f_ord yy') ^ 2
            = ∑ yy', γp yy' * (f_ord yy') ^ 2 := Finset.sum_congr rfl (fun yy' _ => by
                rw [mul_pow, Real.sq_sqrt (hγp.1.1 yy')])
        _ ≤ ∑ yy', γp yy' * permTestStepSlack P b.1 (S_mask R) k
              (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) k yy'.1)
              (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) k yy'.2)
              (opSlack R k
                (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                  (pFib R) k yy'.1)
                (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                  (pFib R) k yy'.2)) :=
            Finset.sum_le_sum (fun yy' _ => mul_le_mul_of_nonneg_left (hpt_sq yy') (hγp.1.1 yy'))
    rw [hl, hr1, one_mul] at hcs
    exact le_trans hcs hr2
  have hexc_le : ∀ R k, 0 ≤ excTerm R k ∧ excTerm R k ≤ stepSlack R k := by
    intro R k
    let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R)
    have hγp := buildStepCoupling_prop (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
    dsimp only [excTerm]
    refine ⟨Finset.sum_nonneg (fun yy' _ => mul_nonneg (hγp.1.1 yy')
      (by split_ifs <;> norm_num)), ?_⟩
    have hk_cond := expectedStepSum_both_stepCondAt_single (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R)
      (hopSlack R) k
      (fun j p0 q0 => permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0))
    have hstep_eq : stepSlack R k = expectedStepSum (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (pFib R) (opSlack R) (fun j p0 q0 _ =>
          if j = k then permTestStepSlack P b.1 (S_mask R) j p0 q0 (opSlack R j p0 q0) else 0) :=
      expectedStepSum_congr _ _ _ _ _ (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
        _ _ (fun _ _ _ _ _ => rfl)
    rw [hstep_eq, ← hk_cond]
    dsimp only [excTerm, opSlack]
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
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
    by_cases hm : S_mask R i = true
    · have hm' : S_mask R ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = true := hm
      by_cases hs : k.1 % (P.lSig + 1) < P.lSig
      · simp only [hm', ↓reduceDIte, hs]
        split_ifs with hno
        · exact hsl.1
        · exact (hsl.2.1 hm hs).2 (not_exists.mp hno)
      · simp only [hm', ↓reduceDIte, hs]
        split_ifs with hno
        · exact hsl.1
        · exact (hsl.2.2.1 hm hs).2 hno
    · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
      have hmf' : S_mask R ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = false := hmf
      simp only [hmf', Bool.false_eq_true, ↓reduceDIte]
      exact hsl.1
  have hmode_le : ∀ R k, 0 ≤ modeTerm R k ∧ modeTerm R k ≤ 4 * stepSlack R k := by
    intro R k
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
    by_cases hm : S_mask R i = true
    · have hm' : S_mask R ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = true := hm
      by_cases hs : k.1 % (P.lSig + 1) < P.lSig
      · have hmc := stepCondAt_mode_collapse P b (S_mask R) (pFib R) (hpFib R) k hm hs
        have hmt : modeTerm R k = 1 - ∑ y, pFib R y * if (3 / 4 : ℝ) ≤
            stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1) (pFib R) k y
              ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
            then 1 else 0 := by
          dsimp [modeTerm]; simp only [hm', hs, ↓reduceDIte]
        have hnn : 0 ≤ modeTerm R k := by
          rw [hmt]
          have hite_le1 : ∀ y, (if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1))
              (stepAlpha P b.1) (stepAlphaInhab P b.1) (pFib R) k y
              ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
              then (1 : ℝ) else 0) ≤ 1 := fun _ => by split_ifs <;> norm_num
          have hle1 : ∑ y, pFib R y * (if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1))
              (stepAlpha P b.1) (stepAlphaInhab P b.1) (pFib R) k y
              ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
              then (1 : ℝ) else 0) ≤ 1 := by
            calc
              _ ≤ ∑ y, pFib R y * 1 := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
                (hite_le1 y) ((hpFib R).1 y))
              _ = 1 := by simp only [mul_one, (hpFib R).2]
          linarith
        refine ⟨hnn, ?_⟩
        rw [hmt]
        exact hmc
      · have hmt : modeTerm R k = 0 := by dsimp [modeTerm]; simp only [hm', hs, ↓reduceDIte]
        rw [hmt]; exact ⟨le_rfl, mul_nonneg (by norm_num) (hstepSlack_nn R k)⟩
    · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
      have hmf' : S_mask R ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = false := hmf
      have hmt : modeTerm R k = 0 := by
        dsimp [modeTerm]; simp only [hmf', Bool.false_eq_true, ↓reduceDIte]
      rw [hmt]; exact ⟨le_rfl, mul_nonneg (by norm_num) (hstepSlack_nn R k)⟩
  -- Key pointwise bound for `tvDist p0 ideal` AND for `shannonEntropy p0`!
  have htv_pt_bound : ∀ R k,
      (∑ y : ∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j, pFib R y *
        tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) k y) (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)) ≤
      ordTerm R k + excTerm R k + modeTerm R k := by
    intro R k
    let γp := buildStepCoupling (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (opSlack R)
    have hγp := buildStepCoupling_prop (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) (pFib R) (hpFib R) (hpFib R) (by norm_num) (opSlack R) (hopSlack R)
    have hmarg1 : ∑ y, pFib R y *
        tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) k y) (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) =
        ∑ yy', γp yy' * tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib R) k yy'.1)
          (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun y₁ _ => ?_)
      have hm : ∑ y₂, γp (y₁, y₂) = pFib R y₁ := by rw [← hγp.2.1]; rfl
      dsimp only
      rw [← Finset.sum_mul, hm]
    have hmode_marg : modeTerm R k = ∑ yy', γp yy' *
        let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
        let s := k.1 % (P.lSig + 1)
        if hm : S_mask R i then
          if hs : s < P.lSig then
            let e := stepAlphaEquivSig P b.1 hs
            let cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
            if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
              (stepAlphaInhab P b.1) (pFib R) k yy'.1 (e.symm cStar) then 0 else 1
          else 0
        else 0 := by
      let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
      by_cases hm : S_mask R i = true
      · have hm' : S_mask R ⟨k.1 / (P.lSig + 1),
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = true := hm
        by_cases hs : k.1 % (P.lSig + 1) < P.lSig
        · have hmode_lhs : modeTerm R k = 1 - ∑ y, pFib R y * if (3 / 4 : ℝ) ≤
              stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) k y ((stepAlphaEquivSig P b.1 hs).symm
                  (stepDetCenter P b.1 (S_mask R) (pFib R) k))
              then 1 else 0 := by
            dsimp only [modeTerm]; simp only [hm', hs, ↓reduceDIte]
          have hrhs_pt : ∀ yy' : (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j) ×
              (∀ j : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 j),
              (γp yy' *
                let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
                let s := k.1 % (P.lSig + 1)
                if hm : S_mask R i then
                  if hs : s < P.lSig then
                    let e := stepAlphaEquivSig P b.1 hs
                    let cStar := stepDetCenter P b.1 (S_mask R) (pFib R) k
                    if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                      (stepAlphaInhab P b.1) (pFib R) k yy'.1 (e.symm cStar) then 0 else 1
                  else 0
                else 0) =
              γp yy' * (if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                (stepAlphaInhab P b.1) (pFib R) k yy'.1
                ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
                then (0 : ℝ) else 1) := fun yy' => by
            dsimp only; simp only [hm', hs, ↓reduceDIte]
          rw [hmode_lhs, Finset.sum_congr rfl (fun yy' _ => hrhs_pt yy'), Fintype.sum_prod_type]
          dsimp only
          have hsub : ∀ y₁, (∑ y₂, γp (y₁, y₂) *
              if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                (stepAlphaInhab P b.1) (pFib R) k y₁
                ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
              then (0 : ℝ) else 1) =
              pFib R y₁ * (1 - if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                (stepAlphaInhab P b.1) (pFib R) k y₁
                ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
                then 1 else 0) := by
            intro y₁
            have hm1 : ∑ y₂, γp (y₁, y₂) = pFib R y₁ := by rw [← hγp.2.1]; rfl
            rw [← Finset.sum_mul, hm1]
            split_ifs <;> ring
          rw [Finset.sum_congr rfl (fun y₁ _ => hsub y₁)]
          have hsub2 : (∑ y₁, pFib R y₁ * (1 - if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1))
              (stepAlpha P b.1) (stepAlphaInhab P b.1) (pFib R) k y₁
              ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
              then 1 else 0)) =
              1 - ∑ y₁, pFib R y₁ * if (3 / 4 : ℝ) ≤ stepCondAt (b.1 * (P.lSig + 1))
                (stepAlpha P b.1) (stepAlphaInhab P b.1) (pFib R) k y₁
                ((stepAlphaEquivSig P b.1 hs).symm (stepDetCenter P b.1 (S_mask R) (pFib R) k))
                then 1 else 0 := by
            rw [Finset.sum_congr rfl (fun y₁ _ => by rw [mul_sub, mul_one]),
              Finset.sum_sub_distrib, (hpFib R).2]
          exact hsub2.symm
        · dsimp [modeTerm]; simp [hm', hs]
      · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
        have hmf' : S_mask R ⟨k.1 / (P.lSig + 1),
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = false := hmf
        dsimp [modeTerm]; simp [hmf']
    rw [hmarg1, hmode_marg]
    dsimp [ordTerm, excTerm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun yy' _ => ?_)
    have hγ_nn : 0 ≤ γp yy' := hγp.1.1 yy'
    have htv_le1 : tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
          (stepAlphaInhab P b.1) (pFib R) k yy'.1)
        (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) ≤ 1 := by
      have hp0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
        (stepAlphaInhab P b.1) (pFib R) (hpFib R) k yy'.1
      have hq0 := idealFibStepMarg_isProbDist P b.1 (S_mask R) (pFib R) k
      unfold tvDist
      have hsum_abs : ∑ x : stepAlpha P b.1 k,
          |stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
              (pFib R) k yy'.1 x -
            idealFibStepMarg P b.1 (S_mask R) (pFib R) k x| ≤
          ∑ x : stepAlpha P b.1 k,
            (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) k yy'.1 x +
              idealFibStepMarg P b.1 (S_mask R) (pFib R) k x) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg (hp0.1 x), abs_of_nonneg (hq0.1 x)])
      rw [Finset.sum_add_distrib, hp0.2, hq0.2] at hsum_abs
      linarith
    set p0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) k yy'.1
    set q0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
      (pFib R) k yy'.2
    have hp0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (hpFib R) k yy'.1
    have hq0 := stepCondAt_isProbDist (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
      (stepAlphaInhab P b.1) (pFib R) (hpFib R) k yy'.2
    let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hγ_nn
    by_cases hm : S_mask R i = true
    · have hm' : S_mask R ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = true := hm
      by_cases hs : k.1 % (P.lSig + 1) < P.lSig
      · simp only [hm', ↓reduceDIte, hs]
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
                  have hsum1 : ∑ x, p0 x = 1 := hp0.2
                  rw [← Finset.add_sum_erase Finset.univ p0 (Finset.mem_univ (e.symm cStar))]
                    at hsum1
                  have hle := Finset.single_le_sum (fun x _ => hp0.1 x)
                    (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩)
                  linarith [hp0.2, hsum1]
                linarith
              subst hceq; exact hc2 hqc
            have hnot : ¬ (3 / 4 ≤ p0 (e.symm cStar) ∧ 3 / 4 ≤ q0 (e.symm cStar)) :=
              fun h => hc2 h.2
            simp only [hnot, ↓reduceIte, zero_add]
            split_ifs <;> first | linarith [htv_le1] | contradiction
        · simp only [hc1, false_and, ↓reduceIte, zero_add]
          split_ifs with hno <;> linarith [htv_le1]
      · simp only [hm', ↓reduceDIte, hs]
        by_cases htag : (∀ t, p0 ((stepAlphaEquivTag P b.1 hs).symm t) ≤ 1 / 4) ∧
            (∀ t, q0 ((stepAlphaEquivTag P b.1 hs).symm t) ≤ 1 / 4)
        · simp only [eq_true htag, ↓reduceIte, not_true_eq_false, add_zero]; exact le_rfl
        · simp only [eq_false htag, ↓reduceIte, not_false_eq_true, zero_add, add_zero]
          exact htv_le1
    · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
      have hmf' : S_mask R ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = false := hmf
      simp only [hmf', Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, add_zero]
      apply le_refl
  -- Now prove the two required bounds: (1) expected Hamming edits on fiber ≤ b*(lSig+6)*u
  have hfib_hamming : (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
      ∑ yy' : (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k) ×
        (∀ k : Fin (b.1 * (P.lSig + 1)), stepAlpha P b.1 k),
        γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
          (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) ≤
      (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u := by
    have hR_rew : ∀ R, (∑ yy', γFib R yy' * ∑ k : Fin (b.1 * (P.lSig + 1)),
        (if yy'.1 k ≠ yy'.2 k then (1 : ℝ) else 0)) =
        ∑ k : Fin (b.1 * (P.lSig + 1)), ∑ y, pFib R y *
          tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib R) k y) (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) :=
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
        refine expectedStepSum_congr _ _ _ _ _ (hpFib R) (hpIdeal_prob R) zero_le_one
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
          tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib R) k y₁) (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)) =
          pFib R y₁ * ∑ k, tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
              (stepAlphaInhab P b.1) (pFib R) k y₁)
            (idealFibStepMarg P b.1 (S_mask R) (pFib R) k) := fun y₁ => by
        rw [← Finset.sum_mul]
        have hm1 : ∑ y₂, γFib R (y₁, y₂) = pFib R y₁ := by rw [← (hγFib_prop R).2.1]; rfl
        rw [hm1]
      rw [Finset.sum_congr rfl (fun y₁ _ => hm_eq y₁),
        Finset.sum_congr rfl (fun y₁ _ => Finset.mul_sum _ _ _)]
      exact Finset.sum_comm
    have hsum_le : (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        ∑ k : Fin (b.1 * (P.lSig + 1)), ∑ y, pFib R y *
          tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
            (pFib R) k y) (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)) ≤
        (∑ R, pRaw R * ∑ k, ordTerm R k) + (∑ R, pRaw R * ∑ k, excTerm R k) +
        (∑ R, pRaw R * ∑ k, modeTerm R k) := by
      calc
        _ ≤ ∑ R, pRaw R * ∑ k, (ordTerm R k + excTerm R k + modeTerm R k) :=
          Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun k _ => htv_pt_bound R k)) (hpRaw.1 R))
        _ = _ := by
          simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    have htot_slack : (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k) ≤ (b.1 : ℝ) * u ^ 2 := by
      simp_rw [hstepSlack_sum]; exact hsl_bound
    have hexc_tot : (∑ R, pRaw R * ∑ k, excTerm R k) ≤ (b.1 : ℝ) * u := by
      have h1 : (∑ R, pRaw R * ∑ k, excTerm R k) ≤
          ∑ R, pRaw R * ∑ k, stepSlack R k :=
        Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun k _ => (hexc_le R k).2)) (hpRaw.1 R))
      have hu_sq : u ^ 2 ≤ u := calc
        u ^ 2 = u * u := sq u
        _ ≤ 1 * u := mul_le_mul_of_nonneg_right hu1 hu0.le
        _ = u := one_mul u
      have hbu : (b.1 : ℝ) * u ^ 2 ≤ (b.1 : ℝ) * u :=
        mul_le_mul_of_nonneg_left hu_sq hb_pos.le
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
      have hu_sq : u ^ 2 ≤ u := calc
        u ^ 2 = u * u := sq u
        _ ≤ 1 * u := mul_le_mul_of_nonneg_right hu1 hu0.le
        _ = u := one_mul u
      have hbu : (b.1 : ℝ) * u ^ 2 ≤ (b.1 : ℝ) * u :=
        mul_le_mul_of_nonneg_left hu_sq hb_pos.le
      exact le_trans h1 (by linarith [htot_slack, hbu])
    have hord_sig_le : ∀ ℓ : Fin P.lSig,
        (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
          ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) ≤ (b.1 : ℝ) * u := by
      intro ℓ
      let idx : Fin b.1 → Fin (b.1 * (P.lSig + 1)) := fun i => prodStepEquiv P b.1 (i, ℓ.castSucc)
      have hcs := finset_cauchy_schwarz Finset.univ
        (fun Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1 => Real.sqrt (pRaw Ri.1))
        (fun Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1 =>
          Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))
      have hl : (∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1,
          Real.sqrt (pRaw Ri.1) * (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))) =
          ∑ R, pRaw R * ∑ i, ordTerm R (idx i) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun R _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hpRaw.1 R)])
      have hr1 : (∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1, (Real.sqrt (pRaw Ri.1)) ^ 2) =
          (b.1 : ℝ) := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl (fun R _ => by
          rw [Finset.sum_congr rfl (fun _ _ => Real.sq_sqrt (hpRaw.1 R)),
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]),
          ← Finset.mul_sum, hpRaw.2, mul_one]
      have hr2 : (∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1,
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
        calc
          (∑ R, pRaw R * ∑ i, ordTerm R (idx i)) ^ 2
              ≤ (b.1 : ℝ) * ∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1,
                  (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2)) ^ 2 := hcs
          _ ≤ (b.1 : ℝ) * ((b.1 : ℝ) * u ^ 2) := mul_le_mul_of_nonneg_left hr2 hb_pos.le
          _ = ((b.1 : ℝ) * u) ^ 2 := by ring
      have hsqrt := Real.sqrt_le_sqrt hsq_bound
      have hl_nn : 0 ≤ ∑ R, pRaw R * ∑ i, ordTerm R (idx i) :=
        Finset.sum_nonneg (fun R _ => mul_nonneg (hpRaw.1 R)
          (Finset.sum_nonneg (fun i _ => (hordSq_le R (idx i)).1)))
      have hbu_nn : 0 ≤ (b.1 : ℝ) * u := mul_nonneg hb_pos.le hu0.le
      rwa [Real.sqrt_sq hl_nn, Real.sqrt_sq hbu_nn] at hsqrt
    have hord_tag_le : (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
        ordTerm R (prodStepEquiv P b.1 (i, Fin.last P.lSig))) ≤ (b.1 : ℝ) * u := by
      let idx : Fin b.1 → Fin (b.1 * (P.lSig + 1)) := fun i =>
        prodStepEquiv P b.1 (i, Fin.last P.lSig)
      have hcs := finset_cauchy_schwarz Finset.univ
        (fun Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1 => Real.sqrt (pRaw Ri.1))
        (fun Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1 =>
          Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))
      have hl : (∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1,
          Real.sqrt (pRaw Ri.1) * (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))) =
          ∑ R, pRaw R * ∑ i, ordTerm R (idx i) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun R _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hpRaw.1 R)])
      have hr1 : (∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1, (Real.sqrt (pRaw Ri.1)) ^ 2) =
          (b.1 : ℝ) := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl (fun R _ => by
          rw [Finset.sum_congr rfl (fun _ _ => Real.sq_sqrt (hpRaw.1 R)),
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]),
          ← Finset.mul_sum, hpRaw.2, mul_one]
      have hr2 : (∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1,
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
        calc
          (∑ R, pRaw R * ∑ i, ordTerm R (idx i)) ^ 2
              ≤ (b.1 : ℝ) * ∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1,
                  (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2)) ^ 2 := hcs
          _ ≤ (b.1 : ℝ) * ((b.1 : ℝ) * u ^ 2) := mul_le_mul_of_nonneg_left hr2 hb_pos.le
          _ = ((b.1 : ℝ) * u) ^ 2 := by ring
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
        have hstep_R : ∀ R, pRaw R * (∑ k : Fin (b.1 * (P.lSig + 1)), ordTerm R k) =
            (∑ ℓ : Fin P.lSig, pRaw R * ∑ i : Fin b.1,
              ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
            (pRaw R * ∑ i : Fin b.1,
              ordTerm R (prodStepEquiv P b.1 (i, Fin.last P.lSig))) := fun R => by
          rw [hR, mul_add]
          congr 1
          exact Finset.mul_sum _ _ _
        simp_rw [hstep_R, Finset.sum_add_distrib]
        congr 1; exact Finset.sum_comm
      rw [hsplit]
      have hsig_sum : (∑ ℓ : Fin P.lSig, ∑ R, pRaw R * ∑ i : Fin b.1,
          ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) ≤ (P.lSig : ℝ) * ((b.1 : ℝ) * u) := by
        calc
          _ ≤ ∑ _ℓ : Fin P.lSig, ((b.1 : ℝ) * u) := Finset.sum_le_sum (fun ℓ _ => hord_sig_le ℓ)
          _ = (P.lSig : ℝ) * ((b.1 : ℝ) * u) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hadd1 : ((P.lSig : ℝ) + 1) * ((b.1 : ℝ) * u) =
          (P.lSig : ℝ) * ((b.1 : ℝ) * u) + (b.1 : ℝ) * u := by ring
      linarith [hadd1]
    simp_rw [hR_rew]
    have h6_eq : ((P.lSig : ℝ) + 1) * ((b.1 : ℝ) * u) + (b.1 : ℝ) * u +
        4 * ((b.1 : ℝ) * u) = (b.1 : ℝ) * ((P.lSig : ℝ) + 6) * u := by ring
    linarith [hsum_le, hord_tot, hexc_tot, hmode_tot, h6_eq]
  -- Now prove (2) the upper bound on `shannonEntropy px`
  have hH_px_bound : ((b.1 : ℝ) * 4 * (P.kPow : ℝ) +
      ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * shannonEntropy (pFib R)) ≤
      (b.1 : ℝ) * log2 (P.M0 : ℝ) -
        permTestRa P * ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
          ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
        (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u := by
    have hsig_Z := permTest_gibbs_sig_prop P
    have hlogT : log2 (P.T_tag : ℝ) = 16 * ((P.B : ℝ) + 1) := by
      unfold CompilerParams.T_tag; rw [log2_two_pow]; push_cast; ring
    have hlogM0 : log2 (P.M0 : ℝ) =
        4 * (P.kPow : ℝ) + (P.lSig : ℝ) * (P.kPow : ℝ) + log2 (P.T_tag : ℝ) := by
      have hM0_nat : P.M0 = 2 ^ ((4 + P.lSig) * P.kPow) * P.T_tag := by
        unfold CompilerParams.M0 CompilerParams.q
        rw [← pow_mul, mul_comm P.kPow]
      have h1 : (P.M0 : ℝ) = ((2 ^ ((4 + P.lSig) * P.kPow) : ℕ) : ℝ) * (P.T_tag : ℝ) := by
        rw [hM0_nat, Nat.cast_mul]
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
        have hsum1 := (hsig_Z.1 ℓ).1.2
        rw [← Finset.add_sum_erase Finset.univ (gibbsSigProb P ℓ) (Finset.mem_univ e0)] at hsum1
        linarith
      rw [h1, Finset.mul_sum]
      rw [← Finset.add_sum_erase Finset.univ (fun e => gibbsSigProb P ℓ e * gibbsSigCost P ℓ e)
        (Finset.mem_univ e0)]
      have he0 : gibbsSigProb P ℓ e0 * gibbsSigCost P ℓ e0 = 0 := by
        simp [gibbsSigCost, e0]
      rw [he0, zero_add]
      refine Finset.sum_congr rfl (fun e he => ?_)
      have hne : e.1 ≠ 0 := fun h => (Finset.mem_erase.mp he).1 (Fin.ext h)
      unfold gibbsSigCost; simp only [hne, ↓reduceIte]; ring
    have hstep_H_bound : ∀ R (k : Fin (b.1 * (P.lSig + 1))) (y : ∀ j, stepAlpha P b.1 j),
        let p0 := stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
          (pFib R) k y
        let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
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
              have hm' : S_mask R ⟨k.1 / (P.lSig + 1),
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩ = true := hm
              have hs' : k.1 % (P.lSig + 1) < P.lSig := hs
              unfold tvDist idealFibStepMarg
              simp only [hm', ↓reduceIte, hs', ↓reduceDIte]
              exact congrArg ((1 / 2 : ℝ) * ·)
                (Fintype.sum_equiv e.symm _ _ (fun _ => by rw [Equiv.apply_symm_apply])).symm
            have hpt_tv : gibbsSigCenterProb P ℓ cStar cStar - p' cStar ≤
                tvDist p' (gibbsSigCenterProb P ℓ cStar) := by
              have h1 := (tvDist_pos_sum_eq hgb.1 hp').1
              have hle : gibbsSigCenterProb P ℓ cStar cStar - p' cStar ≤
                  max (gibbsSigCenterProb P ℓ cStar cStar - p' cStar) 0 := le_max_left _ _
              have hsum_le : max (gibbsSigCenterProb P ℓ cStar cStar - p' cStar) 0 ≤
                  ∑ x : Fin P.q, max (gibbsSigCenterProb P ℓ cStar x - p' x) 0 :=
                Finset.single_le_sum
                  (f := fun x : Fin P.q => max (gibbsSigCenterProb P ℓ cStar x - p' x) 0)
                  (fun x _ => le_max_right _ _) (Finset.mem_univ cStar)
              have hS_eq : (∑ x ∈ Finset.univ.filter (fun x : Fin P.q =>
                  p' x ≤ gibbsSigCenterProb P ℓ cStar x),
                  (gibbsSigCenterProb P ℓ cStar x - p' x)) =
                  ∑ x : Fin P.q, max (gibbsSigCenterProb P ℓ cStar x - p' x) 0 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl (fun x _ => by
                  by_cases h : p' x ≤ gibbsSigCenterProb P ℓ cStar x
                  · simp only [h, ↓reduceIte, max_eq_left (sub_nonneg.mpr h)]
                  · simp only [h, ↓reduceIte, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))])
              rw [hS_eq] at h1
              exact le_trans (le_trans hle hsum_le) (by rw [← h1, tvDist_symm])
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
            tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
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
          shannonEntropy (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib R) k y) := by
        rw [← hH_eq, ← hstep_eq, Fintype.sum_prod_type]
        have h1 : ∀ y₁, (∑ y₂, γp (y₁, y₂) * ∑ k, shannonEntropy
              (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) k y₁)) =
            pFib R y₁ * ∑ k, shannonEntropy (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
              (stepAlphaInhab P b.1) (pFib R) k y₁) := fun y₁ => by
          rw [← Finset.sum_mul]
          have hm1 : ∑ y₂, γp (y₁, y₂) = pFib R y₁ := by rw [← hγp.2.1]; rfl
          rw [hm1]
        rw [Finset.sum_congr rfl (fun y₁ _ => h1 y₁),
          Finset.sum_congr rfl (fun y₁ _ => Finset.mul_sum _ _ _)]
        exact Finset.sum_comm
      rw [hm_rew]
      have hsum_k : ∑ k : Fin (b.1 * (P.lSig + 1)), ∑ y, pFib R y *
          shannonEntropy (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
            (stepAlphaInhab P b.1) (pFib R) k y) ≤
          ∑ k : Fin (b.1 * (P.lSig + 1)), ∑ y, pFib R y *
            let i : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
            let s := k.1 % (P.lSig + 1)
            if hm : S_mask R i then
              if hs : s < P.lSig then
                log2 (gibbsSigZ P ⟨s, hs⟩) + ds_step ⟨s, hs⟩ +
                  (P.aSig s : ℝ) * tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                      (stepAlphaInhab P b.1) (pFib R) k y)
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
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
          let s' := k.1 % (P.lSig + 1)
          if hm : S_mask R i' then
            if hs : s' < P.lSig then
              log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                (P.aSig s' : ℝ) * tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                    (stepAlphaInhab P b.1) (pFib R) k y)
                  (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
            else log2 (P.T_tag : ℝ)
          else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
          (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) -
            (if S_mask R i then permTestRa P else 0) +
          ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
            (if S_mask R i then ∑ y, pFib R y *
              tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                  (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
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
              (Nat.lt_of_lt_of_eq (prodStepEquiv P b.1 (i, s)).2
                (Nat.mul_comm _ _))⟩ : Fin b.1) = i :=
          fun s => by ext; exact hk_div s
        rw [Fin.sum_univ_castSucc]
        by_cases hm : S_mask R i = true
        · have hhead : (∑ j : Fin P.lSig, ∑ y, pFib R y *
              let k := prodStepEquiv P b.1 (i, j.castSucc)
              let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
              let s' := k.1 % (P.lSig + 1)
              if hm' : S_mask R i' then
                if hs : s' < P.lSig then
                  log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                    (P.aSig s' : ℝ) * tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                        (stepAlphaInhab P b.1) (pFib R) k y)
                      (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
                else log2 (P.T_tag : ℝ)
              else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
              (∑ ℓ : Fin P.lSig, log2 (gibbsSigZ P ℓ)) + permTestDs P +
              ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ y, pFib R y *
                tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                    (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
                  (idealFibStepMarg P b.1 (S_mask R) (pFib R)
                    (prodStepEquiv P b.1 (i, ℓ.castSucc))) := by
            have hpt : ∀ j : Fin P.lSig, (∑ y, pFib R y *
                let k := prodStepEquiv P b.1 (i, j.castSucc)
                let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
                let s' := k.1 % (P.lSig + 1)
                if hm' : S_mask R i' then
                  if hs : s' < P.lSig then
                    log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                      (P.aSig s' : ℝ) * tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                          (stepAlphaInhab P b.1) (pFib R) k y)
                        (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
                  else log2 (P.T_tag : ℝ)
                else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
                log2 (gibbsSigZ P j) + ds_step j +
                  (P.aSig j.1 : ℝ) * ∑ y, pFib R y *
                    tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                        (stepAlphaInhab P b.1) (pFib R) (prodStepEquiv P b.1 (i, j.castSucc)) y)
                      (idealFibStepMarg P b.1 (S_mask R) (pFib R)
                        (prodStepEquiv P b.1 (i, j.castSucc))) := fun j => by
              dsimp only
              rw [hi_eq j.castSucc, hk_mod j.castSucc]
              simp only [hm, ↓reduceDIte, Fin.val_castSucc, j.2]
              rw [Finset.sum_congr rfl (fun y _ => mul_add (pFib R y)
                (log2 (gibbsSigZ P j) + ds_step j) ((P.aSig j.1 : ℝ) * tvDist
                  (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                    (pFib R) (prodStepEquiv P b.1 (i, j.castSucc)) y)
                  (idealFibStepMarg P b.1 (S_mask R) (pFib R)
                    (prodStepEquiv P b.1 (i, j.castSucc)))))]
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, (hpFib R).2, one_mul]
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun y _ => by ring)
            rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib,
              Finset.sum_add_distrib]
            rfl
          have hlast : (∑ y, pFib R y *
              let k := prodStepEquiv P b.1 (i, Fin.last P.lSig)
              let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
              let s' := k.1 % (P.lSig + 1)
              if hm' : S_mask R i' then
                if hs : s' < P.lSig then
                  log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                    (P.aSig s' : ℝ) * tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                        (stepAlphaInhab P b.1) (pFib R) k y)
                      (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
                else log2 (P.T_tag : ℝ)
              else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
              log2 (P.T_tag : ℝ) := by
            dsimp only
            rw [hi_eq (Fin.last P.lSig), hk_mod (Fin.last P.lSig)]
            simp only [hm, ↓reduceDIte, Fin.val_last, Nat.lt_irrefl, ← Finset.sum_mul,
              (hpFib R).2, one_mul]
          rw [hhead, hlast]
          simp only [hm, ↓reduceIte]
          linarith [hM0_sub_4k, hRa_eq]
        · have hmf : S_mask R i = false := Bool.eq_false_iff.mpr hm
          have hhead : (∑ j : Fin P.lSig, ∑ y, pFib R y *
              let k := prodStepEquiv P b.1 (i, j.castSucc)
              let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
              let s' := k.1 % (P.lSig + 1)
              if hm' : S_mask R i' then
                if hs : s' < P.lSig then
                  log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                    (P.aSig s' : ℝ) * tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                        (stepAlphaInhab P b.1) (pFib R) k y)
                      (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
                else log2 (P.T_tag : ℝ)
              else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
              (P.lSig : ℝ) * (P.kPow : ℝ) := by
            have hpt : ∀ j : Fin P.lSig, (∑ y, pFib R y *
                let k := prodStepEquiv P b.1 (i, j.castSucc)
                let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
                let s' := k.1 % (P.lSig + 1)
                if hm' : S_mask R i' then
                  if hs : s' < P.lSig then
                    log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                      (P.aSig s' : ℝ) * tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                          (stepAlphaInhab P b.1) (pFib R) k y)
                        (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
                  else log2 (P.T_tag : ℝ)
                else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
                (P.kPow : ℝ) :=
              fun j => by
                dsimp only; rw [hi_eq j.castSucc, hk_mod j.castSucc]
                simp only [hmf, Bool.false_eq_true, ↓reduceDIte, Fin.val_castSucc, j.2, ↓reduceIte,
                  ← Finset.sum_mul, (hpFib R).2, one_mul]
            rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
          have hlast : (∑ y, pFib R y *
              let k := prodStepEquiv P b.1 (i, Fin.last P.lSig)
              let i' : Fin b.1 := ⟨k.1 / (P.lSig + 1),
                  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (Nat.mul_comm _ _))⟩
              let s' := k.1 % (P.lSig + 1)
              if hm' : S_mask R i' then
                if hs : s' < P.lSig then
                  log2 (gibbsSigZ P ⟨s', hs⟩) + ds_step ⟨s', hs⟩ +
                    (P.aSig s' : ℝ) * tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1)
                        (stepAlphaInhab P b.1) (pFib R) k y)
                      (idealFibStepMarg P b.1 (S_mask R) (pFib R) k)
                else log2 (P.T_tag : ℝ)
              else (if s' < P.lSig then (P.kPow : ℝ) else log2 (P.T_tag : ℝ))) =
              log2 (P.T_tag : ℝ) := by
            dsimp only; rw [hi_eq (Fin.last P.lSig), hk_mod (Fin.last P.lSig)]
            simp only [hmf, Bool.false_eq_true, ↓reduceDIte, Fin.val_last, Nat.lt_irrefl,
              ↓reduceIte, ← Finset.sum_mul, (hpFib R).2, one_mul]
          rw [hhead, hlast]
          simp only [hmf, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero,
            sub_zero, add_zero]
          exact hM0_sub_4k.symm
      have hsum_ra : (∑ x : Fin b.1, if S_mask R x then permTestRa P else 0) =
          permTestRa P * ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)
      have hcomm : (∑ i : Fin b.1, ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) *
          (if S_mask R i then ∑ y, pFib R y *
            tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
              (idealFibStepMarg P b.1 (S_mask R) (pFib R)
                (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          else 0)) =
          ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
            (if S_mask R i then ∑ y, pFib R y *
              tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                  (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
                (idealFibStepMarg P b.1 (S_mask R) (pFib R)
                  (prodStepEquiv P b.1 (i, ℓ.castSucc)))
            else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun ℓ _ => (Finset.mul_sum _ _ _).symm)
      rw [Finset.sum_congr rfl (fun i _ => hrow_eq i), Finset.sum_add_distrib,
          Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_ra, hcomm]
    have hsum_R := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b.1 → Fin 4 → Fin P.q)))
      (fun R _ => mul_le_mul_of_nonneg_left (hH_R_bound R) (hpRaw.1 R))
    have hconst_R : ∑ R : Fin b.1 → Fin 4 → Fin P.q,
        pRaw R * ((b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ))) =
        (b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) := by
      rw [← Finset.sum_mul, hpRaw.2, one_mul]
    have hSa_sum : ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
          (if S_mask R i then ∑ y, pFib R y *
            tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
              (idealFibStepMarg P b.1 (S_mask R) (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          else 0) ≤
        (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u := by
      have htot_slack : (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
          ∑ k : Fin (b.1 * (P.lSig + 1)), stepSlack R k) ≤ (b.1 : ℝ) * u ^ 2 := by
        simp_rw [hstepSlack_sum]; exact hsl_bound
      have ha_le_Sa : ∀ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) ≤ (P.Sa : ℝ) := fun ℓ => by
        exact_mod_cast (show P.aSig ℓ.1 ≤ P.Sa from by
          unfold CompilerParams.Sa
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ℓ.2))
      have hSa_eq : ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) = (P.Sa : ℝ) := by
        unfold CompilerParams.Sa; rw [← Nat.cast_sum]
        exact congrArg (Nat.cast : ℕ → ℝ) (Fin.sum_univ_eq_sum_range P.aSig P.lSig)
      have hpt_tv : ∀ R (ℓ : Fin P.lSig) (i : Fin b.1), (if S_mask R i then ∑ y, pFib R y *
            tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
              (idealFibStepMarg P b.1 (S_mask R) (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          else 0) ≤ ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
            excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
            modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) := fun R ℓ i => by
        split_ifs
        · exact htv_pt_bound R _
        · exact add_nonneg (add_nonneg (hordSq_le R _).1 (hexc_le R _).1) (hmode_le R _).1
      have hsplit3 : (∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
          (if S_mask R i then ∑ y, pFib R y *
            tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
              (idealFibStepMarg P b.1 (S_mask R) (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)))
          else 0)) ≤
          (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ R, pRaw R * ∑ i : Fin b.1,
            ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
          (P.Sa : ℝ) * (∑ R, pRaw R * ∑ k, excTerm R k) +
          (P.Sa : ℝ) * (∑ R, pRaw R * ∑ k, modeTerm R k) := by
        have hstep1 : (∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
              (if S_mask R i then ∑ y, pFib R y *
                tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                    (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
                  (idealFibStepMarg P b.1 (S_mask R) (pFib R)
                    (prodStepEquiv P b.1 (i, ℓ.castSucc)))
              else 0)) ≤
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
          have hR_split : ∀ R,
              (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                (ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
                 excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
                 modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)))) =
              (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
              (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
              (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) := fun R => by
            simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
          have hR_mul : ∀ R,
              pRaw R * (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                (ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
                 excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) +
                 modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)))) =
              pRaw R * (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
              pRaw R * (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                excTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) +
              pRaw R * (∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                modeTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) := fun R => by
            rw [hR_split R, mul_add, mul_add]
          have hord_swap : (∑ R, pRaw R * ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) =
              ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ R, pRaw R * ∑ i : Fin b.1,
                ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc)) := by
            trans (∑ R, ∑ ℓ : Fin P.lSig, pRaw R * ((P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
                ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))))
            · refine Finset.sum_congr rfl (fun R _ => Finset.mul_sum _ _ _)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun ℓ _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun R _ => by ring)
          simp_rw [hR_mul, Finset.sum_add_distrib]
          rw [hord_swap]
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
                  rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type]
                  conv_lhs => rw [Finset.sum_comm]
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  rw [Fin.sum_univ_castSucc]
                  exact le_add_of_nonneg_right (hexc_le R _).1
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
                  rw [← Equiv.sum_comp (prodStepEquiv P b.1), Fintype.sum_prod_type]
                  conv_lhs => rw [Finset.sum_comm]
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  rw [Fin.sum_univ_castSucc]
                  exact le_add_of_nonneg_right (hmode_le R _).1
        linarith [hstep1, hstep2, he_bnd, hm_bnd]
      have hord_sig_le : ∀ ℓ : Fin P.lSig,
          (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ i : Fin b.1,
            ordTerm R (prodStepEquiv P b.1 (i, ℓ.castSucc))) ≤ (b.1 : ℝ) * u := by
        intro ℓ
        let idx : Fin b.1 → Fin (b.1 * (P.lSig + 1)) := fun i => prodStepEquiv P b.1 (i, ℓ.castSucc)
        have hcs := finset_cauchy_schwarz Finset.univ
          (fun Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1 => Real.sqrt (pRaw Ri.1))
          (fun Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1 =>
            Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))
        have hl : (∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1,
            Real.sqrt (pRaw Ri.1) * (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2))) =
            ∑ R, pRaw R * ∑ i, ordTerm R (idx i) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun R _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by
            rw [← mul_assoc, Real.mul_self_sqrt (hpRaw.1 R)])
        have hr1 : (∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1, (Real.sqrt (pRaw Ri.1)) ^ 2) =
            (b.1 : ℝ) := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_congr rfl (fun R _ => by
            rw [Finset.sum_congr rfl (fun _ _ => Real.sq_sqrt (hpRaw.1 R)),
              Finset.sum_const, Finset.card_fin, nsmul_eq_mul]),
            ← Finset.mul_sum, hpRaw.2, mul_one]
        have hr2 : (∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1,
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
              have h3 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b.1)))
                (fun i _ => (hordSq_le R (idx i)).2)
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
          calc
            (∑ R, pRaw R * ∑ i, ordTerm R (idx i)) ^ 2
                ≤ (b.1 : ℝ) * ∑ Ri : (Fin b.1 → Fin 4 → Fin P.q) × Fin b.1,
                    (Real.sqrt (pRaw Ri.1) * ordTerm Ri.1 (idx Ri.2)) ^ 2 := hcs
            _ ≤ (b.1 : ℝ) * ((b.1 : ℝ) * u ^ 2) := mul_le_mul_of_nonneg_left hr2 hb_pos.le
            _ = ((b.1 : ℝ) * u) ^ 2 := by ring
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
          _ = (P.Sa : ℝ) * ((b.1 : ℝ) * u) := by rw [← Finset.sum_mul, hSa_eq]
      have hexc_tot : (∑ R, pRaw R * ∑ k, excTerm R k) ≤ (b.1 : ℝ) * u := by
        have h1 : (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ k, excTerm R k) ≤
            ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R * ∑ k, stepSlack R k :=
          Finset.sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun k _ => (hexc_le R k).2)) (hpRaw.1 R))
        have hu_sq : u ^ 2 ≤ u := calc
          u ^ 2 = u * u := sq u
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right hu1 hu0.le
          _ = u := one_mul u
        have hbu : (b.1 : ℝ) * u ^ 2 ≤ (b.1 : ℝ) * u :=
          mul_le_mul_of_nonneg_left hu_sq hb_pos.le
        exact le_trans h1 (le_trans htot_slack hbu)
      have hmode_tot : (∑ R, pRaw R * ∑ k, modeTerm R k) ≤ 4 * ((b.1 : ℝ) * u) := by
        have h1 : (∑ R, pRaw R * ∑ k, modeTerm R k) ≤
            4 * ∑ R, pRaw R * ∑ k, stepSlack R k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun R _ => ?_)
          have h2 : ∑ k, modeTerm R k ≤ 4 * ∑ k, stepSlack R k := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun k _ => (hmode_le R k).2)
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left h2 (hpRaw.1 R)
        have hu_sq : u ^ 2 ≤ u := calc
          u ^ 2 = u * u := sq u
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right hu1 hu0.le
          _ = u := one_mul u
        have hbu : (b.1 : ℝ) * u ^ 2 ≤ (b.1 : ℝ) * u :=
          mul_le_mul_of_nonneg_left hu_sq hb_pos.le
        exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans htot_slack hbu) (by norm_num))
      have h1_le_l : (1 : ℝ) ≤ (P.lSig : ℝ) := by exact_mod_cast P.lSig_pos
      have h6_le : 6 * ((P.Sa : ℝ) * ((b.1 : ℝ) * u)) ≤
          (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u := by
        have hpos : 0 ≤ (P.Sa : ℝ) * ((b.1 : ℝ) * u) := by positivity
        have h6_le_l5 : (6 : ℝ) ≤ (P.lSig : ℝ) + 5 := by linarith
        calc
          6 * ((P.Sa : ℝ) * ((b.1 : ℝ) * u))
              ≤ ((P.lSig : ℝ) + 5) * ((P.Sa : ℝ) * ((b.1 : ℝ) * u)) :=
                mul_le_mul_of_nonneg_right h6_le_l5 hpos
          _ = (b.1 : ℝ) * (P.Sa : ℝ) * ((P.lSig : ℝ) + 5) * u := by ring
      have hSa_nn : 0 ≤ (P.Sa : ℝ) := Nat.cast_nonneg _
      have h4_eq : (P.Sa : ℝ) * (4 * ((b.1 : ℝ) * u)) =
          4 * ((P.Sa : ℝ) * ((b.1 : ℝ) * u)) := by ring
      linarith [hsplit3, hord_Sa, mul_le_mul_of_nonneg_left hexc_tot hSa_nn,
        mul_le_mul_of_nonneg_left hmode_tot hSa_nn, h4_eq, h6_le]
    have hRa_sum : (∑ R : Fin b.1 → Fin 4 → Fin P.q,
        pRaw R * (permTestRa P * ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0))) =
        permTestRa P * ∑ R : Fin b.1 → Fin 4 → Fin P.q,
          pRaw R * ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun R _ => by ring)
    have hb_dist : (b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) =
        (b.1 : ℝ) * log2 (P.M0 : ℝ) - (b.1 : ℝ) * 4 * (P.kPow : ℝ) := by ring
    have hsum_R_rew : (∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
        (((b.1 : ℝ) * (log2 (P.M0 : ℝ) - 4 * (P.kPow : ℝ)) -
          permTestRa P * ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0)) +
          ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
            (if S_mask R i then ∑ y, pFib R y *
              tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                  (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
                (idealFibStepMarg P b.1 (S_mask R) (pFib R)
                  (prodStepEquiv P b.1 (i, ℓ.castSucc)))
            else 0))) =
        (b.1 : ℝ) * log2 (P.M0 : ℝ) - (b.1 : ℝ) * 4 * (P.kPow : ℝ) -
          permTestRa P * ∑ R : Fin b.1 → Fin 4 → Fin P.q,
            pRaw R * ∑ i : Fin b.1, (if S_mask R i then (1 : ℝ) else 0) +
          ∑ R : Fin b.1 → Fin 4 → Fin P.q, pRaw R *
            ∑ ℓ : Fin P.lSig, (P.aSig ℓ.1 : ℝ) * ∑ i : Fin b.1,
              (if S_mask R i then ∑ y, pFib R y *
                tvDist (stepCondAt (b.1 * (P.lSig + 1)) (stepAlpha P b.1) (stepAlphaInhab P b.1)
                    (pFib R) (prodStepEquiv P b.1 (i, ℓ.castSucc)) y)
                  (idealFibStepMarg P b.1 (S_mask R) (pFib R)
                    (prodStepEquiv P b.1 (i, ℓ.castSucc)))
              else 0) := by
      rw [Finset.sum_congr rfl (fun R _ => by rw [mul_add, mul_sub])]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hconst_R, hRa_sum, hb_dist]
    rw [hsum_R_rew] at hsum_R
    linarith
  exact ⟨hfib_hamming, hH_px_bound⟩

noncomputable def permTestDeltaL (P : CompilerParams) (ℓ : Fin P.lSig) : ℝ :=
  have hq : 0 < P.q := lt_of_lt_of_le (by norm_num) P.q_ge_32
  1 - gibbsSigProb P ℓ ⟨0, hq⟩

end OneRoleCoupling

end UMT2
