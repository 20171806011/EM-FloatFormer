module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# UMT-1 Core Foundations (`UMT1.Basic`)

Shared probability, information-theoretic, convex-analytic, query-tree, editing, and
rational/Taylor enclosure primitives and proved inequalities for the entire `UMT1` monograph
formalization (`Lean 4.36.0` + `Mathlib v4.36.0`).

All theorems depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`
(or `[]`), with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and
zero linter warnings under `weak.linter.mathlibStandardSet = true`.
-/

@[expose] public section

namespace UMT1

open scoped BigOperators

/-! ## Section 1: Finite Probability Distributions & Information Theory Primitives -/

section InfoPrimitives

/-- Finite probability distribution on a Fintype `α`. -/
structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : ∑ x : α, prob x = 1

/-- Discrete Shannon entropy `H(p) = - ∑ x, p x * Real.log (p x)` (with `0 * log 0 = 0` in Mathlib). -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ x : α, p x * Real.log (p x)

/-- Discrete KL divergence `D(p ‖ q) = ∑ x, p x * Real.log (p x / q x)`. -/
noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, p x * Real.log (p x / q x)

/-- Discrete cross-entropy `CE(p ‖ q) = - ∑ x, p x * Real.log (q x)`. -/
noncomputable def crossEntropy {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  - ∑ x : α, p x * Real.log (q x)

/-- Total variation distance `‖p - q‖_TV = (1/2) * ∑ x, |p x - q x|`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |p x - q x|

/-- Binary natural-log entropy `h(x) = -x * log x - (1 - x) * log (1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- Binary entropy derivative `h'(a) = log ((1 - a) / a)`. -/
noncomputable def binEntDeriv (a : ℝ) : ℝ :=
  Real.log ((1 - a) / a)

/-- Binary cross-entropy `CE(p ‖ a) = -p * log a - (1 - p) * log (1 - a)`. -/
noncomputable def binCrossEnt (p a : ℝ) : ℝ :=
  -p * Real.log a - (1 - p) * Real.log (1 - a)

/-- Binary KL divergence `d(p ‖ q) = p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`. -/
noncomputable def binKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Binary signed-bias capacity `Φ(x) = log 2 - binEnt ((1 + x) / 2)` for `x ∈ [-1, 1]`. -/
noncomputable def phiCap (x : ℝ) : ℝ :=
  Real.log 2 - binEnt ((1 + x) / 2)

/-- Binary signed-bias capacity derivative `Φ'(x) = (1/2) * log ((1 + x) / (1 - x)) = atanh x`. -/
noncomputable def phiCapDeriv (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))

/-- Binary signed-bias capacity second derivative `Φ''(x) = 1 / (1 - x^2)`. -/
noncomputable def phiCapSecondDeriv (x : ℝ) : ℝ :=
  1 / (1 - x ^ 2)

/-- Mutual information `I(X; Y)` of a joint distribution `pXY : α × β → ℝ`. -/
noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β] (pXY : α × β → ℝ) : ℝ :=
  let pX : α → ℝ := fun a => ∑ b : β, pXY (a, b)
  let pY : β → ℝ := fun b => ∑ a : α, pXY (a, b)
  ∑ ab : α × β, pXY ab * Real.log (pXY ab / (pX ab.1 * pY ab.2))

/-- Conditional total correlation on a product space `Y₁ × Y₂` given `T`:
`∑ t, pT t * D(pXY t ‖ pY₁(t) ⊗ pY₂(t))` computed from actual marginals. -/
noncomputable def condTotalCorr {T Y₁ Y₂ : Type*} [Fintype T] [Fintype Y₁] [Fintype Y₂]
    (pT : T → ℝ) (pXY : T → Y₁ × Y₂ → ℝ) : ℝ :=
  ∑ t : T,
    let pX : Y₁ → ℝ := fun y1 => ∑ y2 : Y₂, pXY t (y1, y2)
    let pY : Y₂ → ℝ := fun y2 => ∑ y1 : Y₁, pXY t (y1, y2)
    pT t * klDiv (pXY t) (fun y => pX y.1 * pY y.2)

/-- Conditional total correlation of a `d`-column joint law on `(Fin d → Y)` given `T`. -/
open Classical in
noncomputable def condTotalCorrFin {T Y : Type*} [Fintype T] [Fintype Y] {d : ℕ}
    (pT : T → ℝ) (pVec : T → (Fin d → Y) → ℝ)
    (marg : T → (i : Fin d) → Y → ℝ)
    (_hmarg : ∀ t i y, marg t i y = ∑ v : {v : Fin d → Y // v i = y}, pVec t v.1) : ℝ :=
  ∑ t : T, pT t * klDiv (pVec t) (fun v => ∏ i : Fin d, marg t i (v i))

@[simp]
lemma binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

@[simp]
lemma binEnt_one : binEnt 1 = 0 := by
  simp [binEnt]

@[simp]
lemma binEnt_half : binEnt (1 / 2) = Real.log 2 := by
  unfold binEnt
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h1, one_div, Real.log_inv]
  ring

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  unfold binEnt
  have h : 1 - (1 - x) = x := by ring
  rw [h]
  ring

lemma binEnt_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEnt x := by
  unfold binEnt
  have h1 : 0 ≤ -x * Real.log x := by
    have hle : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
    nlinarith
  have h2 : 0 ≤ -(1 - x) * Real.log (1 - x) := by
    have hle : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    nlinarith
  linarith

@[simp]
lemma phiCap_zero : phiCap 0 = 0 := by
  unfold phiCap
  have h : (1 + (0 : ℝ)) / 2 = 1 / 2 := by ring
  rw [h, binEnt_half, sub_self]

@[simp]
lemma phiCap_one : phiCap 1 = Real.log 2 := by
  unfold phiCap
  have h : (1 + (1 : ℝ)) / 2 = 1 := by ring
  rw [h, binEnt_one, sub_zero]

@[simp]
lemma phiCap_neg_one : phiCap (-1) = Real.log 2 := by
  unfold phiCap
  have h : (1 + (-1 : ℝ)) / 2 = 0 := by ring
  rw [h, binEnt_zero, sub_zero]

lemma phiCap_even (x : ℝ) : phiCap (-x) = phiCap x := by
  unfold phiCap
  have h : (1 + -x) / 2 = 1 - (1 + x) / 2 := by ring
  rw [h, binEnt_symm]

end InfoPrimitives

/-! ## Section 2: Canonical UMT-1 Master Object Structures -/

section MasterStructures

/-- Bayes posterior splitting / plausibility condition: `∑ j, w j * post j = prior`. -/
structure BayesSplit (T J : Type*) [Fintype T] [Fintype J] where
  prior : FinDist T
  weight : FinDist J
  post : J → FinDist T
  bayes_plausible : ∀ t : T, ∑ j : J, weight.prob j * (post j).prob t = prior.prob t

/-- Generic archive specification `R = (enc, dec0, M_lbl)` (M1/M2). -/
structure Archive (O R_tape M_lbl Out : Type*) [Fintype M_lbl] where
  enc : O → R_tape → M_lbl
  dec0 : M_lbl → R_tape → Out

/-- Derived per-symbol archive rate `r(n) = log |M_lbl| / n` (non-bypassable cardinality rate). -/
noncomputable def Archive.rateNats {O R_tape M_lbl Out : Type*} [Fintype M_lbl]
    (_arch : Archive O R_tape M_lbl Out) (n : ℕ) : ℝ :=
  Real.log (Fintype.card M_lbl : ℝ) / (n : ℝ)

/-- Posterior menu of admissible local `(posterior, costVector)` pairs (GE2). -/
structure PosteriorMenu (T Idx : Type*) [Fintype T] [Fintype Idx] (dCost : ℕ) where
  post : Idx → FinDist T
  cost : Idx → Fin dCost → ℝ
  cost_nonneg : ∀ ω j, 0 ≤ cost ω j

/-- Protected linear edit request `(H, A, ρ_edit)` (ED1/SL1). -/
structure EditRequest (D mProt mTar : ℕ) where
  H_prot : Matrix (Fin mProt) (Fin D) ℝ
  A_tar : Matrix (Fin mTar) (Fin D) ℝ
  rhoEdit : ℝ
  rhoEdit_nonneg : 0 ≤ rhoEdit

/-- Group action specification `(G, X, Y)` for equivariance & orbit quotients (M1/EQ1). -/
structure SymmetryAction (G X Y : Type*) [Group G] where
  actX : G → X → X
  actY : G → Y → Y
  actX_one : ∀ x, actX 1 x = x
  actX_mul : ∀ g h x, actX (g * h) x = actX g (actX h x)
  actY_one : ∀ y, actY 1 y = y
  actY_mul : ∀ g h y, actY (g * h) y = actY g (actY h y)

/-- Adaptive query tree & worst-case depth (BK1/AR1/SC1). -/
inductive AdaptiveQueryTree (Idx Obs Out : Type*) : Type _
  | leaf (out : Out) : AdaptiveQueryTree Idx Obs Out
  | branch (coord : Idx) (next : Obs → AdaptiveQueryTree Idx Obs Out) : AdaptiveQueryTree Idx Obs Out

/-- Evaluate an adaptive query tree along an observation oracle `o : Idx → Obs`. -/
def AdaptiveQueryTree.eval {Idx Obs Out : Type*} :
    AdaptiveQueryTree Idx Obs Out → (Idx → Obs) → Out
  | .leaf y, _ => y
  | .branch idx next, o => (next (o idx)).eval o

/-- Sequence of queried coordinates along a realized observation stream `ω : ℕ → Obs`. -/
def AdaptiveQueryTree.traceCoords {Idx Obs Out : Type*} :
    AdaptiveQueryTree Idx Obs Out → (ℕ → Obs) → List Idx
  | .leaf _, _ => []
  | .branch idx next, ω => idx :: (next (ω 0)).traceCoords (fun n => ω (n + 1))

/-- Worst-case depth of an adaptive query tree over a finite nonempty observation alphabet. -/
def AdaptiveQueryTree.depth {Idx Obs Out : Type*} [Fintype Obs] [Nonempty Obs] :
    AdaptiveQueryTree Idx Obs Out → ℕ
  | .leaf _ => 0
  | .branch _ next => 1 + Finset.univ.sup (fun o : Obs => (next o).depth)

lemma traceCoords_length_le_depth {Idx Obs Out : Type*} [Fintype Obs] [Nonempty Obs] :
    ∀ (t : AdaptiveQueryTree Idx Obs Out) (ω : ℕ → Obs), (t.traceCoords ω).length ≤ t.depth
  | .leaf _, _ => by simp [AdaptiveQueryTree.traceCoords, AdaptiveQueryTree.depth]
  | .branch _ next, ω => by
      simp only [AdaptiveQueryTree.traceCoords, AdaptiveQueryTree.depth, List.length_cons]
      have hsub := traceCoords_length_le_depth (next (ω 0)) (fun n => ω (n + 1))
      have hsup : (next (ω 0)).depth ≤ Finset.univ.sup (fun o : Obs => (next o).depth) :=
        Finset.le_sup (f := fun o : Obs => (next o).depth) (Finset.mem_univ (ω 0))
      omega

/-- Clipped quadratic edit gain `h_λ(x) = x^2 - (|x| - λ)_+^2` and residual `ψ_λ(x) = 1 - h_λ(|x|)`. -/
noncomputable def clippedQuadGain (lam x : ℝ) : ℝ :=
  x ^ 2 - (max 0 (|x| - lam)) ^ 2

noncomputable def clippedQuadLoss (lam x : ℝ) : ℝ :=
  1 - x ^ 2 + (max 0 (|x| - lam)) ^ 2

lemma clippedQuadGain_add_loss (lam x : ℝ) :
    clippedQuadGain lam x + clippedQuadLoss lam x = 1 := by
  unfold clippedQuadGain clippedQuadLoss
  ring

end MasterStructures

/-! ## Section 3: Core Information-Theoretic Inequalities -/

section CoreInequalities

/-- 1. Fundamental pointwise Gibbs inequality: if `0 ≤ p`, `0 ≤ q`, and `q = 0 → p = 0`, then
`p - q ≤ p * Real.log (p / q)`. -/
theorem pointwise_kl_sub_bound (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    p - q ≤ p * Real.log (p / q) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [hq]
  · have hq_ne : q ≠ 0 := fun h0 => absurd (hac h0) hp_pos.ne'
    have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq_ne)
    have hratio : 0 < q / p := div_pos hq_pos hp_pos
    have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos hratio
    have hmul : p * Real.log (q / p) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left hlog hp
    have hsimp : p * (q / p - 1) = q - p := by
      field_simp [hp_pos.ne']
    have hinv : Real.log (q / p) = -Real.log (p / q) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hmul
    linarith

/-- Finite-set Gibbs nonnegativity of KL divergence. -/
theorem kl_nonneg_finset {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i)
    (hq : ∀ i ∈ S, 0 ≤ q i)
    (hac : ∀ i ∈ S, q i = 0 → p i = 0)
    (hmass : ∑ i ∈ S, p i = ∑ i ∈ S, q i) :
    0 ≤ ∑ i ∈ S, p i * Real.log (p i / q i) := by
  have hterm : ∀ i ∈ S, p i - q i ≤ p i * Real.log (p i / q i) :=
    fun i hi => pointwise_kl_sub_bound (p i) (q i) (hp i hi) (hq i hi) (hac i hi)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, hmass, sub_self] at hsum
  exact hsum

/-- 2. Nonnegativity of discrete KL divergence `0 ≤ klDiv p q` for equal-mass measures. -/
theorem klDiv_nonneg {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x)
    (hac : ∀ x, q x = 0 → p x = 0)
    (hmass : ∑ x : α, p x = ∑ x : α, q x) :
    0 ≤ klDiv p q :=
  kl_nonneg_finset Finset.univ p q (fun x _ => hp x) (fun x _ => hq x)
    (fun x _ => hac x) hmass

lemma klDiv_finDist_nonneg {α : Type*} [Fintype α] (p q : FinDist α)
    (hac : ∀ x, q.prob x = 0 → p.prob x = 0) :
    0 ≤ klDiv p.prob q.prob :=
  klDiv_nonneg p.prob q.prob p.nonneg q.nonneg hac (by rw [p.sum_one, q.sum_one])

/-- 3. Equality condition for discrete KL divergence: `klDiv p q = 0 ↔ ∀ x, p x = q x`. -/
theorem klDiv_eq_zero_iff {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x)
    (hac : ∀ x, q x = 0 → p x = 0)
    (hmass : ∑ x : α, p x = ∑ x : α, q x) :
    klDiv p q = 0 ↔ ∀ x, p x = q x := by
  constructor
  · intro hkl x
    let g : α → ℝ := fun y => p y * Real.log (p y / q y) - (p y - q y)
    have hg_nn : ∀ y ∈ (Finset.univ : Finset α), 0 ≤ g y := fun y _ =>
      sub_nonneg.mpr (pointwise_kl_sub_bound (p y) (q y) (hp y) (hq y) (hac y))
    have hg_sum : ∑ y : α, g y = 0 := by
      simp only [g, Finset.sum_sub_distrib]
      change klDiv p q - (∑ y : α, p y - ∑ y : α, q y) = 0
      rw [hkl, hmass, sub_self, sub_self]
    have hg0 : ∀ y ∈ (Finset.univ : Finset α), g y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hg_nn).mp hg_sum
    have hgx : p x * Real.log (p x / q x) = p x - q x :=
      sub_eq_zero.mp (hg0 x (Finset.mem_univ x))
    by_contra hne
    rcases eq_or_lt_of_le (hp x) with hp0 | hp_pos
    · rw [← hp0, zero_mul, zero_sub] at hgx
      have hq0 : q x = 0 := by linarith
      exact hne (by rw [← hp0, hq0])
    · have hq_ne : q x ≠ 0 := fun h0 => absurd (hac x h0) hp_pos.ne'
      have hq_pos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hq_ne)
      have hratio_pos : 0 < q x / p x := div_pos hq_pos hp_pos
      have hratio_ne : q x / p x ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq hp_pos.ne').mp h1).symm
      have hlt : Real.log (q x / p x) < q x / p x - 1 :=
        Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
      have hmul : p x * Real.log (q x / p x) < p x * (q x / p x - 1) :=
        mul_lt_mul_of_pos_left hlt hp_pos
      have hsimp : p x * (q x / p x - 1) = q x - p x := by
        field_simp [hp_pos.ne']
      have hinv : Real.log (q x / p x) = -Real.log (p x / q x) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv, mul_neg, hsimp] at hmul
      linarith
  · intro heq
    unfold klDiv
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [← heq x]
    rcases eq_or_ne (p x) 0 with hp0 | hp_ne
    · simp [hp0]
    · rw [div_self hp_ne, Real.log_one, mul_zero]

/-- 4. Log-sum inequality on a `Finset`:
`A * log (A / B) ≤ ∑ i ∈ S, a i * log (a i / b i)` where `A = ∑ a`, `B = ∑ b`. -/
theorem log_sum_ineq {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i)
    (hb : ∀ i ∈ S, 0 ≤ b i)
    (hac : ∀ i ∈ S, b i = 0 → a i = 0) :
    (∑ i ∈ S, a i) * Real.log ((∑ i ∈ S, a i) / (∑ i ∈ S, b i)) ≤
      ∑ i ∈ S, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ S, a i
  set B := ∑ i ∈ S, b i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg ha
  have hB_nn : 0 ≤ B := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have ha_zero : ∀ i ∈ S, a i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    have hrhs : ∑ i ∈ S, a i * Real.log (a i / b i) = 0 :=
      Finset.sum_eq_zero (fun i hi => by simp [ha_zero i hi])
    rw [← hA0, zero_mul, hrhs]
  · have hB_pos : 0 < B := by
      by_contra hle
      have hB0 : B = 0 := le_antisymm (le_of_not_gt hle) hB_nn
      have hb_zero : ∀ i ∈ S, b i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0
      have hA0 : A = 0 := Finset.sum_eq_zero (fun i hi => hac i hi (hb_zero i hi))
      linarith
    have hterm : ∀ i ∈ S,
        a i * Real.log (A / B) + (a i - (A / B) * b i) ≤ a i * Real.log (a i / b i) := by
      intro i hi
      have hai : 0 ≤ a i := ha i hi
      have hbi : 0 ≤ b i := hb i hi
      rcases eq_or_lt_of_le hai with hai0 | hai_pos
      · rw [← hai0, zero_mul, zero_mul, zero_sub]
        have hnonneg : 0 ≤ (A / B) * b i := mul_nonneg (div_nonneg hA_pos.le hB_pos.le) hbi
        linarith
      · have hbi_ne : b i ≠ 0 := fun h0 => absurd (hac i hi h0) hai_pos.ne'
        have hbi_pos : 0 < b i := lt_of_le_of_ne hbi (Ne.symm hbi_ne)
        have hscaled := pointwise_kl_sub_bound (a i) (b i * (A / B)) hai
          (mul_nonneg hbi (div_nonneg hA_pos.le hB_pos.le))
          (fun h => by
            rcases mul_eq_zero.mp h with hb0 | hr0
            · exact hac i hi hb0
            · have hA0 : A = 0 := (div_eq_zero_iff.mp hr0).resolve_right hB_pos.ne'
              linarith)
        have hlog_eq : Real.log (a i / (b i * (A / B))) =
            Real.log (a i / b i) - Real.log (A / B) := by
          have hid : a i / (b i * (A / B)) = (a i / b i) / (A / B) := by
            field_simp [hbi_pos.ne', hB_pos.ne', hA_pos.ne']
          rw [hid, Real.log_div (div_pos hai_pos hbi_pos).ne' (div_pos hA_pos hB_pos).ne']
        rw [hlog_eq, mul_sub] at hscaled
        linarith
    have hsum_terms := Finset.sum_le_sum hterm
    have hleft1 : ∑ i ∈ S, a i * Real.log (A / B) = A * Real.log (A / B) := by
      rw [← Finset.sum_mul]
    have hleft2 : ∑ i ∈ S, (a i - (A / B) * b i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change A - (A / B) * B = 0
      rw [div_mul_cancel₀ _ hB_pos.ne', sub_self]
    rw [Finset.sum_add_distrib, hleft1, hleft2, add_zero] at hsum_terms
    exact hsum_terms

/-- 5a. Discrete Data Processing Inequality (DPI) on arbitrary finite sets under a deterministic
post-processing map `φ : Z → W`. -/
theorem budgeted_tree_data_processing {Z W : Type*} [DecidableEq W]
    (S : Finset Z) (T : Finset W) (φ : Z → W)
    (hmap : ∀ z ∈ S, φ z ∈ T)
    (p q : Z → ℝ)
    (hp : ∀ z ∈ S, 0 ≤ p z)
    (hq : ∀ z ∈ S, 0 ≤ q z)
    (hac : ∀ z ∈ S, q z = 0 → p z = 0) :
    let p' := fun w : W => ∑ z ∈ S with φ z = w, p z
    let q' := fun w : W => ∑ z ∈ S with φ z = w, q z
    ∑ w ∈ T, p' w * Real.log (p' w / q' w) ≤ ∑ z ∈ S, p z * Real.log (p z / q z) := by
  dsimp only
  set p' := fun w : W => ∑ z ∈ S with φ z = w, p z
  set q' := fun w : W => ∑ z ∈ S with φ z = w, q z
  have hfiber : ∀ w ∈ T,
      p' w * Real.log (p' w / q' w) ≤
        ∑ z ∈ S with φ z = w, p z * Real.log (p z / q z) := by
    intro w _hw
    exact log_sum_ineq (S.filter (fun z => φ z = w)) p q
      (fun z hz => hp z (Finset.mem_filter.mp hz).1)
      (fun z hz => hq z (Finset.mem_filter.mp hz).1)
      (fun z hz => hac z (Finset.mem_filter.mp hz).1)
  calc
    ∑ w ∈ T, p' w * Real.log (p' w / q' w)
        ≤ ∑ w ∈ T, ∑ z ∈ S with φ z = w, p z * Real.log (p z / q z) :=
          Finset.sum_le_sum hfiber
    _ = ∑ z ∈ S, p z * Real.log (p z / q z) :=
          Finset.sum_fiberwise_of_maps_to (fun z hz => hmap z hz)
            (fun z => p z * Real.log (p z / q z))

/-- 5b. Canonical `Fintype` Data Processing Inequality `klDiv (pushforward φ p) (pushforward φ q) ≤ klDiv p q`. -/
theorem data_processing_ineq {Z W : Type*} [Fintype Z] [Fintype W] [DecidableEq W]
    (φ : Z → W) (p q : Z → ℝ)
    (hp : ∀ z, 0 ≤ p z)
    (hq : ∀ z, 0 ≤ q z)
    (hac : ∀ z, q z = 0 → p z = 0) :
    let p' := fun w : W => ∑ z : Z with φ z = w, p z
    let q' := fun w : W => ∑ z : Z with φ z = w, q z
    klDiv p' q' ≤ klDiv p q :=
  budgeted_tree_data_processing Finset.univ Finset.univ φ
    (fun z _ => Finset.mem_univ (φ z)) p q (fun z _ => hp z) (fun z _ => hq z) (fun z _ => hac z)

/-- 6. Binary cross-entropy affine tangent identity:
`binCrossEnt p a = binEnt a + binEntDeriv a * (p - a)`. -/
theorem binCrossEnt_affine (p a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    binCrossEnt p a = binEnt a + binEntDeriv a * (p - a) := by
  unfold binCrossEnt binEnt binEntDeriv
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  rw [Real.log_div h1a.ne' ha0.ne']
  ring

private lemma binKL_eq_smooth (p x : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx0 : 0 < x) (hx1 : x < 1) :
    binKL p x =
      -p * Real.log x - (1 - p) * Real.log (1 - x) +
        (p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  unfold binKL
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have ht1 : p * Real.log (p / x) = p * Real.log p - p * Real.log x := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · rw [Real.log_div hp_pos.ne' hx0.ne']
      ring
  have ht2 : (1 - p) * Real.log ((1 - p) / (1 - x)) =
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - x) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hp1) with h1p0 | h1p_pos
    · have hp_eq : p = 1 := by linarith
      rw [hp_eq]
      simp
    · rw [Real.log_div h1p_pos.ne' h1x.ne']
      ring
  rw [ht1, ht2]
  ring

private lemma hasDerivAt_binKL_smooth_sub (p x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt
      (fun y : ℝ =>
        (-p * Real.log y - (1 - p) * Real.log (1 - y) +
          (p * Real.log p + (1 - p) * Real.log (1 - p))) - 2 * (p - y) ^ 2)
      ((x - p) * (2 * x - 1) ^ 2 / (x * (1 - x))) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1 : HasDerivAt (fun y : ℝ => -p * Real.log y) (-p / x) x := by
    exact ((Real.hasDerivAt_log hx0.ne').const_mul (-p)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ => (1 - p) * Real.log (1 - y)) (-(1 - p) / (1 - x)) x := by
    have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact ((hsub.log h1x.ne').const_mul (1 - p)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun _ : ℝ => p * Real.log p + (1 - p) * Real.log (1 - p)) 0 x :=
    hasDerivAt_const x _
  have h4 : HasDerivAt (fun y : ℝ => 2 * (p - y) ^ 2) (-4 * (p - x)) x := by
    have hsub : HasDerivAt (fun y : ℝ => p - y) (-1) x :=
      ((hasDerivAt_id x).const_sub p).congr_deriv (by ring)
    exact ((hsub.pow 2).const_mul 2).congr_deriv (by ring)
  refine (((h1.sub h2).add h3).sub h4).congr_deriv ?_
  field_simp [hx0.ne', h1x.ne']
  ring

private lemma neg_log_one_sub_ge_two_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    2 * q ^ 2 ≤ -Real.log (1 - q) := by
  let g : ℝ → ℝ := fun x => -Real.log (1 - x) - 2 * x ^ 2
  have hg_deriv : ∀ x ∈ Set.Icc 0 q, HasDerivAt g ((2 * x - 1) ^ 2 / (1 - x)) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun y : ℝ => -Real.log (1 - y)) (1 / (1 - x)) x :=
      (hsub.log h1x.ne').neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul 2).congr_deriv (by ring)
    refine (h1.sub h2).congr_deriv ?_
    field_simp [h1x.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 q) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => (2 * x - 1) ^ 2 / (1 - x))
      (convex_Icc 0 q)
      (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg_deriv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ Set.Ioo 0 q := by simpa [interior_Icc] using hx
    have h1x : 0 < 1 - x := by linarith [hx'.2]
    positivity
  have hle : g 0 ≤ g q := hmono ⟨le_rfl, hq0⟩ ⟨hq0, le_rfl⟩ hq0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- Binary Pinsker inequality extended to closed `p ∈ [0, 1]` and interior `q ∈ (0, 1)`. -/
theorem binKL_ge_two_sq_of_mem_Icc {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ binKL p q := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · unfold binKL
    simp only [zero_mul, zero_add, sub_zero, one_mul, one_div]
    rw [Real.log_inv]
    have h := neg_log_one_sub_ge_two_sq hq0.le hq1
    nlinarith
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · unfold binKL
    simp only [one_mul, sub_self, zero_mul, add_zero, one_div]
    rw [Real.log_inv]
    have h1q0 : 0 ≤ 1 - q := by linarith
    have h1q1 : 1 - q < 1 := by linarith
    have h := neg_log_one_sub_ge_two_sq h1q0 h1q1
    have hsub : 1 - (1 - q) = q := by ring
    rw [hsub] at h
    nlinarith
  · let g : ℝ → ℝ := fun y =>
      (-p * Real.log y - (1 - p) * Real.log (1 - y) +
        (p * Real.log p + (1 - p) * Real.log (1 - p))) - 2 * (p - y) ^ 2
    have hg_eq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, g y = binKL p y - 2 * (p - y) ^ 2 := by
      intro y hy
      rw [binKL_eq_smooth p y hp0 hp1 hy.1 hy.2]
    have hg_p : g p = 0 := by
      rw [hg_eq p ⟨hp_pos, hp_lt⟩]
      unfold binKL
      rw [div_self hp_pos.ne', div_self (sub_pos.mpr hp_lt).ne']
      simp
    rcases le_total p q with hpq | hqp
    · have hsub : Set.Icc p q ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun y hy => ⟨lt_of_lt_of_le hp_pos hy.1, lt_of_le_of_lt hy.2 hq1⟩
      have hmono : MonotoneOn g (Set.Icc p q) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun y => (y - p) * (2 * y - 1) ^ 2 / (y * (1 - y)))
          (convex_Icc p q) ?_ ?_ ?_
        · intro y hy
          have hy' := hsub hy
          exact (hasDerivAt_binKL_smooth_sub p y hy'.1 hy'.2).continuousAt.continuousWithinAt
        · intro y hy
          have hy' := hsub (interior_subset hy)
          exact (hasDerivAt_binKL_smooth_sub p y hy'.1 hy'.2).hasDerivWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo p q := by simpa [interior_Icc] using hy
          have h1y : 0 < 1 - y := by linarith [(hsub (interior_subset hy)).2]
          have hy0 : 0 < y := (hsub (interior_subset hy)).1
          have hpy : 0 ≤ y - p := sub_nonneg.mpr hy'.1.le
          exact div_nonneg (mul_nonneg hpy (sq_nonneg _)) (mul_pos hy0 h1y).le
      have hle : g p ≤ g q := hmono ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
      rw [hg_p, hg_eq q ⟨hq0, hq1⟩] at hle
      linarith
    · have hsub : Set.Icc q p ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun y hy => ⟨lt_of_lt_of_le hq0 hy.1, lt_of_le_of_lt hy.2 hp_lt⟩
      have hanti : AntitoneOn g (Set.Icc q p) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos
          (f' := fun y => (y - p) * (2 * y - 1) ^ 2 / (y * (1 - y)))
          (convex_Icc q p) ?_ ?_ ?_
        · intro y hy
          have hy' := hsub hy
          exact (hasDerivAt_binKL_smooth_sub p y hy'.1 hy'.2).continuousAt.continuousWithinAt
        · intro y hy
          have hy' := hsub (interior_subset hy)
          exact (hasDerivAt_binKL_smooth_sub p y hy'.1 hy'.2).hasDerivWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo q p := by simpa [interior_Icc] using hy
          have h1y : 0 < 1 - y := by linarith [(hsub (interior_subset hy)).2]
          have hy0 : 0 < y := (hsub (interior_subset hy)).1
          have hpy : y - p ≤ 0 := sub_nonpos.mpr hy'.2.le
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hpy (sq_nonneg _))
            (mul_pos hy0 h1y).le
      have hle : g p ≤ g q := hanti ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
      rw [hg_p, hg_eq q ⟨hq0, hq1⟩] at hle
      linarith

/-- 7. Binary Pinsker inequality: `2 * (p - q) ^ 2 ≤ binKL p q` for `0 < p < 1`, `0 < q < 1`. -/
theorem binKL_ge_two_sq {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ binKL p q :=
  binKL_ge_two_sq_of_mem_Icc hp0.le hp1.le hq0 hq1

/-- 8. Pinsker inequality: `2 * (tvDist p q) ^ 2 ≤ klDiv p q`. -/
theorem pinsker_ineq {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x : α, p x = 1) (hq1 : ∑ x : α, q x = 1)
    (hac : ∀ x, q x = 0 → p x = 0) :
    2 * (tvDist p q) ^ 2 ≤ klDiv p q := by
  classical
  let φ : α → Bool := fun x => decide (q x < p x)
  have hdpi := budgeted_tree_data_processing (Finset.univ : Finset α) (Finset.univ : Finset Bool) φ
    (fun x _ => Finset.mem_univ (φ x)) p q (fun x _ => hp x) (fun x _ => hq x)
    (fun x _ => hac x)
  dsimp only at hdpi
  set pT := ∑ x ∈ (Finset.univ : Finset α) with φ x = true, p x
  set pF := ∑ x ∈ (Finset.univ : Finset α) with φ x = false, p x
  set qT := ∑ x ∈ (Finset.univ : Finset α) with φ x = true, q x
  set qF := ∑ x ∈ (Finset.univ : Finset α) with φ x = false, q x
  have hbool : ∀ x : α, (φ x = false) ↔ ¬(φ x = true) := by
    intro x
    cases φ x <;> simp
  have hpF_eq : pF = ∑ x ∈ (Finset.univ : Finset α) with ¬(φ x = true), p x := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool x]
  have hqF_eq : qF = ∑ x ∈ (Finset.univ : Finset α) with ¬(φ x = true), q x := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbool x]
  have hp_split : pT + pF = 1 := by
    rw [hpF_eq]
    simpa [pT] using (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
      (fun x => φ x = true) p).trans hp1
  have hq_split : qT + qF = 1 := by
    rw [hqF_eq]
    simpa [qT] using (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
      (fun x => φ x = true) q).trans hq1
  have hpT_nn : 0 ≤ pT := Finset.sum_nonneg (fun x _ => hp x)
  have hpF_nn : 0 ≤ pF := Finset.sum_nonneg (fun x _ => hp x)
  have hqT_nn : 0 ≤ qT := Finset.sum_nonneg (fun x _ => hq x)
  have hqF_nn : 0 ≤ qF := Finset.sum_nonneg (fun x _ => hq x)
  have htv_eq : tvDist p q = pT - qT := by
    unfold tvDist
    have hsplit_abs :
        ∑ x : α, |p x - q x| =
          (∑ x ∈ (Finset.univ : Finset α) with φ x = true, |p x - q x|) +
            (∑ x ∈ (Finset.univ : Finset α) with ¬(φ x = true), |p x - q x|) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) (fun x => φ x = true)
        (fun x => |p x - q x|)).symm
    have hpos_part :
        ∑ x ∈ (Finset.univ : Finset α) with φ x = true, |p x - q x| = pT - qT := by
      calc
        ∑ x ∈ (Finset.univ : Finset α) with φ x = true, |p x - q x|
            = ∑ x ∈ (Finset.univ : Finset α) with φ x = true, (p x - q x) := by
              refine Finset.sum_congr rfl (fun x hx => ?_)
              have hmem : φ x = true := (Finset.mem_filter.mp hx).2
              have hlt : q x < p x := of_decide_eq_true hmem
              exact abs_of_pos (sub_pos.mpr hlt)
        _ = pT - qT := by rw [Finset.sum_sub_distrib]
    have hneg_part :
        ∑ x ∈ (Finset.univ : Finset α) with ¬(φ x = true), |p x - q x| = qF - pF := by
      calc
        ∑ x ∈ (Finset.univ : Finset α) with ¬(φ x = true), |p x - q x|
            = ∑ x ∈ (Finset.univ : Finset α) with ¬(φ x = true), (q x - p x) := by
              refine Finset.sum_congr rfl (fun x hx => ?_)
              have hmem : ¬(φ x = true) := (Finset.mem_filter.mp hx).2
              have hle : p x ≤ q x := by
                by_contra hlt
                push_neg at hlt
                exact hmem (decide_eq_true hlt)
              rw [abs_sub_comm]
              exact abs_of_nonneg (sub_nonneg.mpr hle)
        _ = (∑ x ∈ (Finset.univ : Finset α) with ¬(φ x = true), q x) -
              (∑ x ∈ (Finset.univ : Finset α) with ¬(φ x = true), p x) := by
              rw [Finset.sum_sub_distrib]
        _ = qF - pF := by rw [← hqF_eq, ← hpF_eq]
    rw [hsplit_abs, hpos_part, hneg_part]
    linarith
  have hdpi_bin :
      pT * Real.log (pT / qT) + pF * Real.log (pF / qF) ≤ klDiv p q := by
    change ∑ w ∈ (Finset.univ : Finset Bool), _ ≤ klDiv p q at hdpi
    rw [Fintype.sum_bool] at hdpi
    exact hdpi
  rcases eq_or_lt_of_le hqT_nn with hqT0 | hqT_pos
  · have hq_zero : ∀ x ∈ (Finset.univ : Finset α).filter (fun x => φ x = true), q x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hq x)).mp hqT0.symm
    have hpT0 : pT = 0 :=
      Finset.sum_eq_zero (fun x hx => hac x (hq_zero x hx))
    rw [htv_eq, hpT0, ← hqT0, sub_self, sq, mul_zero, mul_zero]
    exact klDiv_nonneg p q hp hq hac (by rw [hp1, hq1])
  rcases eq_or_lt_of_le hqF_nn with hqF0 | hqF_pos
  · have hq_zero : ∀ x ∈ (Finset.univ : Finset α).filter (fun x => φ x = false), q x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hq x)).mp hqF0.symm
    have hpF0 : pF = 0 :=
      Finset.sum_eq_zero (fun x hx => hac x (hq_zero x hx))
    have hpT1 : pT = 1 := by linarith
    have hqT1 : qT = 1 := by linarith
    rw [htv_eq, hpT1, hqT1, sub_self, sq, mul_zero, mul_zero]
    exact klDiv_nonneg p q hp hq hac (by rw [hp1, hq1])
  · have hqT_lt : qT < 1 := by linarith
    have hpT_le : pT ≤ 1 := by linarith
    have hbin := binKL_ge_two_sq_of_mem_Icc hpT_nn hpT_le hqT_pos hqT_lt
    have hbin_eq : binKL pT qT = pT * Real.log (pT / qT) + pF * Real.log (pF / qF) := by
      unfold binKL
      have h1p : 1 - pT = pF := by linarith
      have h1q : 1 - qT = qF := by linarith
      rw [h1p, h1q]
    rw [htv_eq]
    linarith

/-- 9. Finite Donsker–Varadhan variational change-of-measure inequality. -/
theorem donsker_varadhan_finite {ι : Type*} (S : Finset ι) (p q f : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i)
    (hq : ∀ i ∈ S, 0 ≤ q i)
    (hac : ∀ i ∈ S, q i = 0 → p i = 0)
    (hp_sum : ∑ i ∈ S, p i = 1)
    (hZ_pos : 0 < ∑ i ∈ S, q i * Real.exp (f i)) :
    ∑ i ∈ S, p i * f i ≤
      (∑ i ∈ S, p i * Real.log (p i / q i)) + Real.log (∑ i ∈ S, q i * Real.exp (f i)) := by
  set Z := ∑ i ∈ S, q i * Real.exp (f i)
  let qTilt : ι → ℝ := fun i => q i * Real.exp (f i) / Z
  have hqTilt_nonneg : ∀ i ∈ S, 0 ≤ qTilt i := fun i hi =>
    div_nonneg (mul_nonneg (hq i hi) (Real.exp_nonneg _)) hZ_pos.le
  have hqTilt_ac : ∀ i ∈ S, qTilt i = 0 → p i = 0 := by
    intro i hi h0
    have hnum : q i * Real.exp (f i) = 0 := (div_eq_zero_iff.mp h0).resolve_right hZ_pos.ne'
    have hqi : q i = 0 := (mul_eq_zero.mp hnum).resolve_right (Real.exp_pos (f i)).ne'
    exact hac i hi hqi
  have hqTilt_mass : ∑ i ∈ S, p i = ∑ i ∈ S, qTilt i := by
    rw [hp_sum]
    dsimp [qTilt]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_self hZ_pos.ne']
  have hkl_nn : 0 ≤ ∑ i ∈ S, p i * Real.log (p i / qTilt i) :=
    kl_nonneg_finset S p qTilt hp hqTilt_nonneg hqTilt_ac hqTilt_mass
  have hident : ∑ i ∈ S, p i * Real.log (p i / qTilt i) =
      (∑ i ∈ S, p i * Real.log (p i / q i)) + Real.log Z - ∑ i ∈ S, p i * f i := by
    have hterm : ∀ i ∈ S,
        p i * Real.log (p i / qTilt i) =
          p i * Real.log (p i / q i) + p i * Real.log Z - p i * f i := by
      intro i hi
      rcases eq_or_lt_of_le (hp i hi) with hp0 | hp_pos
      · simp [← hp0]
      · have hqi_ne : q i ≠ 0 := fun h0 => absurd (hac i hi h0) hp_pos.ne'
        have hqi_pos : 0 < q i := lt_of_le_of_ne (hq i hi) (Ne.symm hqi_ne)
        have hratio : p i / qTilt i = (p i / q i) * Z / Real.exp (f i) := by
          dsimp [qTilt]
          field_simp [hqi_pos.ne', hZ_pos.ne', (Real.exp_pos (f i)).ne']
        rw [hratio, Real.log_div (mul_pos (div_pos hp_pos hqi_pos) hZ_pos).ne' (Real.exp_pos (f i)).ne',
          Real.log_mul (div_pos hp_pos hqi_pos).ne' hZ_pos.ne', Real.log_exp]
        ring
    calc
      ∑ i ∈ S, p i * Real.log (p i / qTilt i)
          = ∑ i ∈ S, (p i * Real.log (p i / q i) + p i * Real.log Z - p i * f i) :=
            Finset.sum_congr rfl hterm
      _ = (∑ i ∈ S, p i * Real.log (p i / q i)) + (∑ i ∈ S, p i * Real.log Z) -
            (∑ i ∈ S, p i * f i) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ i ∈ S, p i * Real.log (p i / q i)) + Real.log Z - ∑ i ∈ S, p i * f i := by
            rw [← Finset.sum_mul, hp_sum, one_mul]
  linarith

end CoreInequalities

/-! ## Section 4: Convexity, Jensen & Carathéodory Reductions -/

section ConvexityAndReduction

/-- 10a. Finite weighted Jensen inequality for convex functions `f : ℝ → ℝ`. -/
theorem jensen_finset {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ s f) (S : Finset ι) (w x : ι → ℝ)
    (hw0 : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1) (hx : ∀ i ∈ S, x i ∈ s) :
    f (∑ i ∈ S, w i * x i) ≤ ∑ i ∈ S, w i * f (x i) := by
  simpa only [smul_eq_mul] using hf.map_sum_le hw0 hw1 hx

/-- 10b. Finite weighted Jensen inequality for concave functions `f : ℝ → ℝ`. -/
theorem jensen_finset_concave {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ s f) (S : Finset ι) (w x : ι → ℝ)
    (hw0 : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1) (hx : ∀ i ∈ S, x i ∈ s) :
    ∑ i ∈ S, w i * f (x i) ≤ f (∑ i ∈ S, w i * x i) := by
  simpa only [smul_eq_mul] using hf.le_map_sum hw0 hw1 hx

/-- 10c. Convexity of `x ↦ x * Real.log x` on `[0, ∞)`. -/
theorem mul_log_convexOn : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => x * Real.log x) :=
  Real.convexOn_mul_log

/-- 10d. Concavity of binary natural-log entropy `binEnt` on `[0, 1]`. -/
theorem binEnt_concaveOn : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEnt := by
  refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1x : 1 - x ∈ Set.Ici (0 : ℝ) := by simp [hx.2]
  have h1y : 1 - y ∈ Set.Ici (0 : ℝ) := by simp [hy.2]
  have hx' : x ∈ Set.Ici (0 : ℝ) := hx.1
  have hy' : y ∈ Set.Ici (0 : ℝ) := hy.1
  have hc1 := Real.convexOn_mul_log.2 hx' hy' ha hb hab
  have hc2 := Real.convexOn_mul_log.2 h1x h1y ha hb hab
  have hcomb : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by
    simp only [smul_eq_mul]
    calc
      a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  rw [hcomb] at hc2
  simp only [smul_eq_mul] at hc1 hc2 ⊢
  unfold binEnt
  linarith

/-- 10e. Convexity of binary signed-bias capacity `phiCap` on `[-1, 1]`. -/
theorem phiCap_convexOn : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) phiCap := by
  refine ⟨convex_Icc (-1 : ℝ) 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : (1 + x) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : (1 + y) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hconc := binEnt_concaveOn.2 hx' hy' ha hb hab
  have hcomb : a • ((1 + x) / 2) + b • ((1 + y) / 2) = (1 + (a • x + b • y)) / 2 := by
    simp only [smul_eq_mul]
    calc
      a * ((1 + x) / 2) + b * ((1 + y) / 2) = ((a + b) + (a * x + b * y)) / 2 := by ring
      _ = (1 + (a * x + b * y)) / 2 := by rw [hab]
  rw [hcomb] at hconc
  simp only [smul_eq_mul] at hconc ⊢
  have hlog : a * Real.log 2 + b * Real.log 2 = Real.log 2 := by
    rw [← add_mul, hab, one_mul]
  unfold phiCap
  linarith

/-- 11a. Carathéodory support reduction on `Finset`: any finite convex combination in `ℝ^d`
reduces to at most `d + 1` support points from `S` with the exact same expectation. -/
theorem caratheodory_finset {ι : Type*} {d : ℕ} (S : Finset ι)
    (w : ι → ℝ) (x : ι → (Fin d → ℝ))
    (hw0 : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1) :
    ∃ (T : Finset ι) (w' : ι → ℝ),
      T ⊆ S ∧ T.card ≤ d + 1 ∧
      (∀ i ∈ T, 0 ≤ w' i) ∧
      (∑ i ∈ T, w' i = 1) ∧
      (∑ i ∈ T, w' i • x i = ∑ i ∈ S, w i • x i) := by
  classical
  set bar : Fin d → ℝ := ∑ i ∈ S, w i • x i
  have hbar_mem : bar ∈ convexHull ℝ ((S.image x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    refine mem_convexHull_of_exists_fintype (fun i : S => w i.1) (fun i : S => x i.1) ?_ ?_ ?_ ?_
    · exact fun i => hw0 i.1 i.2
    · rw [Finset.sum_coe_sort, Finset.sum_attach S w]
      exact hw1
    · exact fun i => Finset.mem_coe.mpr (Finset.mem_image_of_mem x i.2)
    · rw [Finset.sum_coe_sort, Finset.sum_attach S (fun i => w i • x i)]
  obtain ⟨κ, hfin, z, u, hz_range, hz_indep, hu_pos, hu_sum, hu_bar⟩ :=
    eq_pos_convex_span_of_mem_convexHull hbar_mem
  have hcard_le : Fintype.card κ ≤ d + 1 := by
    have h1 := hz_indep.card_le_finrank_succ
    have : Module.Finite ℝ (Fin d → ℝ) := Module.Finite.of_basis (Pi.basisFun ℝ (Fin d))
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (Fin d → ℝ) :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ (Fin d → ℝ) = d := by
      rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin d)), Fintype.card_fin]
    omega
  have hpick_ex : ∀ k : κ, ∃ i ∈ S, x i = z k := by
    intro k
    have hk : z k ∈ ((S.image x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
      hz_range ⟨k, rfl⟩
    exact Finset.mem_image.mp (Finset.mem_coe.mp hk)
  let pick : κ → ι := fun k => (hpick_ex k).choose
  have hpick_mem : ∀ k : κ, pick k ∈ S := fun k => (hpick_ex k).choose_spec.1
  have hpick_eq : ∀ k : κ, x (pick k) = z k := fun k => (hpick_ex k).choose_spec.2
  let T : Finset ι := Finset.univ.image pick
  let w' : ι → ℝ := fun i => ∑ k : κ, if pick k = i then u k else 0
  refine ⟨T, w', ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.image_subset_iff.mpr (fun k _ => hpick_mem k)
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hcard_le)
  · intro i _
    exact Finset.sum_nonneg (fun k _ => by
      split_ifs
      · exact (hu_pos k).le
      · exact le_rfl)
  · dsimp [w']
    rw [Finset.sum_comm]
    have hinner : ∀ k : κ, ∑ i ∈ T, (if pick k = i then u k else 0) = u k := by
      intro k
      have hkT : pick k ∈ T := Finset.mem_image_of_mem pick (Finset.mem_univ k)
      rw [Finset.sum_eq_single (pick k)]
      · split_ifs with h
        · rfl
        · exact absurd rfl h
      · intro i _ hne
        split_ifs with h
        · exact absurd h.symm hne
        · rfl
      · intro hnot
        exact absurd hkT hnot
    simp_rw [hinner]
    exact hu_sum
  · dsimp [w']
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    have hinner : ∀ k : κ, ∑ i ∈ T, (if pick k = i then u k else 0) • x i = u k • z k := by
      intro k
      have hkT : pick k ∈ T := Finset.mem_image_of_mem pick (Finset.mem_univ k)
      rw [Finset.sum_eq_single (pick k)]
      · split_ifs with h
        · rw [hpick_eq k]
        · exact absurd rfl h
      · intro i _ hne
        split_ifs with h
        · exact absurd h.symm hne
        · rw [zero_smul]
      · intro hnot
        exact absurd hkT hnot
    simp_rw [hinner]
    exact hu_bar

/-- 11b. Simplex affine reduction preserving both `d`-dimensional vector expectations and a
scalar objective expectation using at most `d + 2` points. -/
theorem simplex_affine_reduction {ι : Type*} {d : ℕ} (S : Finset ι)
    (w : ι → ℝ) (x : ι → (Fin d → ℝ)) (obj : ι → ℝ)
    (hw0 : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1) :
    ∃ (T : Finset ι) (w' : ι → ℝ),
      T ⊆ S ∧ T.card ≤ d + 2 ∧
      (∀ i ∈ T, 0 ≤ w' i) ∧
      (∑ i ∈ T, w' i = 1) ∧
      (∑ i ∈ T, w' i • x i = ∑ i ∈ S, w i • x i) ∧
      (∑ i ∈ T, w' i * obj i = ∑ i ∈ S, w i * obj i) := by
  let y : ι → (Fin (d + 1) → ℝ) := fun i => Fin.cons (obj i) (x i)
  obtain ⟨T, w', hTS, hTcard, hw'0, hw'1, hsum⟩ := caratheodory_finset S w y hw0 hw1
  refine ⟨T, w', hTS, hTcard, hw'0, hw'1, ?_, ?_⟩
  · ext j
    have hj := congr_fun hsum j.succ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y, Fin.cons_succ] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hj
  · have h0 := congr_fun hsum 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y, Fin.cons_zero] at h0
    exact h0

end ConvexityAndReduction

/-! ## Section 5: Rigorous Rational / Taylor Log & Exponential Enclosures -/

section AnalyticEnclosures

/-- 12a. Rigorous rational/Taylor enclosure for `log ((1 + r) / (1 - r))` on `0 ≤ r < 1`. -/
theorem log_one_plus_div_sub_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤
      Real.log ((1 + r) / (1 - r)) ∧
    Real.log ((1 + r) / (1 - r)) ≤
      2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
        2 * r ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)) := by
  have hlo_half :
      ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤
        1 / 2 * Real.log ((1 + r) / (1 - r)) := by
    simpa [Nat.cast_add, Nat.cast_mul] using Real.sum_range_le_log_div hr0 hr1 N
  have hlo : 2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤
      Real.log ((1 + r) / (1 - r)) := by
    linarith
  let rem : ℝ → ℝ := fun x => x ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - x ^ 2))
  let diff : ℝ → ℝ := fun x =>
    rem x - (1 / 2 * Real.log ((1 + x) / (1 - x)) -
      ∑ j ∈ Finset.range N, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
  have hdiff_deriv : ∀ y ∈ Set.Icc 0 r,
      HasDerivAt diff (2 * y ^ (2 * N + 2) / ((2 * (N : ℝ) + 1) * (1 - y ^ 2) ^ 2)) y := by
    intro y hy
    have hy_neg : -1 < y := by linarith [hy.1]
    have hy_lt : y < 1 := lt_of_le_of_lt hy.2 hr1
    have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith
    have h2N1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have hnum : HasDerivAt (fun x : ℝ => x ^ (2 * N + 1))
        ((2 * (N : ℝ) + 1) * y ^ (2 * N)) y := by
      simpa [Nat.cast_add, Nat.cast_mul] using hasDerivAt_pow (2 * N + 1) y
    have hden : HasDerivAt (fun x : ℝ => (2 * (N : ℝ) + 1) * (1 - x ^ 2))
        ((2 * (N : ℝ) + 1) * (-2 * y)) y := by
      have hsq : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * y) y :=
        ((hasDerivAt_pow 2 y).const_sub (1 : ℝ)).congr_deriv (by ring)
      exact hsq.const_mul _
    have hrem : HasDerivAt rem
        (((2 * (N : ℝ) + 1) * y ^ (2 * N) * ((2 * (N : ℝ) + 1) * (1 - y ^ 2)) -
          y ^ (2 * N + 1) * ((2 * (N : ℝ) + 1) * (-2 * y))) /
          ((2 * (N : ℝ) + 1) * (1 - y ^ 2)) ^ 2) y :=
      hnum.fun_div hden (mul_ne_zero h2N1 h1y2)
    have htail := Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range N hy_neg hy_lt
    refine (hrem.sub htail).congr_deriv ?_
    field_simp [h2N1, h1y2]
    rw [← pow_mul]
    ring
  have hmono : MonotoneOn diff (Set.Icc 0 r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun y => 2 * y ^ (2 * N + 2) / ((2 * (N : ℝ) + 1) * (1 - y ^ 2) ^ 2))
      (convex_Icc 0 r)
      (fun y hy => (hdiff_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hdiff_deriv y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' : y ∈ Set.Ioo 0 r := by simpa [interior_Icc] using hy
    have hy0 : 0 ≤ y := hy'.1.le
    exact div_nonneg (mul_nonneg zero_le_two (pow_nonneg hy0 _)) (by positivity)
  have hdiff0 : diff 0 = 0 := by
    simp [diff, rem]
  have hle : diff 0 ≤ diff r := hmono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0
  rw [hdiff0] at hle
  have hhi_half :
      1 / 2 * Real.log ((1 + r) / (1 - r)) ≤
        (∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ)) +
          r ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)) := by
    dsimp only [diff, rem] at hle
    linarith
  have hmul2 :
      2 * (r ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2))) =
        2 * r ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)) := by
    ring
  have hhi :
      Real.log ((1 + r) / (1 - r)) ≤
        2 * ∑ j ∈ Finset.range N, r ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
          2 * r ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)) := by
    linarith
  exact ⟨hlo, hhi⟩

/-- 12b. Rigorous finite Taylor enclosure for `Real.exp x` on `0 ≤ x ≤ 1`. -/
theorem exp_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) ≤ Real.exp x ∧
    Real.exp x ≤
      (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
        x ^ n * (n + 1 : ℝ) / ((n.factorial : ℝ) * n) :=
  ⟨Real.sum_le_exp_of_nonneg hx0 n, Real.exp_bound' hx0 hx1 hn⟩

/-- 12c. Concavity chord lower bound for binary entropy:
`2 * Real.log 2 * min x (1 - x) ≤ binEnt x` for `0 ≤ x ≤ 1`. -/
theorem binEnt_chord_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * Real.log 2 * min x (1 - x) ≤ binEnt x := by
  have half_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have zero_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rcases le_total x (1 / 2) with hle | hge
  · rw [min_eq_left (by linarith : x ≤ 1 - x)]
    have hconc := binEnt_concaveOn.2 zero_mem half_mem (by linarith : 0 ≤ 1 - 2 * x)
      (by linarith : 0 ≤ 2 * x) (by ring)
    have hpt : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (1 / 2 : ℝ) = x := by
      simp only [smul_eq_mul]
      ring
    rw [hpt] at hconc
    simp only [smul_eq_mul, binEnt_zero, mul_zero, zero_add, binEnt_half] at hconc
    linarith
  · rw [min_eq_right (by linarith : 1 - x ≤ x)]
    have hconc := binEnt_concaveOn.2 zero_mem half_mem (by linarith : 0 ≤ 1 - 2 * (1 - x))
      (by linarith : 0 ≤ 2 * (1 - x)) (by ring)
    have hpt : (1 - 2 * (1 - x)) • (0 : ℝ) + (2 * (1 - x)) • (1 / 2 : ℝ) = 1 - x := by
      simp only [smul_eq_mul]
      ring
    rw [hpt, binEnt_symm] at hconc
    simp only [smul_eq_mul, binEnt_zero, mul_zero, zero_add, binEnt_half] at hconc
    linarith

lemma phiCap_eq_binKL_half {x : ℝ} (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1) :
    phiCap x = binKL ((1 + x) / 2) (1 / 2) := by
  unfold phiCap binEnt binKL
  have h1 : (1 - (1 + x) / 2) = (1 - x) / 2 := by ring
  rw [h1]
  have hp0 : 0 ≤ (1 + x) / 2 := by linarith
  have hq0 : 0 ≤ (1 - x) / 2 := by linarith
  have ht1 : (1 + x) / 2 * Real.log ((1 + x) / 2 / (1 / 2)) =
      (1 + x) / 2 * Real.log (1 + x) := by
    have hdiv : (1 + x) / 2 / (1 / 2 : ℝ) = 1 + x := by ring
    rw [hdiv]
  have ht2 : (1 - x) / 2 * Real.log ((1 - x) / 2 / (1 - 1 / 2)) =
      (1 - x) / 2 * Real.log (1 - x) := by
    have hdiv : (1 - x) / 2 / (1 - 1 / 2 : ℝ) = 1 - x := by ring
    rw [hdiv]
  rw [ht1, ht2]
  have hl1 : (1 + x) / 2 * Real.log ((1 + x) / 2) =
      (1 + x) / 2 * Real.log (1 + x) - (1 + x) / 2 * Real.log 2 := by
    rcases eq_or_lt_of_le hp0 with hp_eq | hp_pos
    · have hx_eq : x = -1 := by linarith
      rw [hx_eq]
      simp
    · have h1x : 0 < 1 + x := by linarith
      rw [Real.log_div h1x.ne' two_ne_zero]
      ring
  have hl2 : (1 - x) / 2 * Real.log ((1 - x) / 2) =
      (1 - x) / 2 * Real.log (1 - x) - (1 - x) / 2 * Real.log 2 := by
    rcases eq_or_lt_of_le hq0 with hq_eq | hq_pos
    · have hx_eq : x = 1 := by linarith
      rw [hx_eq]
      simp
    · have h1x : 0 < 1 - x := by linarith
      rw [Real.log_div h1x.ne' two_ne_zero]
      ring
  linarith

/-- 12d. Quadratic lower bound for `phiCap` on `[-1, 1]`: `x ^ 2 / 2 ≤ phiCap x`. -/
theorem phiCap_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ^ 2 / 2 ≤ phiCap x := by
  have hx_lo : -1 ≤ x := by linarith
  have hx_hi : x ≤ 1 := hx1.le
  rw [phiCap_eq_binKL_half hx_lo hx_hi]
  have h := binKL_ge_two_sq_of_mem_Icc (p := (1 + x) / 2) (q := 1 / 2)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hsq : 2 * ((1 + x) / 2 - 1 / 2) ^ 2 = x ^ 2 / 2 := by ring
  linarith

theorem phiCap_ge_sq_div_two {x : ℝ} (hx_lo : -1 ≤ x) (hx_hi : x ≤ 1) :
    x ^ 2 / 2 ≤ phiCap x := by
  rw [phiCap_eq_binKL_half hx_lo hx_hi]
  have h := binKL_ge_two_sq_of_mem_Icc (p := (1 + x) / 2) (q := 1 / 2)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hsq : 2 * ((1 + x) / 2 - 1 / 2) ^ 2 = x ^ 2 / 2 := by ring
  linarith

lemma hasDerivAt_phiCap {x : ℝ} (hx_lo : -1 < x) (hx_hi : x < 1) :
    HasDerivAt phiCap (phiCapDeriv x) x := by
  have h1px : 0 < 1 + x := by linarith
  have h1mx : 0 < 1 - x := by linarith
  let f : ℝ → ℝ := fun y => ((1 + y) / 2) * Real.log (1 + y) + ((1 - y) / 2) * Real.log (1 - y)
  have hfeq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, f y = phiCap y := by
    intro y hy
    dsimp [f]
    rw [phiCap_eq_binKL_half hy.1.le hy.2.le]
    unfold binKL
    have h1y : (1 - (1 + y) / 2) = (1 - y) / 2 := by ring
    have hd1 : (1 + y) / 2 / (1 / 2 : ℝ) = 1 + y := by ring
    have hd2 : (1 - y) / 2 / (1 - 1 / 2 : ℝ) = 1 - y := by ring
    rw [h1y, hd1, hd2]
  have hf_deriv : HasDerivAt f (phiCapDeriv x) x := by
    have hadd1_raw : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
      ((hasDerivAt_id x).const_add (1 : ℝ)).congr_deriv (by ring)
    have hadd1 : HasDerivAt (fun y : ℝ => (1 + y) / 2) (1 / 2) x :=
      (hadd1_raw.div_const 2).congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      hadd1_raw.log h1px.ne'
    have ht1 := hadd1.fun_mul hlog1
    have hsub1_raw : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hsub1 : HasDerivAt (fun y : ℝ => (1 - y) / 2) (-1 / 2) x :=
      (hsub1_raw.div_const 2).congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x :=
      hsub1_raw.log h1mx.ne'
    have ht2 := hsub1.fun_mul hlog2
    refine (ht1.add ht2).congr_deriv ?_
    unfold phiCapDeriv
    rw [Real.log_div h1px.ne' h1mx.ne']
    field_simp [h1px.ne', h1mx.ne']
    ring
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds ⟨hx_lo, hx_hi⟩
  exact hf_deriv.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hmem (fun y hy => (hfeq y hy).symm))

/-- 12e. Strict monotonicity of `phiCap` on `[0, 1]`. -/
theorem phiCap_strictMonoOn : StrictMonoOn phiCap (Set.Icc (0 : ℝ) 1) := by
  have hcont : Continuous phiCap := by
    unfold phiCap binEnt
    have hc1 : Continuous (fun x : ℝ => ((1 + x) / 2) * Real.log ((1 + x) / 2)) :=
      Real.continuous_mul_log.comp (by fun_prop)
    have hc2 : Continuous (fun x : ℝ => (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2)) :=
      Real.continuous_mul_log.comp (by fun_prop)
    have hfun : (fun x : ℝ => Real.log 2 - (-((1 + x) / 2) * Real.log ((1 + x) / 2) -
        (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2))) =
        fun x : ℝ => Real.log 2 + ((1 + x) / 2) * Real.log ((1 + x) / 2) +
          (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2) := by
      ext x
      ring
    rw [hfun]
    exact (continuous_const.add hc1).add hc2
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := phiCapDeriv)
    (convex_Icc (0 : ℝ) 1) hcont.continuousOn ?_ ?_
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
    exact (hasDerivAt_phiCap (by linarith [hx'.1]) hx'.2).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
    unfold phiCapDeriv
    have h1mx : 0 < 1 - x := sub_pos.mpr hx'.2
    have hgt : 1 < (1 + x) / (1 - x) := by
      rw [one_lt_div h1mx]
      linarith [hx'.1]
    exact mul_pos (by norm_num) (Real.log_pos hgt)

/-- 12f. Algebraic log-clearing equivalence for the `2/5` tangent root equation `(FW8` / `UM3)`:
for `z ∈ (0, 1)`, `(z - 2/5) * phiCapDeriv z = phiCap z ↔ (1 + z) ^ 7 * (1 - z) ^ 3 = 1`. -/
theorem tanRoot_two_fifths_poly_equiv {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (z - 2 / 5) * phiCapDeriv z = phiCap z ↔ (1 + z) ^ 7 * (1 - z) ^ 3 = 1 := by
  have h1pz : 0 < 1 + z := by linarith
  have h1mz : 0 < 1 - z := by linarith
  have hphi : phiCap z = ((1 + z) / 2) * Real.log (1 + z) + ((1 - z) / 2) * Real.log (1 - z) := by
    rw [phiCap_eq_binKL_half (by linarith) hz1.le]
    unfold binKL
    have h1 : (1 - (1 + z) / 2) = (1 - z) / 2 := by ring
    have hd1 : (1 + z) / 2 / (1 / 2 : ℝ) = 1 + z := by ring
    have hd2 : (1 - z) / 2 / (1 - 1 / 2 : ℝ) = 1 - z := by ring
    rw [h1, hd1, hd2]
  have hderiv : phiCapDeriv z = (1 / 2 : ℝ) * (Real.log (1 + z) - Real.log (1 - z)) := by
    unfold phiCapDeriv
    rw [Real.log_div h1pz.ne' h1mz.ne']
  have hid :
      (z - 2 / 5) * phiCapDeriv z - phiCap z =
        -(1 / 10 : ℝ) * Real.log ((1 + z) ^ 7 * (1 - z) ^ 3) := by
    rw [hphi, hderiv, Real.log_mul (pow_pos h1pz 7).ne' (pow_pos h1mz 3).ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hpos : 0 < (1 + z) ^ 7 * (1 - z) ^ 3 := mul_pos (pow_pos h1pz 7) (pow_pos h1mz 3)
  constructor
  · intro heq
    have hlog0 : Real.log ((1 + z) ^ 7 * (1 - z) ^ 3) = 0 := by
      have h0 : -(1 / 10 : ℝ) * Real.log ((1 + z) ^ 7 * (1 - z) ^ 3) = 0 := by linarith
      linarith
    exact Real.eq_one_of_pos_of_log_eq_zero hpos hlog0
  · intro hpoly
    have hlog0 : Real.log ((1 + z) ^ 7 * (1 - z) ^ 3) = 0 := by
      rw [hpoly, Real.log_one]
    rw [hlog0, mul_zero] at hid
    linarith

end AnalyticEnclosures

end UMT1
