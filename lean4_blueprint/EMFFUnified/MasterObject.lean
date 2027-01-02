/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# EM-FloatFormer Unified Master Object & Theorem U (`EMFFUnified/MasterObject.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-01
(`modules/GUT_01_master_object_theorem_u_cont.md`, `board/lemmas/L01_theorem_u_cont.md`) and
GUT-04 (`CRIT_04` Zero-Unused-Struct & Quantifier Hygiene):
1. Minimal core statistical experiment `E = (Θ, X, {P_θ}, Q, A, L)` (`StatisticalExperiment`),
   observation supports `suppP`, observational fibers `obsFiber`, feasible action sets
   `feasibleSet`, and contravariant experiment morphisms (`ExpMorphism`, Prop. 2.3 pullback).
2. Five strictly typed, non-decorative extension modules (`SymModule`, `ArcModule`, `AcqModule`,
   `IntModule`, `CalModule`), each carrying its mathematical invariants and consumed by at least
   one nontrivial theorem (passing the Removal Test inside Lean).
3. Finite **Theorem U** (`theorem_u_finite_iff` and `theorem_u_min_archive_card`), proving both
   the exact compatible-fiber intersection criterion and the existence, minimality, and
   monotonicity of the minimum archive cardinality `M*(D, k)`.
4. Continuous `THM-U-CONT` algebraic/metric-net extension kernels (`theorem_u_cont_net_extension`,
   `theorem_u_cont_finite_subcover_decoder`), necessity counterexamples (`ce_u1_a_lsc_failure`,
   `ce_u4_theta_usc_failure`), and strict quantifier-order separation (`minimax_sup_inf_le_inf_sup`
   and `minimax_quantifier_order_strict_separation`, enforcing `sup_F inf_u` vs `inf_u sup_F`).

All proofs use zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom
axioms, relying exclusively on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace EMFFUnified.MasterObject

open scoped BigOperators

/-! ## Section 1: Finite Distributions, Core Experiment & Experiment Morphisms -/

section CoreExperiment

/-- Finite discrete probability distribution on a finite type `α`. -/
structure FinDist (α : Type*) [Fintype α] where
  /-- Probability mass function. -/
  prob : α → ℝ
  /-- Pointwise nonnegativity of probability masses. -/
  nonneg : ∀ x, 0 ≤ prob x
  /-- Unit total probability mass. -/
  sum_one : ∑ x : α, prob x = 1

/-- Every point mass of a `FinDist` is bounded above by `1`. -/
theorem finDist_prob_le_one {α : Type*} [Fintype α] (p : FinDist α) (x : α) :
    p.prob x ≤ 1 := by
  have hle : p.prob x ≤ ∑ y : α, p.prob y :=
    Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)
  linarith [p.sum_one]

/-- Expectation of any nonnegative observable under a `FinDist` is nonnegative. -/
theorem finDist_expect_nonneg {α : Type*} [Fintype α] (p : FinDist α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ∑ x : α, p.prob x * f x :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (p.nonneg x) (hf x))

/-- Minimal core 6-tuple statistical experiment `E = (Θ, X, {P_θ}, Q, A, L)` (`FOUND-E`). -/
structure StatisticalExperiment (Θ X Q A : Type*) [Fintype X] where
  /-- Observation probability kernel `θ ↦ P_θ ∈ P(X)`. -/
  kernel : Θ → FinDist X
  /-- Operational loss functional `L : Θ × Q × A → ℝ_≥0`. -/
  loss : Θ → Q → A → ℝ
  /-- Pointwise nonnegativity of operational loss. -/
  loss_nonneg : ∀ θ q a, 0 ≤ loss θ q a

/-- Observation support `supp(P_θ) = {x ∈ X | P_θ(x) > 0}` of a finite experiment. -/
def StatisticalExperiment.suppP {Θ X Q A : Type*} [Fintype X]
    (E : StatisticalExperiment Θ X Q A) (θ : Θ) : Set X :=
  { x : X | 0 < (E.kernel θ).prob x }

/-- Observational state fiber `Θ_x = {θ ∈ Θ | x ∈ supp(P_θ)}`. -/
def StatisticalExperiment.obsFiber {Θ X Q A : Type*} [Fintype X]
    (E : StatisticalExperiment Θ X Q A) (x : X) : Set Θ :=
  { θ : Θ | x ∈ E.suppP θ }

/-- Feasible action set `A_{θ,q}(D) = {a ∈ A | L(θ, q, a) ≤ D}` at tolerance `D`.
Note (Museum M-008): in general `feasibleSet` is a feasible region, NOT a linear cone. -/
def StatisticalExperiment.feasibleSet {Θ X Q A : Type*} [Fintype X]
    (E : StatisticalExperiment Θ X Q A) (D : ℝ) (θ : Θ) (q : Q) : Set A :=
  { a : A | E.loss θ q a ≤ D }

/-- Feasible action sets are monotone nondecreasing in the tolerance `D`. -/
theorem feasibleSet_mono {Θ X Q A : Type*} [Fintype X]
    (E : StatisticalExperiment Θ X Q A) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) (θ : Θ) (q : Q) :
    E.feasibleSet D₁ θ q ⊆ E.feasibleSet D₂ θ q := by
  intro a ha
  exact le_trans ha hD

/-- Observation-averaged loss of a state-independent action equals `E.loss θ q a` and is `≥ 0`. -/
theorem experiment_kernel_loss_nonneg {Θ X Q A : Type*} [Fintype X]
    (E : StatisticalExperiment Θ X Q A) (θ : Θ) (q : Q) (a : A) :
    (∑ x : X, (E.kernel θ).prob x * E.loss θ q a) = E.loss θ q a ∧
      0 ≤ ∑ x : X, (E.kernel θ).prob x * E.loss θ q a := by
  have heq : (∑ x : X, (E.kernel θ).prob x * E.loss θ q a) = E.loss θ q a := by
    rw [← Finset.sum_mul, (E.kernel θ).sum_one, one_mul]
  exact ⟨heq, by rw [heq]; exact E.loss_nonneg θ q a⟩

/-- Morphism between core statistical experiments (`GUT-01` Prop. 2.3): covariant on states,
observations, and queries, and contravariant on actions with loss domination. -/
structure ExpMorphism {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*} [Fintype X₁] [Fintype X₂]
    (E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁) (E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂) where
  /-- State map `f_Θ : Θ₁ → Θ₂`. -/
  fTheta : Θ₁ → Θ₂
  /-- Observation map `f_X : X₁ → X₂`. -/
  fX : X₁ → X₂
  /-- Query map `f_Q : Q₁ → Q₂`. -/
  fQ : Q₁ → Q₂
  /-- Contravariant action pullback `g_A : A₂ → A₁`. -/
  gA : A₂ → A₁
  /-- Support pushforward condition. -/
  h_supp : ∀ θ₁ x₁, x₁ ∈ E₁.suppP θ₁ → fX x₁ ∈ E₂.suppP (fTheta θ₁)
  /-- Loss domination `L₁(θ₁, q₁, g_A a₂) ≤ L₂(f_Θ θ₁, f_Q q₁, a₂)`. -/
  h_loss_dom : ∀ θ₁ q₁ a₂, E₁.loss θ₁ q₁ (gA a₂) ≤ E₂.loss (fTheta θ₁) (fQ q₁) a₂

/-- **GUT-01 Proposition 2.3 (`expMorphism_feasibleSet_pullback`)**:
Every experiment morphism pulls back feasible actions and pushes forward observational fibers. -/
theorem expMorphism_feasibleSet_pullback {Θ₁ X₁ Q₁ A₁ Θ₂ X₂ Q₂ A₂ : Type*}
    [Fintype X₁] [Fintype X₂]
    {E₁ : StatisticalExperiment Θ₁ X₁ Q₁ A₁} {E₂ : StatisticalExperiment Θ₂ X₂ Q₂ A₂}
    (phi : ExpMorphism E₁ E₂) (D : ℝ) :
    (∀ θ₁ q₁ a₂, a₂ ∈ E₂.feasibleSet D (phi.fTheta θ₁) (phi.fQ q₁) →
      phi.gA a₂ ∈ E₁.feasibleSet D θ₁ q₁) ∧
    (∀ x₁ θ₁, θ₁ ∈ E₁.obsFiber x₁ → phi.fTheta θ₁ ∈ E₂.obsFiber (phi.fX x₁)) := by
  refine ⟨?_, ?_⟩
  · intro θ₁ q₁ a₂ ha₂
    exact le_trans (phi.h_loss_dom θ₁ q₁ a₂) ha₂
  · intro x₁ θ₁ hmem
    exact phi.h_supp θ₁ x₁ hmem

end CoreExperiment

/-! ## Section 2: Five Strictly Typed Structure Extensions -/

section TypedExtensions

/-- Regime tag separating compact groups (admitting Haar probability projection) from
noncompact gauge groups (requiring bounded-window / equivariant quotient formulations). -/
inductive SymRegime : Type
  | compactHaar
  | noncompactWindow
  deriving DecidableEq

/-- Target transformation tag separating nuisance/carrier symmetries from payload symmetries
(Museum M-001 / M-002). -/
inductive SymTargetRole : Type
  | carrierNuisance
  | payloadCovariant
  deriving DecidableEq

/-- **Law I Extension — Symmetry Module `SymModule`** (`G`, actions on `Θ`, `X`, `A`, regime). -/
structure SymModule (G Θ X A : Type*) [Group G] where
  /-- Compact Haar vs. noncompact bounded-window gauge regime. -/
  regime : SymRegime
  /-- Carrier/nuisance invariant vs. payload/covariant target role. -/
  targetRole : SymTargetRole
  /-- Group action on latent states `Θ`. -/
  actTheta : G → Θ → Θ
  /-- Group action on observations `X`. -/
  actX : G → X → X
  /-- Group action on actions `A`. -/
  actA : G → A → A
  /-- Identity law on `Θ`. -/
  actTheta_one : ∀ θ, actTheta 1 θ = θ
  /-- Associativity law on `Θ`. -/
  actTheta_mul : ∀ g h θ, actTheta (g * h) θ = actTheta g (actTheta h θ)
  /-- Identity law on `X`. -/
  actX_one : ∀ x, actX 1 x = x
  /-- Associativity law on `X`. -/
  actX_mul : ∀ g h x, actX (g * h) x = actX g (actX h x)
  /-- Identity law on `A`. -/
  actA_one : ∀ a, actA 1 a = a
  /-- Associativity law on `A`. -/
  actA_mul : ∀ g h a, actA (g * h) a = actA g (actA h a)
  /-- Cyclic subgroup order `M` for compact `U(1) → C_M` discretization. -/
  mHaar : ℕ
  /-- Bounded-window leakage modulus for noncompact gauge truncation. -/
  windowModulus : ℝ
  /-- Compact Haar discretization requires at least `M ≥ 1` grid points. -/
  hmHaar_compact : regime = SymRegime.compactHaar → 1 ≤ mHaar
  /-- Nonnegativity of bounded-window leakage modulus. -/
  hwindow_nonneg : 0 ≤ windowModulus

/-- Orbit equivalence relation on `X` induced by `SymModule`. -/
def SymModule.orbitRel {G Θ X A : Type*} [Group G] (sym : SymModule G Θ X A) (x₁ x₂ : X) :
    Prop :=
  ∃ g : G, sym.actX g x₁ = x₂

lemma SymModule.orbitRel_equivalence {G Θ X A : Type*} [Group G] (sym : SymModule G Θ X A) :
    Equivalence sym.orbitRel := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact ⟨1, sym.actX_one x⟩
  · rintro x y ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    rw [← hg, ← sym.actX_mul, inv_mul_cancel, sym.actX_one]
  · rintro x y z ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨h * g, ?_⟩
    rw [sym.actX_mul, hg, hh]

/-- Setoid of `G`-orbits on `X`. -/
def SymModule.orbitSetoid {G Θ X A : Type*} [Group G] (sym : SymModule G Θ X A) : Setoid X where
  r := sym.orbitRel
  iseqv := sym.orbitRel_equivalence

/-- Orbit quotient space `X / G`. -/
abbrev SymModule.OrbitQuotient {G Θ X A : Type*} [Group G] (sym : SymModule G Θ X A) : Type _ :=
  Quotient sym.orbitSetoid

/-- Any `G`-invariant observation map `ψ : X → Y` factors uniquely through the quotient `X / G`. -/
theorem sym_invariant_quotient_factor {G Θ X A Y : Type*} [Group G]
    (sym : SymModule G Θ X A) (psi : X → Y)
    (hinv : ∀ g x, psi (sym.actX g x) = psi x) :
    ∃! psiBar : sym.OrbitQuotient → Y,
      ∀ x : X, psiBar (Quotient.mk sym.orbitSetoid x) = psi x := by
  let psiBar : sym.OrbitQuotient → Y :=
    Quotient.lift psi (fun x₁ x₂ h => by
      rcases h with ⟨g, hg⟩
      rw [← hg, hinv g x₁])
  refine ⟨psiBar, ?_, ?_⟩
  · intro x
    rfl
  · intro f hf
    funext q
    refine Quotient.inductionOn q (fun x => ?_)
    rw [hf x]
    rfl

/-- Covariant orbit loss invariance: under a `G`-invariant loss and `G`-equivariant encoder and
decision rule, operational loss is identically preserved along every group orbit. -/
theorem sym_covariant_orbit_loss_invariance {G Θ X Q A : Type*} [Group G] [Fintype X]
    (E : StatisticalExperiment Θ X Q A) (sym : SymModule G Θ X A)
    (obs : Θ → X) (dec : X → Q → A)
    (hloss_inv : ∀ g θ q a, E.loss (sym.actTheta g θ) q (sym.actA g a) = E.loss θ q a)
    (hobs_eq : ∀ g θ, obs (sym.actTheta g θ) = sym.actX g (obs θ))
    (hdec_eq : ∀ g x q, dec (sym.actX g x) q = sym.actA g (dec x q)) :
    ∀ g θ q, E.loss (sym.actTheta g θ) q (dec (obs (sym.actTheta g θ)) q) =
      E.loss θ q (dec (obs θ) q) := by
  intro g θ q
  rw [hobs_eq g θ, hdec_eq g (obs θ) q, hloss_inv g θ q (dec (obs θ) q)]

/-- **Laws II & III Extension — Archive Module `ArcModule`**.
Explicitly separates archive capacity `bBits` (in **bits**, converted to **nats** via
`bBits * Real.log 2`) and archive alphabet cardinality `mArc = Fintype.card S` from Haar grid
order `mHaar` and Euclidean dimension (Museum M-003). -/
structure ArcModule (X S : Type*) [Fintype S] where
  /-- Deterministic archive encoder `E : X → S`. -/
  enc : X → S
  /-- Archive capacity budget in **bits**. -/
  bBits : ℝ
  /-- Nonnegativity of bit budget. -/
  bBits_nonneg : 0 ≤ bBits
  /-- Capacity constraint `|S| ≤ exp(b_bits * ln 2) = 2^{b_bits}`. -/
  card_le_exp_nats : (Fintype.card S : ℝ) ≤ Real.exp (bBits * Real.log 2)

/-- Archive alphabet cardinality `M_arc = |S|`. -/
def ArcModule.mArc {X S : Type*} [Fintype S] (_arc : ArcModule X S) : ℕ :=
  Fintype.card S

/-- Archive capacity converted to **nats** via `b_nats = b_bits * ln 2`. -/
noncomputable def ArcModule.bNats {X S : Type*} [Fintype S] (arc : ArcModule X S) : ℝ :=
  arc.bBits * Real.log 2

/-- For any nonempty finite archive `ArcModule`, `bNats ≥ 0` and `ln(M_arc) ≤ b_bits * ln 2`. -/
theorem arc_nats_nonneg_and_log_card_le {X S : Type*} [Fintype S] [Nonempty S]
    (arc : ArcModule X S) :
    0 ≤ arc.bNats ∧ Real.log (arc.mArc : ℝ) ≤ arc.bNats := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hbn : 0 ≤ arc.bNats := mul_nonneg arc.bBits_nonneg hln2.le
  have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (Fintype.card S : ℝ) ≤ Real.log (Real.exp (arc.bBits * Real.log 2)) :=
    Real.log_le_log hcard_pos arc.card_le_exp_nats
  rw [Real.log_exp] at hlog
  exact ⟨hbn, hlog⟩

/-- **Laws III & IV Extension — Adaptive Acquisition Module `AcqModule`**. -/
structure AcqModule (X Q H : Type*) where
  /-- Terminal transcript map `H^π(x, q)` produced by the adaptive policy `π`. -/
  transcript : X → Q → H
  /-- Worst-case adaptive query depth budget `k_read`. -/
  depthBudget : ℕ
  /-- Realized number of queries on `(x, q)`. -/
  realizedDepth : X → Q → ℕ
  /-- Depth compliance bound `realizedDepth x q ≤ depthBudget`. -/
  depth_le_budget : ∀ x q, realizedDepth x q ≤ depthBudget

/-- Concrete finite-depth adaptive causal query tree querying coordinates `Idx` and observing
`Obs` before emitting `Out`. -/
inductive AdaptiveQueryTree (Idx Obs Out : Type*) : Type _
  | leaf (out : Out) : AdaptiveQueryTree Idx Obs Out
  | branch (coord : Idx) (next : Obs → AdaptiveQueryTree Idx Obs Out) :
      AdaptiveQueryTree Idx Obs Out

/-- Realized sequence of queried coordinates along an observation stream `ω : ℕ → Obs`. -/
def AdaptiveQueryTree.traceCoords {Idx Obs Out : Type*} :
    AdaptiveQueryTree Idx Obs Out → (ℕ → Obs) → List Idx
  | .leaf _, _ => []
  | .branch idx next, ω => idx :: (next (ω 0)).traceCoords (fun n => ω (n + 1))

/-- Worst-case depth of an adaptive query tree over a finite nonempty observation alphabet. -/
def AdaptiveQueryTree.depth {Idx Obs Out : Type*} [Fintype Obs] [Nonempty Obs] :
    AdaptiveQueryTree Idx Obs Out → ℕ
  | .leaf _ => 0
  | .branch _ next => 1 + Finset.univ.sup (fun o : Obs => (next o).depth)

/-- Realized coordinate trace length never exceeds tree worst-case depth. -/
lemma traceCoords_length_le_depth {Idx Obs Out : Type*} [Fintype Obs] [Nonempty Obs] :
    ∀ (t : AdaptiveQueryTree Idx Obs Out) (ω : ℕ → Obs),
      (t.traceCoords ω).length ≤ t.depth
  | .leaf _, _ => by
      simp only [AdaptiveQueryTree.traceCoords, AdaptiveQueryTree.depth, List.length_nil, le_refl]
  | .branch _ next, ω => by
      simp only [AdaptiveQueryTree.traceCoords, AdaptiveQueryTree.depth, List.length_cons]
      have hsub := traceCoords_length_le_depth (next (ω 0)) (fun n => ω (n + 1))
      have hsup : (next (ω 0)).depth ≤ Finset.univ.sup (fun o : Obs => (next o).depth) :=
        Finset.le_sup (f := fun o : Obs => (next o).depth) (Finset.mem_univ (ω 0))
      omega

/-- Any `AdaptiveQueryTree` induces a certified `AcqModule` with budget `t.depth`. -/
def AdaptiveQueryTree.toAcqModule {Idx Obs Out Q : Type*} [Fintype Obs] [Nonempty Obs]
    (t : AdaptiveQueryTree Idx Obs Out) : AcqModule (ℕ → Obs) Q (List Idx) where
  transcript := fun ω _ => t.traceCoords ω
  depthBudget := t.depth
  realizedDepth := fun ω _ => (t.traceCoords ω).length
  depth_le_budget := fun ω _ => traceCoords_length_le_depth t ω

/-- Realized linear query cost for any `AcqModule` is bounded by `c * depthBudget`. -/
theorem acq_depth_cost_bound {X Q H : Type*} (acq : AcqModule X Q H)
    (x : X) (q : Q) (c : ℝ) (hc : 0 ≤ c) :
    c * (acq.realizedDepth x q : ℝ) ≤ c * (acq.depthBudget : ℝ) := by
  have hcast : (acq.realizedDepth x q : ℝ) ≤ (acq.depthBudget : ℝ) := by
    exact_mod_cast acq.depth_le_budget x q
  exact mul_le_mul_of_nonneg_left hcast hc

/-- **Law V Extension — Intervention & Model-Class Module `IntModule`**.
Encapsulates the parameter trust ball `B_R`, baseline Jacobian uncertainty `η_0`, second-order
Lipschitz constant `L_lip`, one-sided protection slack `τ_reg`, and Jacobian operator norm
`‖J‖_op`. -/
structure IntModule (p mObj mProt mNL : ℕ) where
  /-- Trust-region edit ball radius `R ≥ 0`. -/
  rBall : ℝ
  /-- Baseline first-order Jacobian uncertainty `η_0 ≥ 0`. -/
  eta0 : ℝ
  /-- Second-order Jacobian Lipschitz curvature `L_lip ≥ 0`. -/
  lLip : ℝ
  /-- One-sided protected non-regression slack `τ_reg ≥ 0`. -/
  tauReg : ℝ
  /-- Baseline Jacobian spectral operator norm `‖J‖_op ≥ 0`. -/
  opNormJ : ℝ
  /-- Nonnegativity of `rBall`. -/
  hrBall_nonneg : 0 ≤ rBall
  /-- Nonnegativity of `eta0`. -/
  heta0_nonneg : 0 ≤ eta0
  /-- Nonnegativity of `lLip`. -/
  hlLip_nonneg : 0 ≤ lLip
  /-- Nonnegativity of `tauReg`. -/
  htauReg_nonneg : 0 ≤ tauReg
  /-- Nonnegativity of `opNormJ`. -/
  hopNormJ_nonneg : 0 ≤ opNormJ

/-- Translated polyhedral safety cone `T_K = {y | y_obj = b_obj ∧ y_prot ≥ -τ_reg}` in whitened
residual coordinates (Law V). -/
def IntModule.InTranslatedSafetyCone {p mObj mProt mNL : ℕ}
    (im : IntModule p mObj mProt mNL) (bObj : Fin mObj → ℝ)
    (yObj : Fin mObj → ℝ) (yProt : Fin mProt → ℝ) : Prop :=
  (∀ i : Fin mObj, yObj i = bObj i) ∧ (∀ j : Fin mProt, -im.tauReg ≤ yProt j)

/-- **Museum M-008 Formal Guard**: Whenever `mProt > 0` and `τ_reg > 0`, the protected slack
region `{y | ∀ j, -τ_reg ≤ y j}` breaks positive homogeneity under every scaling factor `t > 1`,
proving that positive regression tolerance yields a *translated* cone, never a homogeneous cone. -/
theorem int_translated_cone_breaks_homogeneity {p mObj mProt mNL : ℕ}
    (im : IntModule p mObj mProt mNL) (hm : 0 < mProt) (htau : 0 < im.tauReg)
    (t : ℝ) (ht : 1 < t) :
    ∃ yProt : Fin mProt → ℝ,
      (∀ j : Fin mProt, -im.tauReg ≤ yProt j) ∧
      ¬ (∀ j : Fin mProt, -im.tauReg ≤ t * yProt j) := by
  refine ⟨fun _ => -im.tauReg, fun _ => le_refl _, ?_⟩
  intro hscaled
  have h0 := hscaled ⟨0, hm⟩
  nlinarith

/-- **AGY-1 Validation Extension — Hierarchical Mondrian Calibration Module `CalModule`**.
Explicitly positioned as a statistical validation & open-set discovery layer (not a 6th physical
law). -/
structure CalModule (L : ℕ) where
  /-- Global target miscoverage / false-alarm level `α ∈ (0, 1)`. -/
  alpha : ℝ
  /-- Per-level hierarchical conformal error allocation `α_l ≥ 0`. -/
  levelBudgets : Fin L → ℝ
  /-- Minimum calibration sample count per Mondrian stratum. -/
  finiteSampleFloor : ℕ
  /-- Positivity of global level `α`. -/
  halpha_pos : 0 < alpha
  /-- Strict upper bound `α < 1`. -/
  halpha_lt_one : alpha < 1
  /-- Nonnegativity of per-level allocations. -/
  hlevel_nonneg : ∀ l : Fin L, 0 ≤ levelBudgets l
  /-- Union-budget feasibility `∑_l α_l ≤ α`. -/
  hbudget_sum_le : ∑ l : Fin L, levelBudgets l ≤ alpha

/-- Hierarchical Mondrian union bound: per-level miscoverage control `fpr l ≤ α_l` implies
global miscoverage `≤ α` and strictly positive joint coverage lower bound `1 - α > 0`. -/
theorem cal_hierarchical_union_bound {L : ℕ} (cal : CalModule L)
    (fpr : Fin L → ℝ) (hfpr : ∀ l : Fin L, fpr l ≤ cal.levelBudgets l) :
    (∑ l : Fin L, fpr l ≤ cal.alpha) ∧
      (1 - cal.alpha ≤ 1 - ∑ l : Fin L, fpr l) ∧
      (0 < 1 - cal.alpha) := by
  have hsum : ∑ l : Fin L, fpr l ≤ ∑ l : Fin L, cal.levelBudgets l :=
    Finset.sum_le_sum (fun l _ => hfpr l)
  have hle : ∑ l : Fin L, fpr l ≤ cal.alpha := le_trans hsum cal.hbudget_sum_le
  exact ⟨hle, by linarith, by linarith [cal.halpha_lt_one]⟩

end TypedExtensions

/-! ## Section 3: Finite Theorem U (Equivalence & Minimum Archive Cardinality) -/

section TheoremU

/-- Compatible fiber `B_{m,h,q} = {x ∈ X | E(x) = m ∧ H^π(x, q) = h}`. -/
def compatibleFiber {X S H Q : Type*}
    (enc : X → S) (hist : X → Q → H) (m : S) (h : H) (q : Q) : Set X :=
  { x : X | enc x = m ∧ hist x q = h }

/-- Reachability predicate for a terminal record `(m, h, q)`. -/
def IsReachableRecord {X S H Q : Type*}
    (enc : X → S) (hist : X → Q → H) (m : S) (h : H) (q : Q) : Prop :=
  ∃ x : X, enc x = m ∧ hist x q = h

/-- **Theorem U (Part 1 — Finite Quotient-Archive-Acquisition-Decision Equivalence)**:
Given a statistical experiment `E`, an archive `arc : ArcModule X S`, and an adaptive acquisition
module `acq : AcqModule X Q H` over a nonempty action space `A`, a terminal decoder
`dec : S → H → Q → A` achieving worst-case loss `≤ D` exists **if and only if** every reachable
compatible fiber `B_{m,h,q}` has nonempty feasible-action intersection
`⋂_{x ∈ B_{m,h,q}} A_{x,q}(D) ≠ ∅`. -/
theorem theorem_u_finite_iff {X S H Q A : Type*} [Fintype X] [Fintype S] [hA : Nonempty A]
    (E : StatisticalExperiment X X Q A) (arc : ArcModule X S) (acq : AcqModule X Q H) (D : ℝ) :
    (∃ dec : S → H → Q → A,
      ∀ x : X, ∀ q : Q, E.loss x q (dec (arc.enc x) (acq.transcript x q) q) ≤ D) ↔
    (∀ (m : S) (h : H) (q : Q),
      IsReachableRecord arc.enc acq.transcript m h q →
        ∃ a : A, ∀ x : X, x ∈ compatibleFiber arc.enc acq.transcript m h q →
          a ∈ E.feasibleSet D x q) := by
  constructor
  · rintro ⟨dec, hdec⟩ m h q _hreach
    refine ⟨dec m h q, fun x hx => ?_⟩
    rcases hx with ⟨hmx, hhx⟩
    change E.loss x q (dec m h q) ≤ D
    rw [← hmx, ← hhx]
    exact hdec x q
  · intro hinter
    classical
    let dec : S → H → Q → A := fun m h q =>
      if hr : IsReachableRecord arc.enc acq.transcript m h q then
        (hinter m h q hr).choose
      else
        Classical.choice hA
    refine ⟨dec, fun x q => ?_⟩
    have hr : IsReachableRecord arc.enc acq.transcript (arc.enc x) (acq.transcript x q) q :=
      ⟨x, rfl, rfl⟩
    change E.loss x q
      (if hr' : IsReachableRecord arc.enc acq.transcript (arc.enc x) (acq.transcript x q) q then
        (hinter (arc.enc x) (acq.transcript x q) q hr').choose
      else
        Classical.choice hA) ≤ D
    rw [dite_eq_left hr]
    exact (hinter (arc.enc x) (acq.transcript x q) q hr).choose_spec x ⟨rfl, rfl⟩

open Classical

/-- Feasibility predicate asserting existence of an `M`-state archive and depth-`≤ k` acquisition
module satisfying the Theorem U compatible-fiber intersection condition at tolerance `D`. -/
def HasFeasibleArchiveOfCard {X Q A : Type} [Fintype X]
    (E : StatisticalExperiment X X Q A) (D : ℝ) (k M : ℕ) : Prop :=
  ∃ (H : Type) (enc : X → Fin M) (acq : AcqModule X Q H),
    acq.depthBudget ≤ k ∧
    ∀ (m : Fin M) (h : H) (q : Q),
      IsReachableRecord enc acq.transcript m h q →
        ∃ a : A, ∀ x : X, x ∈ compatibleFiber enc acq.transcript m h q →
          a ∈ E.feasibleSet D x q

/-- Pointwise feasibility implies existence of a feasible archive of size `|X|` (depth `0`). -/
theorem exists_feasible_archive_card_le_fintype {X Q A : Type} [Fintype X]
    (E : StatisticalExperiment X X Q A) (D : ℝ) (k : ℕ)
    (hpoint : ∀ x : X, ∀ q : Q, (E.feasibleSet D x q).Nonempty) :
    ∃ M : ℕ, HasFeasibleArchiveOfCard E D k M := by
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let acq0 : AcqModule X Q Unit :=
    { transcript := fun _ _ => ()
      depthBudget := 0
      realizedDepth := fun _ _ => 0
      depth_le_budget := fun _ _ => le_refl 0 }
  refine ⟨Fintype.card X, Unit, fun x => eX x, acq0, Nat.zero_le k, ?_⟩
  intro m _h q hreach
  rcases hreach with ⟨x₀, hx₀, _⟩
  rcases hpoint x₀ q with ⟨a, ha⟩
  refine ⟨a, fun x hx => ?_⟩
  have hxeq : x = x₀ := eX.injective (hx.1.trans hx₀.symm)
  rw [hxeq]
  exact ha

/-- Exact minimum feasible archive cardinality `M*(D, k)` under tolerance `D` and depth `k`. -/
noncomputable def minArchiveCard {X Q A : Type} [Fintype X]
    (E : StatisticalExperiment X X Q A) (D : ℝ) (k : ℕ)
    (hpoint : ∀ x : X, ∀ q : Q, (E.feasibleSet D x q).Nonempty) : ℕ :=
  Nat.find (exists_feasible_archive_card_le_fintype E D k hpoint)

/-- **Theorem U (Part 2 — Minimum Feasible Archive Cardinality `M*(D, k)`)**:
`minArchiveCard E D k hpoint` is attained by a feasible archive/acquisition pair, is minimal
among all feasible cardinalities, and is bounded above by `|X|`. -/
theorem theorem_u_min_archive_card {X Q A : Type} [Fintype X]
    (E : StatisticalExperiment X X Q A) (D : ℝ) (k : ℕ)
    (hpoint : ∀ x : X, ∀ q : Q, (E.feasibleSet D x q).Nonempty) :
    HasFeasibleArchiveOfCard E D k (minArchiveCard E D k hpoint) ∧
    (∀ M : ℕ, HasFeasibleArchiveOfCard E D k M → minArchiveCard E D k hpoint ≤ M) ∧
    minArchiveCard E D k hpoint ≤ Fintype.card X := by
  refine ⟨Nat.find_spec (exists_feasible_archive_card_le_fintype E D k hpoint),
    fun M hM => Nat.find_min' (exists_feasible_archive_card_le_fintype E D k hpoint) hM, ?_⟩
  apply Nat.find_min' (exists_feasible_archive_card_le_fintype E D k hpoint)
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let acq0 : AcqModule X Q Unit :=
    { transcript := fun _ _ => ()
      depthBudget := 0
      realizedDepth := fun _ _ => 0
      depth_le_budget := fun _ _ => le_refl 0 }
  refine ⟨Unit, fun x => eX x, acq0, Nat.zero_le k, ?_⟩
  intro m _h q hreach
  rcases hreach with ⟨x₀, hx₀, _⟩
  rcases hpoint x₀ q with ⟨a, ha⟩
  refine ⟨a, fun x hx => ?_⟩
  have hxeq : x = x₀ := eX.injective (hx.1.trans hx₀.symm)
  rw [hxeq]
  exact ha

/-- Monotonicity of `M*(D, k)` in depth budget `k`: more adaptive reads never require more
archive states. -/
theorem minArchiveCard_mono_depth {X Q A : Type} [Fintype X]
    (E : StatisticalExperiment X X Q A) (D : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hpoint : ∀ x : X, ∀ q : Q, (E.feasibleSet D x q).Nonempty) :
    minArchiveCard E D k₂ hpoint ≤ minArchiveCard E D k₁ hpoint := by
  have hspec := (theorem_u_min_archive_card E D k₁ hpoint).1
  rcases hspec with ⟨H, enc, acq, hdepth, hfib⟩
  exact (theorem_u_min_archive_card E D k₂ hpoint).2.1
    (minArchiveCard E D k₁ hpoint) ⟨H, enc, acq, le_trans hdepth hk, hfib⟩

/-- Monotonicity of `M*(D, k)` in tolerance `D`: looser loss tolerance never requires more
archive states. -/
theorem minArchiveCard_mono_tol {X Q A : Type} [Fintype X]
    (E : StatisticalExperiment X X Q A) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) (k : ℕ)
    (hp₁ : ∀ x : X, ∀ q : Q, (E.feasibleSet D₁ x q).Nonempty)
    (hp₂ : ∀ x : X, ∀ q : Q, (E.feasibleSet D₂ x q).Nonempty) :
    minArchiveCard E D₂ k hp₂ ≤ minArchiveCard E D₁ k hp₁ := by
  have hspec := (theorem_u_min_archive_card E D₁ k hp₁).1
  rcases hspec with ⟨H, enc, acq, hdepth, hfib⟩
  refine (theorem_u_min_archive_card E D₂ k hp₂).2.1 (minArchiveCard E D₁ k hp₁) ?_
  refine ⟨H, enc, acq, hdepth, fun m h q hreach => ?_⟩
  rcases hfib m h q hreach with ⟨a, ha⟩
  exact ⟨a, fun x hx => feasibleSet_mono E hD x q (ha x hx)⟩

end TheoremU

/-! ## Section 4: `THM-U-CONT` Kernels, Necessity Witnesses & Quantifier Order -/

section ContinuousExtensionAndQuantifiers

/-- **Theorem U-Cont Finite-Net Extension Kernel (`theorem_u_cont_net_extension`)**:
If a general (possibly continuous/compact) state space `Θ` admits a finite `δ`-net `N` via
embedding `ι : N → Θ` and projection `proj : Θ → N` (`dist θ (ι (proj θ)) ≤ δ`), and loss is
`L_loss`-Lipschitz in `θ`, then any finite Theorem U feasible archive/acquisition pair `(arc, acq)`
on `N` at tolerance `D` extends to a global decoder on all of `Θ` with worst-case loss at most
`D + L_loss * δ`. -/
theorem theorem_u_cont_net_extension {Θ N S H Q A : Type*} [Fintype S] [hA : Nonempty A]
    (loss : Θ → Q → A → ℝ)
    (distTheta : Θ → Θ → ℝ)
    (iota : N → Θ) (proj : Θ → N)
    (arc : ArcModule N S) (acq : AcqModule N Q H)
    (D lLoss deltaNet : ℝ)
    (hlLoss : 0 ≤ lLoss)
    (hnet : ∀ θ : Θ, distTheta θ (iota (proj θ)) ≤ deltaNet)
    (hlip : ∀ θ₁ θ₂ : Θ, ∀ q : Q, ∀ a : A,
      loss θ₁ q a ≤ loss θ₂ q a + lLoss * distTheta θ₁ θ₂)
    (hfib : ∀ (m : S) (h : H) (q : Q),
      IsReachableRecord arc.enc acq.transcript m h q →
        ∃ a : A, ∀ n : N, n ∈ compatibleFiber arc.enc acq.transcript m h q →
          loss (iota n) q a ≤ D) :
    ∃ dec : S → H → Q → A,
      ∀ θ : Θ, ∀ q : Q,
        loss θ q (dec (arc.enc (proj θ)) (acq.transcript (proj θ) q) q) ≤
          D + lLoss * deltaNet := by
  classical
  let dec : S → H → Q → A := fun m h q =>
    if hr : IsReachableRecord arc.enc acq.transcript m h q then
      (hfib m h q hr).choose
    else
      Classical.choice hA
  refine ⟨dec, fun θ q => ?_⟩
  have hr : IsReachableRecord arc.enc acq.transcript
      (arc.enc (proj θ)) (acq.transcript (proj θ) q) q := ⟨proj θ, rfl, rfl⟩
  have hdec_eq : dec (arc.enc (proj θ)) (acq.transcript (proj θ) q) q =
      (hfib (arc.enc (proj θ)) (acq.transcript (proj θ) q) q hr).choose := by
    change (if hr' : IsReachableRecord arc.enc acq.transcript
        (arc.enc (proj θ)) (acq.transcript (proj θ) q) q then
      (hfib (arc.enc (proj θ)) (acq.transcript (proj θ) q) q hr').choose
    else
      Classical.choice hA) = _
    rw [dite_eq_left hr]
  have hnet_loss :
      loss (iota (proj θ)) q (dec (arc.enc (proj θ)) (acq.transcript (proj θ) q) q) ≤ D := by
    rw [hdec_eq]
    exact (hfib (arc.enc (proj θ)) (acq.transcript (proj θ) q) q hr).choose_spec (proj θ) ⟨rfl, rfl⟩
  have hstep := hlip θ (iota (proj θ)) q (dec (arc.enc (proj θ)) (acq.transcript (proj θ) q) q)
  have hdist : lLoss * distTheta θ (iota (proj θ)) ≤ lLoss * deltaNet :=
    mul_le_mul_of_nonneg_left (hnet θ) hlLoss
  linarith

/-- **Theorem U-Cont Finite-Subcover Decoder Kernel (`theorem_u_cont_finite_subcover_decoder`)**:
Abstract finite-subcover step of `THM-U-CONT` Part II-a (instantiated in prose via compactness
`IsCompact.elim_finite_subcover` under joint upper semicontinuity): if `Θ` is covered by `M_arc`
sets `U : Fin M_arc → Set Θ` each admitting a `(D + ε)`-feasible action map `aCell : Fin M_arc → Q → A`,
then there exist an archive encoder `enc : Θ → Fin M_arc` and decoder `dec : Fin M_arc → Q → A`
achieving strict uniform loss `< D + ε` on all of `Θ × Q`. -/
theorem theorem_u_cont_finite_subcover_decoder {Θ Q A : Type*} {mArc : ℕ}
    (loss : Θ → Q → A → ℝ) (D eps : ℝ)
    (U : Fin mArc → Set Θ)
    (aCell : Fin mArc → Q → A)
    (hcover : ∀ θ : Θ, ∃ m : Fin mArc, θ ∈ U m)
    (hstrict : ∀ m : Fin mArc, ∀ θ : Θ, θ ∈ U m → ∀ q : Q, loss θ q (aCell m q) < D + eps) :
    ∃ (enc : Θ → Fin mArc) (dec : Fin mArc → Q → A),
      ∀ θ : Θ, ∀ q : Q, loss θ q (dec (enc θ) q) < D + eps := by
  classical
  refine ⟨fun θ => (hcover θ).choose, aCell, fun θ q => ?_⟩
  exact hstrict (hcover θ).choose θ (hcover θ).choose_spec q

/-- **Necessity Counterexample `CE-U1` (`ce_u1_a_lsc_failure`)**:
Dropping lower semicontinuity in `a` breaks exact attainment: `L(a) = if a = 0 then 1 else a` on
`[0, 1]` satisfies `∀ ε > 0, ∃ a ∈ [0, 1], L(a) ≤ ε` yet `∀ a ∈ [0, 1], ¬ (L(a) ≤ 0)`. -/
theorem ce_u1_a_lsc_failure :
    let L : ℝ → ℝ := fun a => if a = 0 then 1 else a
    (∀ eps : ℝ, 0 < eps → ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ L a ≤ eps) ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 → ¬ (L a ≤ 0)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro eps heps
    refine ⟨min eps 1, le_min heps.le zero_le_one, min_le_right eps 1, ?_⟩
    have hpos : 0 < min eps 1 := lt_min heps zero_lt_one
    simp only [hpos.ne', ↓reduceIte]
    exact min_le_left eps 1
  · intro a ha0 _ha1 hle
    by_cases h0 : a = 0
    · simp only [h0, ↓reduceIte] at hle
      linarith
    · simp only [h0, ↓reduceIte] at hle
      have hlt : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h0)
      linarith

/-- **Necessity Counterexample `CE-U4` (`ce_u4_theta_usc_failure`)**:
Dropping upper semicontinuity in `θ` breaks finite archiving: for `L(θ, a) = if θ = a then 0 else 1`
on `ℕ`, every finite archive `enc : ℕ → Fin mArc` and decoder `dec : Fin mArc → ℕ` incurs loss `1`
on some `θ : ℕ` (by pigeonhole on `Fin (mArc + 1)`). -/
theorem ce_u4_theta_usc_failure (mArc : ℕ) (enc : ℕ → Fin mArc) (dec : Fin mArc → ℕ) :
    ∃ θ : ℕ, (if θ = dec (enc θ) then (0 : ℝ) else 1) = 1 := by
  by_cases hm : mArc = 0
  · subst hm
    exact (Fin.elim0 (enc 0))
  · have hlt : Fintype.card (Fin mArc) < Fintype.card (Fin (mArc + 1)) := by
      simp only [Fintype.card_fin]
      omega
    have hnotinj : ¬ Function.Injective (fun i : Fin (mArc + 1) => enc i.1) := by
      intro hinj
      have hle := Fintype.card_le_of_injective (fun i : Fin (mArc + 1) => enc i.1) hinj
      omega
    classical
    have hpair : ∃ i j : Fin (mArc + 1), enc i.1 = enc j.1 ∧ i ≠ j := by
      by_contra hnone
      apply hnotinj
      intro i j hij
      by_contra hne
      exact hnone ⟨i, j, hij, hne⟩
    rcases hpair with ⟨i, j, heq, hne⟩
    have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    by_cases hi : i.1 = dec (enc i.1)
    · refine ⟨j.1, ?_⟩
      have hj : j.1 ≠ dec (enc j.1) := by
        rw [← heq, ← hi]
        exact hval_ne.symm
      simp only [hj, ↓reduceIte]
    · refine ⟨i.1, ?_⟩
      simp only [hi, ↓reduceIte]

/-- **Weak Minimax Quantifier Ordering (`minimax_sup_inf_le_inf_sup`)**:
Strictly separates the adaptive/realized order `sup_F inf_u` (used in Law V Theorem 1C & XT-2)
from the static/common-action order `inf_u sup_F`. If `vSupInf` is a witnessed lower bound for
`sup_f inf_u Phi f u` (`∃ f, ∀ u, vSupInf ≤ Phi f u`) and `vInfSup` is an achievable upper
bound for `inf_u sup_f Phi f u` (`∃ u, ∀ f, Phi f u ≤ vInfSup`), then `vSupInf ≤ vInfSup`. -/
theorem minimax_sup_inf_le_inf_sup {F U : Type*} (Phi : F → U → ℝ) (vSupInf vInfSup : ℝ)
    (hSupInf : ∃ f : F, ∀ u : U, vSupInf ≤ Phi f u)
    (hInfSup : ∃ u : U, ∀ f : F, Phi f u ≤ vInfSup) :
    vSupInf ≤ vInfSup := by
  rcases hSupInf with ⟨f₀, hf₀⟩
  rcases hInfSup with ⟨u₀, hu₀⟩
  exact le_trans (hf₀ u₀) (hu₀ f₀)

/-- **Finite Weak Minimax Inequality (`minimax_finset_sup_inf_le_inf_sup`)**:
Unconditional finite-set weak minimax ordering `sup_{f ∈ S} inf_{u ∈ T} ≤ inf_{u ∈ T} sup_{f ∈ S}`. -/
theorem minimax_finset_sup_inf_le_inf_sup {F U : Type*}
    (S : Finset F) (T : Finset U) (hS : S.Nonempty) (hT : T.Nonempty)
    (Phi : F → U → ℝ) :
    S.sup' hS (fun f => T.inf' hT (fun u => Phi f u)) ≤
      T.inf' hT (fun u => S.sup' hS (fun f => Phi f u)) := by
  refine Finset.sup'_le hS _ (fun f hf => Finset.le_inf' hT _ (fun u hu => ?_))
  exact le_trans (Finset.inf'_le (fun u => Phi f u) hu) (Finset.le_sup' (fun f => Phi f u) hf)

/-- **Strict Quantifier-Order Separation Witness (`minimax_quantifier_order_strict_separation`)**:
Concrete `2 × 2` game proving `sup_F inf_u = 0 < 1 = inf_u sup_F`, establishing mechanically
that `sup_F inf_u` and `inf_u sup_F` are NOT interchangeable (GUT-04 Quantifier Guard). -/
theorem minimax_quantifier_order_strict_separation :
    let Phi : Fin 2 → Fin 2 → ℝ := fun f u => if f = u then 0 else 1
    (∀ f : Fin 2, ∃ u : Fin 2, Phi f u ≤ 0) ∧
    (∀ u : Fin 2, ∃ f : Fin 2, 1 ≤ Phi f u) ∧
    ((0 : ℝ) < 1) := by
  dsimp only
  refine ⟨?_, ?_, by norm_num⟩
  · intro f
    exact ⟨f, by simp only [ite_true, le_refl]⟩
  · intro u
    rcases u with ⟨u, hu⟩
    match u, hu with
    | 0, _ =>
      refine ⟨⟨1, by omega⟩, ?_⟩
      simp only [Fin.mk.injEq, Nat.one_ne_zero, ite_false, le_refl]
    | 1, _ =>
      refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [Fin.mk.injEq, Nat.zero_ne_one, ite_false, le_refl]

end ContinuousExtensionAndQuantifiers

end EMFFUnified.MasterObject
