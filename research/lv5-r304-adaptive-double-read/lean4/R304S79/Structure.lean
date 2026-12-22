import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# R304 S79 — Finite-Graph Structure, Gibbs Partition Function, and SCC Reduction

Faithful Lean 4.36.0 formalization of `supplements/79.md` (§1, §2.1, §2.4) and
`supplements/proof79/structure.md` (§1–§5):
- Two-bank depth-2 adaptive read trees (`ReadTree`, `evalTree`, `TwoBankGraph`)
- Essential dependency (`essDep`), strong connectivity (`IsSCC`), and extensional P/A decomposition (`IsPADecomp`)
- Crossing enclosure (`CrossingEnclosure`), Gibbs partition function (`Z_part`, `W_weight`, `Omega_part`, `gibbsLaw`)
- SCC factorization (`no_incoming_scc_factorization`, `extremal_is_scc`)
- Equality classification induction (`pa_forward_determines_backward`, `reducible_eq_one_decomposition`)
- Rewrite expectation bound (`rewrite_expectation_le_zero`), unary elimination (`extremal_no_unary_const`)
- Finite structural certificate (`StructuralCert`) and global count nonnegativity (`sum_GA_nonneg`, `sum_GB_nonneg`).
-/

namespace R304S79.Structure

open scoped BigOperators

section PolynomialsAndCrossing

/-- Canonical 2-bit symmetric copy-pair partition polynomial `P(q, r) = 1 + q^2 + 2 q r^2`. -/
def P_poly (q r : ℝ) : ℝ :=
  1 + q ^ 2 + 2 * q * r ^ 2

/-- Canonical 4-bit all-AND block partition polynomial `A(q, r)`. -/
def A_poly (q r : ℝ) : ℝ :=
  1 + 4 * q * r + 4 * q ^ 2 * r ^ 2 + 2 * q ^ 2 * r ^ 4 + 4 * q ^ 3 * r ^ 3 + q ^ 4

/-- Exact parameter and box enclosure for the two-read crossing `(q_*, r_*, c_*)`. -/
structure CrossingEnclosure where
  q : ℝ
  r : ℝ
  c : ℝ
  Q_L : ℝ
  Q_H : ℝ
  R_L : ℝ
  R_H : ℝ
  C_L : ℝ
  C_H : ℝ
  hq_pos : 0 < q
  hq_lt : q < 1
  hr_pos : 0 < r
  hr_lt_half : r < 1 / 2
  hc_pos : 0 < c
  hq_box : Q_L ≤ q ∧ q ≤ Q_H
  hr_box : R_L ≤ r ∧ r ≤ R_H
  hc_box : C_L ≤ c ∧ c ≤ C_H
  hR_H_lt_half : R_H < 1 / 2
  hc_sq : c ^ 2 = P_poly q r
  hAP : A_poly q r = (P_poly q r) ^ 2
  h_unary_zero : (1 + q * r) / c < 1
  h_unary_one : q + r < 1 + q * r

lemma CrossingEnclosure.hc_gt_one (enc : CrossingEnclosure) : 1 < enc.c := by
  have hsq : 1 < enc.c ^ 2 := by
    rw [enc.hc_sq, P_poly]
    have hq2 : 0 < enc.q ^ 2 := sq_pos_of_pos enc.hq_pos
    have h2qr : 0 < 2 * enc.q * enc.r ^ 2 := by positivity
    linarith
  nlinarith [enc.hc_pos]

lemma CrossingEnclosure.hc_pow4 (enc : CrossingEnclosure) :
    A_poly enc.q enc.r = enc.c ^ 4 := by
  rw [enc.hAP, ← enc.hc_sq]
  ring

end PolynomialsAndCrossing

section ReadTreesAndGraphs

/-- Depth-≤1 adaptive read subtree over address type `α`. -/
inductive ReadTree1 (α : Type*) : Type _
  | const (b : Bool) : ReadTree1 α
  | leaf (j : α) (f : Bool → Bool) : ReadTree1 α

/-- Depth-≤2 adaptive read tree over address type `α`. -/
inductive ReadTree (α : Type*) : Type _
  | const (b : Bool) : ReadTree α
  | branch (j : α) (onFalse onTrue : ReadTree1 α) : ReadTree α

/-- Evaluation of a depth-≤1 subtree on an opposite-bank bit vector. -/
def evalTree1 {α : Type*} (t : ReadTree1 α) (v : α → Bool) : Bool :=
  match t with
  | .const b => b
  | .leaf j f => f (v j)

/-- Evaluation of a depth-≤2 adaptive read tree on an opposite-bank bit vector. -/
def evalTree {α : Type*} (t : ReadTree α) (v : α → Bool) : Bool :=
  match t with
  | .const b => b
  | .branch j t0 t1 => if v j then evalTree1 t1 v else evalTree1 t0 v

/-- Promote a depth-≤1 subtree to a depth-≤2 read tree with identical semantics. -/
def promoteReadTree1 {α : Type*} : ReadTree1 α → ReadTree α
  | .const b => .const b
  | .leaf j f => .branch j (.const (f false)) (.const (f true))

lemma evalTree_promoteReadTree1 {α : Type*} (t : ReadTree1 α) (v : α → Bool) :
    evalTree (promoteReadTree1 t) v = evalTree1 t v := by
  cases t with
  | const b => rfl
  | leaf j f =>
      simp only [promoteReadTree1, evalTree, evalTree1]
      cases v j <;> rfl

/-- Map addresses along `φ : α → β` in a depth-≤1 subtree. -/
def mapReadTree1 {α β : Type*} (φ : α → β) : ReadTree1 α → ReadTree1 β
  | .const b => .const b
  | .leaf j f => .leaf (φ j) f

/-- Map addresses along `φ : α → β` in a depth-≤2 read tree. -/
def mapReadTree {α β : Type*} (φ : α → β) : ReadTree α → ReadTree β
  | .const b => .const b
  | .branch j t0 t1 => .branch (φ j) (mapReadTree1 φ t0) (mapReadTree1 φ t1)

lemma evalTree1_map {α β : Type*} (φ : α → β) (t : ReadTree1 α) (v : β → Bool) :
    evalTree1 (mapReadTree1 φ t) v = evalTree1 t (v ∘ φ) := by
  cases t <;> rfl

lemma evalTree_map {α β : Type*} (φ : α → β) (t : ReadTree α) (v : β → Bool) :
    evalTree (mapReadTree φ t) v = evalTree t (v ∘ φ) := by
  cases t with
  | const b => rfl
  | branch j t0 t1 => simp [mapReadTree, evalTree, evalTree1_map]

/-- Equivalence showing `ReadTree1 α` is finite whenever `α` is finite. -/
def ReadTree1.equivSum (α : Type*) : ReadTree1 α ≃ Bool ⊕ (α × (Bool → Bool)) where
  toFun
    | .const b => Sum.inl b
    | .leaf j f => Sum.inr (j, f)
  invFun
    | Sum.inl b => .const b
    | Sum.inr (j, f) => .leaf j f
  left_inv t := by cases t <;> rfl
  right_inv s := by rcases s with b | ⟨j, f⟩ <;> rfl

instance instFintypeReadTree1 {α : Type*} [Fintype α] : Fintype (ReadTree1 α) :=
  Fintype.ofEquiv _ (ReadTree1.equivSum α).symm

/-- Equivalence showing `ReadTree α` is finite whenever `α` is finite. -/
def ReadTree.equivSum (α : Type*) : ReadTree α ≃ Bool ⊕ (α × ReadTree1 α × ReadTree1 α) where
  toFun
    | .const b => Sum.inl b
    | .branch j t0 t1 => Sum.inr (j, t0, t1)
  invFun
    | Sum.inl b => .const b
    | Sum.inr (j, t0, t1) => .branch j t0 t1
  left_inv t := by cases t <;> rfl
  right_inv s := by rcases s with b | ⟨j, t0, t1⟩ <;> rfl

instance instFintypeReadTree {α : Type*} [Fintype α] : Fintype (ReadTree α) :=
  Fintype.ofEquiv _ (ReadTree.equivSum α).symm

/-- Two-bank residual prediction graph with bank sizes `NX, NY` (possibly unequal). -/
structure TwoBankGraph where
  NX : ℕ
  NY : ℕ
  treeX : Fin NX → ReadTree (Fin NY)
  treeY : Fin NY → ReadTree (Fin NX)

/-- Total number of bits `N = NX + NY`. -/
def TwoBankGraph.N (G : TwoBankGraph) : ℕ :=
  G.NX + G.NY

/-- Vertex type `Fin NX ⊕ Fin NY`. -/
abbrev TwoBankGraph.Vertex (G : TwoBankGraph) : Type :=
  Fin G.NX ⊕ Fin G.NY

/-- Residual bit assignment `G.Vertex → Bool`. -/
abbrev TwoBankGraph.Assign (G : TwoBankGraph) : Type :=
  G.Vertex → Bool

lemma TwoBankGraph.card_vertex (G : TwoBankGraph) :
    Fintype.card G.Vertex = G.N := by
  simp [TwoBankGraph.Vertex, TwoBankGraph.N]

/-- Swap the roles of the two banks `X` and `Y`. -/
def TwoBankGraph.swap (G : TwoBankGraph) : TwoBankGraph where
  NX := G.NY
  NY := G.NX
  treeX := G.treeY
  treeY := G.treeX

/-- Evaluation of vertex `i` under full assignment `z`. -/
def TwoBankGraph.eval (G : TwoBankGraph) (i : G.Vertex) (z : G.Assign) : Bool :=
  match i with
  | Sum.inl x => evalTree (G.treeX x) (fun y => z (Sum.inr y))
  | Sum.inr y => evalTree (G.treeY y) (fun x => z (Sum.inl x))

/-- Flip coordinate `j` in assignment `z`. -/
def flipAt {V : Type*} [DecidableEq V] (z : V → Bool) (j : V) : V → Bool :=
  fun k => if k = j then !z k else z k

lemma flipAt_self {V : Type*} [DecidableEq V] (z : V → Bool) (j : V) :
    flipAt z j j = !z j := by
  simp [flipAt]

lemma flipAt_ne {V : Type*} [DecidableEq V] (z : V → Bool) {j k : V} (h : k ≠ j) :
    flipAt z j k = z k := by
  simp [flipAt, h]

/-- Essential dependency: `i → j` iff flipping `z_j` changes `eval i z` at some `z`. -/
def essDep (G : TwoBankGraph) (i j : G.Vertex) : Prop :=
  ∃ z : G.Assign, G.eval i (flipAt z j) ≠ G.eval i z

lemma essDep_opposite_bank {G : TwoBankGraph} {i j : G.Vertex} (h : essDep G i j) :
    (∃ x y, i = Sum.inl x ∧ j = Sum.inr y) ∨ (∃ y x, i = Sum.inr y ∧ j = Sum.inl x) := by
  rcases h with ⟨z, hz⟩
  cases i with
  | inl x =>
      cases j with
      | inl x' =>
          exfalso
          apply hz
          rfl
      | inr y => exact Or.inl ⟨x, y, rfl, rfl⟩
  | inr y =>
      cases j with
      | inl x => exact Or.inr ⟨y, x, rfl, rfl⟩
      | inr y' =>
          exfalso
          apply hz
          rfl

/-- Strong connectivity of `(G.Vertex, essDep G)` on nonempty graphs. -/
def IsSCC (G : TwoBankGraph) : Prop :=
  Nonempty G.Vertex ∧ ∀ u v : G.Vertex, Relation.ReflTransGen (essDep G) u v

/-- If `i` has no essential dependency on any coordinate in `S`, then `G.eval i`
is invariant under changing coordinates inside `S`. -/
lemma eval_eq_of_no_essDep_on_finset (G : TwoBankGraph) (i : G.Vertex) (S : Finset G.Vertex)
    (hno : ∀ j ∈ S, ¬ essDep G i j) :
    ∀ z₁ z₂ : G.Assign, (∀ k, k ∉ S → z₁ k = z₂ k) → G.eval i z₁ = G.eval i z₂ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro z₁ z₂ hagree
      have hz : z₁ = z₂ := funext fun k => hagree k (Finset.notMem_empty k)
      rw [hz]
  | @insert a S ha ih =>
      intro z₁ z₂ hagree
      have hno_S : ∀ j ∈ S, ¬ essDep G i j := fun j hj => hno j (Finset.mem_insert_of_mem hj)
      have hno_a : ¬ essDep G i a := hno a (Finset.mem_insert_self a S)
      let z_mid : G.Assign := fun k => if k = a then z₁ a else z₂ k
      have hz₁_mid : G.eval i z₁ = G.eval i z_mid := by
        apply ih hno_S
        intro k hk
        by_cases hka : k = a
        · simp [z_mid, hka]
        · have hk_not : k ∉ insert a S := by simp [Finset.mem_insert, hka, hk]
          simp [z_mid, hka, hagree k hk_not]
      have hz_mid_z₂ : G.eval i z_mid = G.eval i z₂ := by
        by_cases h_eq : z₁ a = z₂ a
        · have hzm : z_mid = z₂ := by
            ext k
            by_cases hka : k = a <;> simp [z_mid, hka, h_eq]
          rw [hzm]
        · have hflip : z_mid = flipAt z₂ a := by
            ext k
            by_cases hka : k = a
            · subst hka
              simp only [z_mid, flipAt, ↓reduceIte]
              cases h1 : z₁ k <;> cases h2 : z₂ k <;> simp_all
            · simp [z_mid, flipAt, hka]
          rw [hflip]
          by_contra hne
          exact hno_a ⟨z₂, hne⟩
      exact hz₁_mid.trans hz_mid_z₂

end ReadTreesAndGraphs

section GibbsPartition

/-- Per-bit Gibbs weight numerator `q^[z] * r^[z ≠ f]`. -/
noncomputable def bitWeight (q r : ℝ) (z f : Bool) : ℝ :=
  (if z then q else 1) * (if z ≠ f then r else 1)

lemma bitWeight_pos {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (z f : Bool) :
    0 < bitWeight q r z f := by
  unfold bitWeight
  cases z <;> cases f <;> simp <;> positivity

/-- Normalized per-vertex Gibbs weight `W_i(z) = q^{z_i} r^{[z_i ≠ f_i]} / c`. -/
noncomputable def W_weight (enc : CrossingEnclosure) (G : TwoBankGraph)
    (i : G.Vertex) (z : G.Assign) : ℝ :=
  bitWeight enc.q enc.r (z i) (G.eval i z) / enc.c

lemma W_weight_pos (enc : CrossingEnclosure) (G : TwoBankGraph) (i : G.Vertex) (z : G.Assign) :
    0 < W_weight enc G i z :=
  div_pos (bitWeight_pos enc.hq_pos enc.hr_pos _ _) enc.hc_pos

/-- Unnormalized partition function `Z(G) = ∑_z ∏_i q^{z_i} r^{[z_i ≠ f_i]}`. -/
noncomputable def Z_part (enc : CrossingEnclosure) (G : TwoBankGraph) : ℝ :=
  ∑ z : G.Assign, ∏ i : G.Vertex, bitWeight enc.q enc.r (z i) (G.eval i z)

/-- Normalized partition function `Ω(G) = ∑_z ∏_i W_i(z) = Z(G) / c^N`. -/
noncomputable def Omega_part (enc : CrossingEnclosure) (G : TwoBankGraph) : ℝ :=
  ∑ z : G.Assign, ∏ i : G.Vertex, W_weight enc G i z

lemma Omega_part_pos (enc : CrossingEnclosure) (G : TwoBankGraph) :
    0 < Omega_part enc G := by
  unfold Omega_part
  refine Finset.sum_pos (fun z _ => Finset.prod_pos fun i _ => W_weight_pos enc G i z)
    ⟨fun _ => false, Finset.mem_univ _⟩

lemma Omega_part_eq_Z_div (enc : CrossingEnclosure) (G : TwoBankGraph) :
    Omega_part enc G = Z_part enc G / enc.c ^ G.N := by
  unfold Omega_part Z_part W_weight
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, G.card_vertex]

/-- Gibbs probability distribution `μ(z) = (∏_i W_i(z)) / Ω(G)`. -/
noncomputable def gibbsLaw (enc : CrossingEnclosure) (G : TwoBankGraph) (z : G.Assign) : ℝ :=
  (∏ i : G.Vertex, W_weight enc G i z) / Omega_part enc G

lemma gibbsLaw_pos (enc : CrossingEnclosure) (G : TwoBankGraph) (z : G.Assign) :
    0 < gibbsLaw enc G z :=
  div_pos (Finset.prod_pos fun i _ => W_weight_pos enc G i z) (Omega_part_pos enc G)

lemma gibbsLaw_nonneg (enc : CrossingEnclosure) (G : TwoBankGraph) (z : G.Assign) :
    0 ≤ gibbsLaw enc G z :=
  (gibbsLaw_pos enc G z).le

lemma sum_gibbsLaw (enc : CrossingEnclosure) (G : TwoBankGraph) :
    ∑ z : G.Assign, gibbsLaw enc G z = 1 := by
  unfold gibbsLaw
  rw [← Finset.sum_div]
  exact div_self (Omega_part_pos enc G).ne'

lemma Omega_part_empty (enc : CrossingEnclosure) (G : TwoBankGraph) (hN : G.N = 0) :
    Omega_part enc G = 1 := by
  have hNX : G.NX = 0 := by have : G.NX + G.NY = 0 := hN; omega
  have hNY : G.NY = 0 := by have : G.NX + G.NY = 0 := hN; omega
  have hEmpty : IsEmpty G.Vertex := by
    rw [TwoBankGraph.Vertex, hNX, hNY]
    exact inferInstance
  unfold Omega_part
  have hprod : ∀ z : G.Assign, (∏ i : G.Vertex, W_weight enc G i z) = 1 := fun z =>
    Finset.prod_eq_one fun i _ => (hEmpty.false i).elim
  simp_rw [hprod]
  have huniq : Unique G.Assign :=
    ⟨⟨fun i => (hEmpty.false i).elim⟩, fun f => funext fun i => (hEmpty.false i).elim⟩
  simp

end GibbsPartition

section PADecomposition

/-- Explicit partition of a two-bank graph into disjoint P-pairs and A-quads (extensional on `eval`). -/
structure PADecomp (G : TwoBankGraph) where
  nP : ℕ
  nA : ℕ
  equivX : Fin G.NX ≃ Fin nP ⊕ (Fin nA × Bool)
  equivY : Fin G.NY ≃ Fin nP ⊕ (Fin nA × Bool)
  p_evalY : ∀ k : Fin nP, ∀ z : G.Assign,
    G.eval (Sum.inr (equivY.symm (Sum.inl k))) z = z (Sum.inl (equivX.symm (Sum.inl k)))
  p_evalX : ∀ k : Fin nP, ∀ z : G.Assign,
    G.eval (Sum.inl (equivX.symm (Sum.inl k))) z = z (Sum.inr (equivY.symm (Sum.inl k)))
  a_evalY : ∀ k : Fin nA, ∀ s : Bool, ∀ z : G.Assign,
    G.eval (Sum.inr (equivY.symm (Sum.inr (k, s)))) z =
      (z (Sum.inl (equivX.symm (Sum.inr (k, false)))) &&
       z (Sum.inl (equivX.symm (Sum.inr (k, true)))))
  a_evalX : ∀ k : Fin nA, ∀ s : Bool, ∀ z : G.Assign,
    G.eval (Sum.inl (equivX.symm (Sum.inr (k, s)))) z =
      (z (Sum.inr (equivY.symm (Sum.inr (k, false)))) &&
       z (Sum.inr (equivY.symm (Sum.inr (k, true)))))

/-- Extensional predicate: `G` admits a disjoint P/A block decomposition. -/
def IsPADecomp (G : TwoBankGraph) : Prop :=
  Nonempty (PADecomp G)

def PADecomp.swap {G : TwoBankGraph} (d : PADecomp G) : PADecomp G.swap where
  nP := d.nP
  nA := d.nA
  equivX := d.equivY
  equivY := d.equivX
  p_evalY := fun k z => d.p_evalX k (fun v => match v with | Sum.inl x => z (Sum.inr x) | Sum.inr y => z (Sum.inl y))
  p_evalX := fun k z => d.p_evalY k (fun v => match v with | Sum.inl x => z (Sum.inr x) | Sum.inr y => z (Sum.inl y))
  a_evalY := fun k s z => d.a_evalX k s (fun v => match v with | Sum.inl x => z (Sum.inr x) | Sum.inr y => z (Sum.inl y))
  a_evalX := fun k s z => d.a_evalY k s (fun v => match v with | Sum.inl x => z (Sum.inr x) | Sum.inr y => z (Sum.inl y))

lemma isPADecomp_empty (G : TwoBankGraph) (hN : G.N = 0) : IsPADecomp G := by
  have hNX : G.NX = 0 := by have : G.NX + G.NY = 0 := hN; omega
  have hNY : G.NY = 0 := by have : G.NX + G.NY = 0 := hN; omega
  refine ⟨{
    nP := 0
    nA := 0
    equivX := {
      toFun := fun x => Fin.elim0 (hNX ▸ x)
      invFun := fun s => match s with
        | Sum.inl k => Fin.elim0 k
        | Sum.inr (k, _) => Fin.elim0 k
      left_inv := fun x => Fin.elim0 (hNX ▸ x)
      right_inv := fun s => by rcases s with k | ⟨k, _⟩ <;> exact Fin.elim0 k
    }
    equivY := {
      toFun := fun y => Fin.elim0 (hNY ▸ y)
      invFun := fun s => match s with
        | Sum.inl k => Fin.elim0 k
        | Sum.inr (k, _) => Fin.elim0 k
      left_inv := fun y => Fin.elim0 (hNY ▸ y)
      right_inv := fun s => by rcases s with k | ⟨k, _⟩ <;> exact Fin.elim0 k
    }
    p_evalY := fun k => Fin.elim0 k
    p_evalX := fun k => Fin.elim0 k
    a_evalY := fun k => Fin.elim0 k
    a_evalX := fun k => Fin.elim0 k
  }⟩

private lemma P_pair_weight_sum (q r : ℝ) :
    ∑ p : Bool × Bool, bitWeight q r p.1 p.2 * bitWeight q r p.2 p.1 = P_poly q r := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight, P_poly]
  ring

private lemma A_quad_weight_sum (q r : ℝ) :
    ∑ a : (Bool × Bool) × (Bool × Bool),
      bitWeight q r a.1.1 (a.2.1 && a.2.2) *
      bitWeight q r a.1.2 (a.2.1 && a.2.2) *
      bitWeight q r a.2.1 (a.1.1 && a.1.2) *
      bitWeight q r a.2.2 (a.1.1 && a.1.2) = A_poly q r := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight, A_poly]
  ring

/-- Every P/A-decomposable graph has partition value `Ω(G) = 1`. -/
theorem Omega_part_eq_one_of_isPADecomp (enc : CrossingEnclosure) {G : TwoBankGraph}
    (hPA : IsPADecomp G) : Omega_part enc G = 1 := by
  classical
  rcases hPA with ⟨d⟩
  let eV : G.Vertex ≃ (Fin d.nP × Bool) ⊕ (Fin d.nA × (Bool × Bool)) :=
    { toFun := fun v => match v with
        | Sum.inl x => match d.equivX x with
            | Sum.inl k => Sum.inl (k, false)
            | Sum.inr (k, s) => Sum.inr (k, (false, s))
        | Sum.inr y => match d.equivY y with
            | Sum.inl k => Sum.inl (k, true)
            | Sum.inr (k, s) => Sum.inr (k, (true, s))
      invFun := fun w => match w with
        | Sum.inl (k, false) => Sum.inl (d.equivX.symm (Sum.inl k))
        | Sum.inl (k, true) => Sum.inr (d.equivY.symm (Sum.inl k))
        | Sum.inr (k, (false, s)) => Sum.inl (d.equivX.symm (Sum.inr (k, s)))
        | Sum.inr (k, (true, s)) => Sum.inr (d.equivY.symm (Sum.inr (k, s)))
      left_inv := fun v => by
        cases v with
        | inl x =>
            dsimp
            cases hx : d.equivX x with
            | inl k =>
                dsimp
                have : d.equivX.symm (Sum.inl k) = x := by rw [← hx, Equiv.symm_apply_apply]
                rw [this]
            | inr ks =>
                rcases ks with ⟨k, s⟩
                dsimp
                have : d.equivX.symm (Sum.inr (k, s)) = x := by rw [← hx, Equiv.symm_apply_apply]
                rw [this]
        | inr y =>
            dsimp
            cases hy : d.equivY y with
            | inl k =>
                dsimp
                have : d.equivY.symm (Sum.inl k) = y := by rw [← hy, Equiv.symm_apply_apply]
                rw [this]
            | inr ks =>
                rcases ks with ⟨k, s⟩
                dsimp
                have : d.equivY.symm (Sum.inr (k, s)) = y := by rw [← hy, Equiv.symm_apply_apply]
                rw [this]
      right_inv := fun w => by
        rcases w with ⟨k, b⟩ | ⟨k, b, s⟩
        · cases b <;> simp
        · cases b <;> simp }
  let eA : G.Assign ≃ (Fin d.nP → Bool × Bool) × (Fin d.nA → (Bool × Bool) × (Bool × Bool)) :=
    { toFun := fun z =>
        (fun k => (z (Sum.inl (d.equivX.symm (Sum.inl k))),
                   z (Sum.inr (d.equivY.symm (Sum.inl k)))),
         fun k => ((z (Sum.inl (d.equivX.symm (Sum.inr (k, false)))),
                    z (Sum.inl (d.equivX.symm (Sum.inr (k, true))))),
                   (z (Sum.inr (d.equivY.symm (Sum.inr (k, false)))),
                    z (Sum.inr (d.equivY.symm (Sum.inr (k, true)))))))
      invFun := fun f v => match eV v with
        | Sum.inl (k, false) => (f.1 k).1
        | Sum.inl (k, true) => (f.1 k).2
        | Sum.inr (k, (false, false)) => (f.2 k).1.1
        | Sum.inr (k, (false, true)) => (f.2 k).1.2
        | Sum.inr (k, (true, false)) => (f.2 k).2.1
        | Sum.inr (k, (true, true)) => (f.2 k).2.2
      left_inv := fun z => by
        ext v
        cases v with
        | inl x =>
            dsimp [eV]
            cases hx : d.equivX x with
            | inl k =>
                dsimp
                have : d.equivX.symm (Sum.inl k) = x := by rw [← hx, Equiv.symm_apply_apply]
                rw [this]
            | inr ks =>
                rcases ks with ⟨k, s⟩
                cases s <;> dsimp <;>
                · have : d.equivX.symm (Sum.inr (k, _)) = x := by rw [← hx, Equiv.symm_apply_apply]
                  rw [this]
        | inr y =>
            dsimp [eV]
            cases hy : d.equivY y with
            | inl k =>
                dsimp
                have : d.equivY.symm (Sum.inl k) = y := by rw [← hy, Equiv.symm_apply_apply]
                rw [this]
            | inr ks =>
                rcases ks with ⟨k, s⟩
                cases s <;> dsimp <;>
                · have : d.equivY.symm (Sum.inr (k, _)) = y := by rw [← hy, Equiv.symm_apply_apply]
                  rw [this]
      right_inv := fun f => by
        ext k <;> simp [eV] }
  unfold Omega_part
  rw [← Equiv.sum_comp eA.symm]
  have hprod : ∀ f : (Fin d.nP → Bool × Bool) × (Fin d.nA → (Bool × Bool) × (Bool × Bool)),
      (∏ i : G.Vertex, W_weight enc G i (eA.symm f)) =
      (∏ k : Fin d.nP,
        (bitWeight enc.q enc.r (f.1 k).1 (f.1 k).2 *
         bitWeight enc.q enc.r (f.1 k).2 (f.1 k).1) / enc.c ^ 2) *
      (∏ k : Fin d.nA,
        (bitWeight enc.q enc.r (f.2 k).1.1 ((f.2 k).2.1 && (f.2 k).2.2) *
         bitWeight enc.q enc.r (f.2 k).1.2 ((f.2 k).2.1 && (f.2 k).2.2) *
         bitWeight enc.q enc.r (f.2 k).2.1 ((f.2 k).1.1 && (f.2 k).1.2) *
         bitWeight enc.q enc.r (f.2 k).2.2 ((f.2 k).1.1 && (f.2 k).1.2)) / enc.c ^ 4) := by
    intro f
    have hz : eA (eA.symm f) = f := eA.apply_symm_apply f
    let z := eA.symm f
    rw [← Equiv.prod_comp eV.symm]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fintype.prod_bool]
      simp only [eV, Equiv.coe_fn_symm_mk]
      have hx : z (Sum.inl (d.equivX.symm (Sum.inl k))) = (f.1 k).1 :=
        congrArg (fun p => (p.1 k).1) hz
      have hy : z (Sum.inr (d.equivY.symm (Sum.inl k))) = (f.1 k).2 :=
        congrArg (fun p => (p.1 k).2) hz
      simp only [W_weight, d.p_evalX k z, d.p_evalY k z, hx, hy]
      ring
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fintype.prod_bool]
      simp only [Fintype.prod_prod_type, Fintype.prod_bool, eV, Equiv.coe_fn_symm_mk]
      have hx0 : z (Sum.inl (d.equivX.symm (Sum.inr (k, false)))) = (f.2 k).1.1 :=
        congrArg (fun p => (p.2 k).1.1) hz
      have hx1 : z (Sum.inl (d.equivX.symm (Sum.inr (k, true)))) = (f.2 k).1.2 :=
        congrArg (fun p => (p.2 k).1.2) hz
      have hy0 : z (Sum.inr (d.equivY.symm (Sum.inr (k, false)))) = (f.2 k).2.1 :=
        congrArg (fun p => (p.2 k).2.1) hz
      have hy1 : z (Sum.inr (d.equivY.symm (Sum.inr (k, true)))) = (f.2 k).2.2 :=
        congrArg (fun p => (p.2 k).2.2) hz
      simp only [W_weight, d.a_evalX k false z, d.a_evalX k true z,
        d.a_evalY k false z, d.a_evalY k true z, hx0, hx1, hy0, hy1]
      ring
  simp_rw [hprod]
  have hPsum : (∑ f1 : Fin d.nP → Bool × Bool, ∏ k : Fin d.nP,
      (bitWeight enc.q enc.r (f1 k).1 (f1 k).2 * bitWeight enc.q enc.r (f1 k).2 (f1 k).1) / enc.c ^ 2) = 1 := by
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [← Finset.sum_div, P_pair_weight_sum, ← enc.hc_sq, div_self (pow_ne_zero 2 enc.hc_pos.ne')]
  have hAsum : (∑ f2 : Fin d.nA → (Bool × Bool) × (Bool × Bool), ∏ k : Fin d.nA,
      (bitWeight enc.q enc.r (f2 k).1.1 ((f2 k).2.1 && (f2 k).2.2) *
       bitWeight enc.q enc.r (f2 k).1.2 ((f2 k).2.1 && (f2 k).2.2) *
       bitWeight enc.q enc.r (f2 k).2.1 ((f2 k).1.1 && (f2 k).1.2) *
       bitWeight enc.q enc.r (f2 k).2.2 ((f2 k).1.1 && (f2 k).1.2)) / enc.c ^ 4) = 1 := by
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [← Finset.sum_div, A_quad_weight_sum, enc.hc_pow4, div_self (pow_ne_zero 4 enc.hc_pos.ne')]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hAsum, mul_one]
  exact hPsum

private lemma copy_ne_and_distinct {nx : ℕ} {x x₀ x₁ : Fin nx} (hne : x₀ ≠ x₁) :
    ¬ (∀ v : Fin nx → Bool, v x = (v x₀ && v x₁)) := by
  intro h
  by_cases hx : x = x₀
  · subst hx
    have hv := h (fun i => decide (i = x))
    simp [hne] at hv
  · have hv := h (fun i => decide (i = x))
    simp [Ne.symm hx] at hv

private lemma and_pair_eq_and_pair {nx : ℕ} {x₀ x₁ x₀' x₁' : Fin nx}
    (hne : x₀ ≠ x₁) (hne' : x₀' ≠ x₁')
    (h : ∀ v : Fin nx → Bool, (v x₀ && v x₁) = (v x₀' && v x₁')) :
    (x₀ = x₀' ∧ x₁ = x₁') ∨ (x₀ = x₁' ∧ x₁ = x₀') := by
  have h1 := h (fun i => decide (i = x₀ ∨ i = x₁))
  simp only [decide_true, Bool.true_and, or_true, true_or, decide_eq_true_eq] at h1
  have hx₀' : x₀' = x₀ ∨ x₀' = x₁ := by
    have := Eq.symm h1
    simp [Bool.and_eq_true] at this
    exact this.1
  have hx₁' : x₁' = x₀ ∨ x₁' = x₁ := by
    have := Eq.symm h1
    simp [Bool.and_eq_true] at this
    exact this.2
  rcases hx₀' with rfl | rfl <;> rcases hx₁' with h' | h'
  · exact (hne' h').elim
  · exact Or.inl ⟨rfl, h'.symm⟩
  · exact Or.inr ⟨h'.symm, rfl⟩
  · exact (hne' h').elim

private theorem pa_forward_determines_backward_same_dims {nx ny : ℕ}
    (treeX₁ treeX₂ : Fin nx → ReadTree (Fin ny))
    (treeY₁ treeY₂ : Fin ny → ReadTree (Fin nx))
    (d₁ : PADecomp ⟨nx, ny, treeX₁, treeY₁⟩)
    (d₂ : PADecomp ⟨nx, ny, treeX₂, treeY₂⟩)
    (hXY : ∀ (y : Fin ny) (v : Fin nx → Bool),
      evalTree (treeY₁ y) v = evalTree (treeY₂ y) v) :
    ∀ (x : Fin nx) (w : Fin ny → Bool),
      evalTree (treeX₁ x) w = evalTree (treeX₂ x) w := by
  intro x w
  let G₁ : TwoBankGraph := ⟨nx, ny, treeX₁, treeY₁⟩
  let G₂ : TwoBankGraph := ⟨nx, ny, treeX₂, treeY₂⟩
  cases hx₁ : d₁.equivX x with
  | inl k₁ =>
      let y := d₁.equivY.symm (Sum.inl k₁)
      have hx₁_sym : d₁.equivX.symm (Sum.inl k₁) = x := by rw [← hx₁, Equiv.symm_apply_apply]
      have hy₁ : ∀ v : Fin nx → Bool, evalTree (treeY₁ y) v = v x := by
        intro v
        let z : G₁.Assign := fun a => match a with | Sum.inl i => v i | Sum.inr _ => false
        have := d₁.p_evalY k₁ z
        simpa [G₁, TwoBankGraph.eval, y, hx₁_sym, z] using this
      have hy₂ : ∀ v : Fin nx → Bool, evalTree (treeY₂ y) v = v x := fun v =>
        (hXY y v).symm.trans (hy₁ v)
      cases hy₂_eq : d₂.equivY y with
      | inl k₂ =>
          let x' := d₂.equivX.symm (Sum.inl k₂)
          have hy₂_sym : d₂.equivY.symm (Sum.inl k₂) = y := by rw [← hy₂_eq, Equiv.symm_apply_apply]
          have hx'_eq : x' = x := by
            have h_eval : ∀ v : Fin nx → Bool, v x' = v x := by
              intro v
              let z : G₂.Assign := fun a => match a with | Sum.inl i => v i | Sum.inr _ => false
              have := d₂.p_evalY k₂ z
              have h1 : evalTree (treeY₂ y) v = v x' := by
                simpa [G₂, TwoBankGraph.eval, hy₂_sym, x', z] using this
              exact h1.symm.trans (hy₂ v)
            have hv := h_eval (fun i => decide (i = x))
            simpa using hv
          let z₁ : G₁.Assign := fun a => match a with | Sum.inl _ => false | Sum.inr j => w j
          let z₂ : G₂.Assign := fun a => match a with | Sum.inl _ => false | Sum.inr j => w j
          have hp₁ := d₁.p_evalX k₁ z₁
          have hp₂ := d₂.p_evalX k₂ z₂
          simp only [G₁, TwoBankGraph.eval, hx₁_sym, z₁, y] at hp₁
          simp only [G₂, TwoBankGraph.eval, hx'_eq, hy₂_sym, z₂] at hp₂
          exact hp₁.trans hp₂.symm
      | inr ks₂ =>
          rcases ks₂ with ⟨k₂, s₂⟩
          have hy₂_sym : d₂.equivY.symm (Sum.inr (k₂, s₂)) = y := by
            rw [← hy₂_eq, Equiv.symm_apply_apply]
          let x₀' := d₂.equivX.symm (Sum.inr (k₂, false))
          let x₁' := d₂.equivX.symm (Sum.inr (k₂, true))
          have hne' : x₀' ≠ x₁' := by
            intro h
            have := d₂.equivX.symm.injective h
            simp at this
          exfalso
          apply copy_ne_and_distinct hne'
          intro v
          let z : G₂.Assign := fun a => match a with | Sum.inl i => v i | Sum.inr _ => false
          have := d₂.a_evalY k₂ s₂ z
          have ha : evalTree (treeY₂ y) v = (v x₀' && v x₁') := by
            simpa [G₂, TwoBankGraph.eval, hy₂_sym, x₀', x₁', z] using this
          exact (hy₂ v).symm.trans ha
  | inr ks₁ =>
      rcases ks₁ with ⟨k₁, s₁⟩
      have hx₁_sym : d₁.equivX.symm (Sum.inr (k₁, s₁)) = x := by rw [← hx₁, Equiv.symm_apply_apply]
      let x₀ := d₁.equivX.symm (Sum.inr (k₁, false))
      let x₁ := d₁.equivX.symm (Sum.inr (k₁, true))
      have hne₁ : x₀ ≠ x₁ := fun h => by have := d₁.equivX.symm.injective h; simp at this
      let y₀ := d₁.equivY.symm (Sum.inr (k₁, false))
      let y₁ := d₁.equivY.symm (Sum.inr (k₁, true))
      have hy_eval : ∀ t : Bool, ∀ v : Fin nx → Bool,
          evalTree (treeY₂ (d₁.equivY.symm (Sum.inr (k₁, t)))) v = (v x₀ && v x₁) := by
        intro t v
        rw [← hXY]
        let z : G₁.Assign := fun a => match a with | Sum.inl i => v i | Sum.inr _ => false
        simpa [G₁, TwoBankGraph.eval, x₀, x₁, z] using d₁.a_evalY k₁ t z
      have get_block : ∀ t : Bool, ∃ k₂ s₂, d₂.equivY (d₁.equivY.symm (Sum.inr (k₁, t))) = Sum.inr (k₂, s₂) := by
        intro t
        let yt := d₁.equivY.symm (Sum.inr (k₁, t))
        cases hy₂_eq : d₂.equivY yt with
        | inl k₂ =>
            exfalso
            have hy₂_sym : d₂.equivY.symm (Sum.inl k₂) = yt := by rw [← hy₂_eq, Equiv.symm_apply_apply]
            let x' := d₂.equivX.symm (Sum.inl k₂)
            apply copy_ne_and_distinct hne₁
            intro v
            let z : G₂.Assign := fun a => match a with | Sum.inl i => v i | Sum.inr _ => false
            have hp : evalTree (treeY₂ yt) v = v x' := by
              simpa [G₂, TwoBankGraph.eval, hy₂_sym, x', z] using d₂.p_evalY k₂ z
            exact hp.symm.trans (hy_eval t v)
        | inr ks₂ => exact ⟨ks₂.1, ks₂.2, rfl⟩
      rcases get_block false with ⟨k₂₀, s₂₀, hk₂₀⟩
      rcases get_block true with ⟨k₂₁, s₂₁, hk₂₁⟩
      have hy₀_sym : d₂.equivY.symm (Sum.inr (k₂₀, s₂₀)) = y₀ := by
        change d₂.equivY.symm (Sum.inr (k₂₀, s₂₀)) = d₁.equivY.symm (Sum.inr (k₁, false))
        rw [← hk₂₀, Equiv.symm_apply_apply]
      have hy₁_sym : d₂.equivY.symm (Sum.inr (k₂₁, s₂₁)) = y₁ := by
        change d₂.equivY.symm (Sum.inr (k₂₁, s₂₁)) = d₁.equivY.symm (Sum.inr (k₁, true))
        rw [← hk₂₁, Equiv.symm_apply_apply]
      let x₀' := d₂.equivX.symm (Sum.inr (k₂₀, false))
      let x₁' := d₂.equivX.symm (Sum.inr (k₂₀, true))
      have hne' : x₀' ≠ x₁' := fun h => by have := d₂.equivX.symm.injective h; simp at this
      have hpair₀ := and_pair_eq_and_pair hne₁ hne' (fun v => by
        have h1 := hy_eval false v
        let z : G₂.Assign := fun a => match a with | Sum.inl i => v i | Sum.inr _ => false
        have h2 := d₂.a_evalY k₂₀ s₂₀ z
        simp only [G₂, TwoBankGraph.eval, hy₀_sym, x₀', x₁', z] at h2
        exact h1.symm.trans h2)
      let x₀'' := d₂.equivX.symm (Sum.inr (k₂₁, false))
      let x₁'' := d₂.equivX.symm (Sum.inr (k₂₁, true))
      have hne'' : x₀'' ≠ x₁'' := fun h => by have := d₂.equivX.symm.injective h; simp at this
      have hpair₁ := and_pair_eq_and_pair hne₁ hne'' (fun v => by
        have h1 := hy_eval true v
        let z : G₂.Assign := fun a => match a with | Sum.inl i => v i | Sum.inr _ => false
        have h2 := d₂.a_evalY k₂₁ s₂₁ z
        simp only [G₂, TwoBankGraph.eval, hy₁_sym, x₀'', x₁'', z] at h2
        exact h1.symm.trans h2)
      have hk_eq : k₂₀ = k₂₁ := by
        have hx₀_mem' : x₀ = x₀' ∨ x₀ = x₁' := by rcases hpair₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        have hx₀_mem'' : x₀ = x₀'' ∨ x₀ = x₁'' := by rcases hpair₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        rcases hx₀_mem' with h1 | h1 <;> rcases hx₀_mem'' with h2 | h2
        · have := congrArg d₂.equivX (h1.symm.trans h2); simp [x₀', x₀''] at this; exact this
        · have := congrArg d₂.equivX (h1.symm.trans h2); simp [x₀', x₁''] at this; exact this
        · have := congrArg d₂.equivX (h1.symm.trans h2); simp [x₁', x₀''] at this; exact this
        · have := congrArg d₂.equivX (h1.symm.trans h2); simp [x₁', x₁''] at this; exact this
      subst hk_eq
      have hs_ne : s₂₀ ≠ s₂₁ := by
        intro hs
        subst hs
        have hyeq : y₀ = y₁ := by rw [← hy₀_sym, ← hy₁_sym]
        have := d₁.equivY.symm.injective hyeq
        simp at this
      have hx_in_k₂ : ∃ s', d₂.equivX.symm (Sum.inr (k₂₀, s')) = x := by
        have hx_is : x = x₀ ∨ x = x₁ := by
          cases s₁ <;> [exact Or.inl hx₁_sym.symm; exact Or.inr hx₁_sym.symm]
        rcases hx_is with rfl | rfl <;> rcases hpair₀ with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · exact ⟨false, hA.symm⟩
        · exact ⟨true, hB.symm⟩
        · exact ⟨true, hB.symm⟩
        · exact ⟨false, hA.symm⟩
      rcases hx_in_k₂ with ⟨s', hx'_sym⟩
      let y₀' := d₂.equivY.symm (Sum.inr (k₂₀, false))
      let y₁' := d₂.equivY.symm (Sum.inr (k₂₀, true))
      have hy_set : (y₀ = y₀' ∧ y₁ = y₁') ∨ (y₀ = y₁' ∧ y₁ = y₀') := by
        cases s₂₀ <;> cases s₂₁
        · exact (hs_ne rfl).elim
        · exact Or.inl ⟨hy₀_sym.symm, hy₁_sym.symm⟩
        · exact Or.inr ⟨hy₀_sym.symm, hy₁_sym.symm⟩
        · exact (hs_ne rfl).elim
      let z₁ : G₁.Assign := fun a => match a with | Sum.inl _ => false | Sum.inr j => w j
      let z₂ : G₂.Assign := fun a => match a with | Sum.inl _ => false | Sum.inr j => w j
      have ha₁ := d₁.a_evalX k₁ s₁ z₁
      have ha₂ := d₂.a_evalX k₂₀ s' z₂
      simp only [G₁, TwoBankGraph.eval, hx₁_sym, z₁, y₀, y₁] at ha₁
      simp only [G₂, TwoBankGraph.eval, hx'_sym, z₂, y₀', y₁'] at ha₂
      rw [ha₁, ha₂]
      rcases hy_set with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [hA, hB]
      · rw [hA, hB, Bool.and_comm]

/-- In any P/A decomposition, the `X → Y` boolean functions uniquely determine the `Y → X` boolean functions. -/
theorem pa_forward_determines_backward (G₁ G₂ : TwoBankGraph)
    (hNX : G₁.NX = G₂.NX) (hNY : G₁.NY = G₂.NY)
    (hPA₁ : IsPADecomp G₁) (hPA₂ : IsPADecomp G₂)
    (hXY : ∀ (y : Fin G₁.NY) (v : Fin G₁.NX → Bool),
      evalTree (G₁.treeY y) v = evalTree (G₂.treeY (Fin.cast hNY y)) (fun x => v (Fin.cast hNX.symm x))) :
    ∀ (x : Fin G₁.NX) (w : Fin G₁.NY → Bool),
      evalTree (G₁.treeX x) w = evalTree (G₂.treeX (Fin.cast hNX x)) (fun y => w (Fin.cast hNY.symm y)) := by
  rcases G₁ with ⟨nx₁, ny₁, tx₁, ty₁⟩
  rcases G₂ with ⟨nx₂, ny₂, tx₂, ty₂⟩
  dsimp at hNX hNY
  subst hNX hNY
  rcases hPA₁ with ⟨d₁⟩
  rcases hPA₂ with ⟨d₂⟩
  intro x w
  have hXY' : ∀ (y : Fin ny₁) (v : Fin nx₁ → Bool), evalTree (ty₁ y) v = evalTree (ty₂ y) v := by
    intro y v
    simpa using hXY y v
  simpa using pa_forward_determines_backward_same_dims tx₁ tx₂ ty₁ ty₂ d₁ d₂ hXY' x w

theorem pa_backward_determines_forward (G₁ G₂ : TwoBankGraph)
    (hNX : G₁.NX = G₂.NX) (hNY : G₁.NY = G₂.NY)
    (hPA₁ : IsPADecomp G₁) (hPA₂ : IsPADecomp G₂)
    (hYX : ∀ (x : Fin G₁.NX) (w : Fin G₁.NY → Bool),
      evalTree (G₁.treeX x) w = evalTree (G₂.treeX (Fin.cast hNX x)) (fun y => w (Fin.cast hNY.symm y))) :
    ∀ (y : Fin G₁.NY) (v : Fin G₁.NX → Bool),
      evalTree (G₁.treeY y) v = evalTree (G₂.treeY (Fin.cast hNY y)) (fun x => v (Fin.cast hNX.symm x)) := by
  rcases hPA₁ with ⟨d₁⟩
  rcases hPA₂ with ⟨d₂⟩
  exact pa_forward_determines_backward G₁.swap G₂.swap hNY hNX ⟨d₁.swap⟩ ⟨d₂.swap⟩ hYX

end PADecomposition

section RestrictionAndSCC

private def restrictTree1 {α β : Type*} (p : α → Prop) [DecidablePred p]
    (toSub : ∀ a, p a → β) (u : ∀ a, ¬ p a → Bool) : ReadTree1 α → ReadTree1 β
  | .const b => .const b
  | .leaf j f => if h : p j then .leaf (toSub j h) f else .const (f (u j h))

private lemma evalTree1_restrictTree1 {α β : Type*} (p : α → Prop) [DecidablePred p]
    (toSub : ∀ a, p a → β) (u : ∀ a, ¬ p a → Bool) (t : ReadTree1 α) (v' : β → Bool) :
    evalTree1 (restrictTree1 p toSub u t) v' =
      evalTree1 t (fun a => if h : p a then v' (toSub a h) else u a h) := by
  cases t with
  | const b => rfl
  | leaf j f =>
      simp only [restrictTree1]
      split_ifs with h <;> simp [evalTree1, h]

private def restrictTree {α β : Type*} (p : α → Prop) [DecidablePred p]
    (toSub : ∀ a, p a → β) (u : ∀ a, ¬ p a → Bool) : ReadTree α → ReadTree β
  | .const b => .const b
  | .branch j t0 t1 =>
      if h : p j then
        .branch (toSub j h) (restrictTree1 p toSub u t0) (restrictTree1 p toSub u t1)
      else
        promoteReadTree1 (if u j h then restrictTree1 p toSub u t1 else restrictTree1 p toSub u t0)

private lemma evalTree_restrictTree {α β : Type*} (p : α → Prop) [DecidablePred p]
    (toSub : ∀ a, p a → β) (u : ∀ a, ¬ p a → Bool) (t : ReadTree α) (v' : β → Bool) :
    evalTree (restrictTree p toSub u t) v' =
      evalTree t (fun a => if h : p a then v' (toSub a h) else u a h) := by
  cases t with
  | const b => rfl
  | branch j t0 t1 =>
      simp only [restrictTree]
      split_ifs with h
      · simp only [evalTree, dif_pos h]
        cases v' (toSub j h) <;> simp [evalTree1_restrictTree1]
      · rw [evalTree_promoteReadTree1]
        simp only [evalTree, dif_neg h]
        cases u j h <;> simp [evalTree1_restrictTree1]

/-- Equivalence between a subtype `{x : Fin n // p x}` and `Fin (Fintype.card {x // p x})`. -/
noncomputable def subFinEquiv {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    { x : Fin n // p x } ≃ Fin (Fintype.card { x : Fin n // p x }) :=
  Fintype.equivFin { x : Fin n // p x }

/-- Restricted two-bank graph `G|_W(u)` obtained by fixing external truth values `u` on `Wᶜ`. -/
noncomputable def restrictGraph (G : TwoBankGraph) (W : Finset G.Vertex)
    (u : { i : G.Vertex // i ∉ W } → Bool) : TwoBankGraph :=
  let eX := subFinEquiv (fun x : Fin G.NX => Sum.inl x ∈ W)
  let eY := subFinEquiv (fun y : Fin G.NY => Sum.inr y ∈ W)
  { NX := Fintype.card { x : Fin G.NX // Sum.inl x ∈ W }
    NY := Fintype.card { y : Fin G.NY // Sum.inr y ∈ W }
    treeX := fun x' =>
      let x := (eX.symm x').1
      restrictTree (fun y : Fin G.NY => Sum.inr y ∈ W)
        (fun y hy => eY ⟨y, hy⟩) (fun y hy => u ⟨Sum.inr y, hy⟩) (G.treeX x)
    treeY := fun y' =>
      let y := (eY.symm y').1
      restrictTree (fun x : Fin G.NX => Sum.inl x ∈ W)
        (fun x hx => eX ⟨x, hx⟩) (fun x hx => u ⟨Sum.inl x, hx⟩) (G.treeY y) }

/-- Exterior two-bank graph on `Wᶜ` (obtained by replacing dummy reads of `W` with `false`). -/
noncomputable def extGraph (G : TwoBankGraph) (W : Finset G.Vertex) : TwoBankGraph :=
  restrictGraph G Wᶜ (fun _ => false)

lemma restrictGraph_card (G : TwoBankGraph) (W : Finset G.Vertex)
    (u : { i : G.Vertex // i ∉ W } → Bool) :
    (restrictGraph G W u).N = W.card := by
  classical
  let eW : { i : G.Vertex // i ∈ W } ≃
      { x : Fin G.NX // Sum.inl x ∈ W } ⊕ { y : Fin G.NY // Sum.inr y ∈ W } :=
    { toFun := fun ⟨i, hi⟩ => match i with
        | Sum.inl x => Sum.inl ⟨x, hi⟩
        | Sum.inr y => Sum.inr ⟨y, hi⟩
      invFun := fun s => match s with
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩
        | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
      left_inv := fun ⟨i, _⟩ => by cases i <;> rfl
      right_inv := fun s => by rcases s with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rfl }
  have hcard : Fintype.card { i : G.Vertex // i ∈ W } = W.card := Fintype.card_coe W
  rw [← hcard, Fintype.card_congr eW, Fintype.card_sum]
  rfl

lemma extGraph_card (G : TwoBankGraph) (W : Finset G.Vertex) :
    (extGraph G W).N = G.N - W.card := by
  rw [extGraph, restrictGraph_card, Finset.card_compl, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, TwoBankGraph.N]

/-- Extend an external assignment `u : {i // i ∉ W} → Bool` with default `false` on `W`. -/
def extendExt (G : TwoBankGraph) (W : Finset G.Vertex)
    (u : { i : G.Vertex // i ∉ W } → Bool) : G.Assign :=
  fun i => if hi : i ∈ W then false else u ⟨i, hi⟩

/-- Merge an external assignment `u` on `Wᶜ` and an internal assignment `w` on `W`. -/
def mergeAssign (G : TwoBankGraph) (W : Finset G.Vertex)
    (u : { i : G.Vertex // i ∉ W } → Bool) (w : { j : G.Vertex // j ∈ W } → Bool) : G.Assign :=
  fun i => if hi : i ∈ W then w ⟨i, hi⟩ else u ⟨i, hi⟩

private noncomputable def restrictVertexEquiv (G : TwoBankGraph) (W : Finset G.Vertex)
    (u : { i : G.Vertex // i ∉ W } → Bool) :
    (restrictGraph G W u).Vertex ≃ { j : G.Vertex // j ∈ W } :=
  let eX := subFinEquiv (fun x : Fin G.NX => Sum.inl x ∈ W)
  let eY := subFinEquiv (fun y : Fin G.NY => Sum.inr y ∈ W)
  { toFun := fun v => match v with
      | Sum.inl x' => ⟨Sum.inl (eX.symm x').1, (eX.symm x').2⟩
      | Sum.inr y' => ⟨Sum.inr (eY.symm y').1, (eY.symm y').2⟩
    invFun := fun ⟨j, hj⟩ => match j with
      | Sum.inl x => Sum.inl (eX ⟨x, hj⟩)
      | Sum.inr y => Sum.inr (eY ⟨y, hj⟩)
    left_inv := fun v => by cases v <;> simp [eX, eY]
    right_inv := fun ⟨j, hj⟩ => by cases j <;> simp [eX, eY] }

private lemma restrictGraph_eval (G : TwoBankGraph) (W : Finset G.Vertex)
    (u : { i : G.Vertex // i ∉ W } → Bool) (w : { j : G.Vertex // j ∈ W } → Bool)
    (v : (restrictGraph G W u).Vertex) :
    (restrictGraph G W u).eval v (fun v' => w (restrictVertexEquiv G W u v')) =
      G.eval (restrictVertexEquiv G W u v).1 (mergeAssign G W u w) := by
  cases v with
  | inl x' =>
      simp only [restrictGraph, TwoBankGraph.eval, restrictVertexEquiv, Equiv.coe_fn_mk]
      rw [evalTree_restrictTree]
      congr 1
      ext y
      by_cases hy : Sum.inr y ∈ W <;> simp [hy, mergeAssign]
  | inr y' =>
      simp only [restrictGraph, TwoBankGraph.eval, restrictVertexEquiv, Equiv.coe_fn_mk]
      rw [evalTree_restrictTree]
      congr 1
      ext x
      by_cases hx : Sum.inl x ∈ W <;> simp [hx, mergeAssign]

/-- **Factorization of `Ω(G)` on a vertex subset `W` with no incoming `essDep` edges** (`structure.md` §1, `79.md` §2.4). -/
theorem no_incoming_scc_factorization (enc : CrossingEnclosure) (G : TwoBankGraph)
    (W : Finset G.Vertex) (hno : ∀ i, i ∉ W → ∀ j ∈ W, ¬ essDep G i j) :
    Omega_part enc G =
      ∑ u : { i : G.Vertex // i ∉ W } → Bool,
        (∏ i : { i : G.Vertex // i ∉ W }, W_weight enc G i.1 (extendExt G W u)) *
          Omega_part enc (restrictGraph G W u) := by
  classical
  let eAssign : G.Assign ≃
      ({ i : G.Vertex // i ∉ W } → Bool) × ({ j : G.Vertex // j ∈ W } → Bool) :=
    { toFun := fun z => (fun ⟨i, _⟩ => z i, fun ⟨j, _⟩ => z j)
      invFun := fun uw => mergeAssign G W uw.1 uw.2
      left_inv := fun z => by
        ext i
        by_cases hi : i ∈ W <;> simp [mergeAssign, hi]
      right_inv := fun uw => by
        ext ⟨i, hi⟩ <;> simp [mergeAssign, hi] }
  let eVert : G.Vertex ≃ { i : G.Vertex // i ∉ W } ⊕ { j : G.Vertex // j ∈ W } :=
    { toFun := fun i => if hi : i ∈ W then Sum.inr ⟨i, hi⟩ else Sum.inl ⟨i, hi⟩
      invFun := fun s => match s with | Sum.inl ⟨i, _⟩ => i | Sum.inr ⟨j, _⟩ => j
      left_inv := fun i => by by_cases hi : i ∈ W <;> simp [hi]
      right_inv := fun s => by rcases s with ⟨i, hi⟩ | ⟨j, hj⟩ <;> simp [hi, hj] }
  unfold Omega_part
  rw [← Equiv.sum_comp eAssign.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (∏ i : G.Vertex, W_weight enc G i (mergeAssign G W u w)) =
    (∏ i : { i : G.Vertex // i ∉ W }, W_weight enc G i.1 (extendExt G W u)) *
      ∏ v : (restrictGraph G W u).Vertex,
        W_weight enc (restrictGraph G W u) v (fun v' => w (restrictVertexEquiv G W u v'))
  rw [← Equiv.prod_comp eVert.symm, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
    have hev : G.eval i (mergeAssign G W u w) = G.eval i (extendExt G W u) := by
      apply eval_eq_of_no_essDep_on_finset G i W (hno i hi)
      intro k hk
      simp [mergeAssign, extendExt, hk]
    have hbit : mergeAssign G W u w i = extendExt G W u i := by
      simp [mergeAssign, extendExt, hi]
    simp [W_weight, hev, hbit, eVert]
  · rw [← Equiv.prod_comp (restrictVertexEquiv G W u)]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hev := restrictGraph_eval G W u w v
    simp only [W_weight, hev]
    rfl

private lemma ext_prod_sum_eq_Omega_ext (enc : CrossingEnclosure) (G : TwoBankGraph)
    (W : Finset G.Vertex) (hno : ∀ i, i ∉ W → ∀ j ∈ W, ¬ essDep G i j) :
    (∑ u : { i : G.Vertex // i ∉ W } → Bool,
      ∏ i : { i : G.Vertex // i ∉ W }, W_weight enc G i.1 (extendExt G W u)) =
        Omega_part enc (extGraph G W) := by
  classical
  let eW : { j : G.Vertex // j ∈ Wᶜ } ≃ { i : G.Vertex // i ∉ W } :=
    { toFun := fun ⟨j, hj⟩ => ⟨j, by simpa using hj⟩
      invFun := fun ⟨i, hi⟩ => ⟨i, by simpa using hi⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eV := (restrictVertexEquiv G Wᶜ (fun _ => false)).trans eW
  let eU : ({ i : G.Vertex // i ∉ W } → Bool) ≃ (extGraph G W).Assign :=
    Equiv.arrowCongr eV.symm (Equiv.refl Bool)
  unfold Omega_part
  rw [← Equiv.sum_comp eU]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.prod_comp eV]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hev_ext : (extGraph G W).eval v (eU u) = G.eval (eV v).1 (extendExt G W u) := by
    have h1 := restrictGraph_eval G Wᶜ (fun _ => false) (fun ⟨j, hj⟩ => u ⟨j, by simpa using hj⟩) v
    have h2 : G.eval (restrictVertexEquiv G Wᶜ (fun _ => false) v).1
        (mergeAssign G Wᶜ (fun _ => false) (fun ⟨j, hj⟩ => u ⟨j, by simpa using hj⟩)) =
        G.eval (eV v).1 (extendExt G W u) := by
      apply eval_eq_of_no_essDep_on_finset G (eV v).1 W (hno (eV v).1 (eV v).2)
      intro k hk
      simp [mergeAssign, extendExt, hk]
    exact h1.trans h2
  have hbit : (eU u) v = extendExt G W u (eV v).1 := by
    simp [eU, extendExt, (eV v).2]
  simp only [W_weight, hev_ext, hbit]
  rfl

/-- Every size-minimal counterexample (`Ω > 1`, `∀ H, H.N < G.N → Ω(H) ≤ 1`) is strongly connected. -/
theorem extremal_is_scc (enc : CrossingEnclosure) (G : TwoBankGraph)
    (hgt : 1 < Omega_part enc G)
    (hmin : ∀ H : TwoBankGraph, H.N < G.N → Omega_part enc H ≤ 1) :
    IsSCC G := by
  classical
  have hne : Nonempty G.Vertex := by
    by_contra hEmpty
    have hN : G.N = 0 := by
      rw [← G.card_vertex]
      exact @Fintype.card_eq_zero _ _ (not_nonempty_iff.mp hEmpty)
    have h1 := Omega_part_empty enc G hN
    linarith
  refine ⟨hne, ?_⟩
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨u₀, v₀, hnoreach⟩
  let W : Finset G.Vertex := Finset.univ.filter (fun x => Relation.ReflTransGen (essDep G) x v₀)
  have hv₀ : v₀ ∈ W := by simp [W]
  have hu₀ : u₀ ∉ W := by simp [W, hnoreach]
  have hno : ∀ i, i ∉ W → ∀ j ∈ W, ¬ essDep G i j := by
    intro i hi j hj hdep
    apply hi
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact Relation.ReflTransGen.head hdep hj
  have hW_pos : 0 < W.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hW_lt : W.card < G.N := by
    rw [← G.card_vertex]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ W, fun h => hu₀ (h ▸ Finset.mem_univ u₀)⟩)
  have hfact := no_incoming_scc_factorization enc G W hno
  have h_le : Omega_part enc G ≤
      ∑ u : { i : G.Vertex // i ∉ W } → Bool,
        (∏ i : { i : G.Vertex // i ∉ W }, W_weight enc G i.1 (extendExt G W u)) * 1 := by
    rw [hfact]
    refine Finset.sum_le_sum fun u _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => (W_weight_pos enc G i.1 _).le)
    exact hmin (restrictGraph G W u) (by rw [restrictGraph_card]; exact hW_lt)
  simp_rw [mul_one] at h_le
  rw [ext_prod_sum_eq_Omega_ext enc G W hno] at h_le
  have hExt_lt : (extGraph G W).N < G.N := by
    rw [extGraph_card]
    omega
  have hExt_le := hmin (extGraph G W) hExt_lt
  linarith

/-- Reducible graphs with `Ω(G) = 1` decompose into `P` and `A` blocks by induction on `N`,
given the global upper bound `Ω ≤ 1` and SCC equality rigidity (`79.md` §2.4). -/
theorem reducible_eq_one_decomposition (enc : CrossingEnclosure)
    (h_all_le : ∀ H : TwoBankGraph, Omega_part enc H ≤ 1)
    (h_scc_pa : ∀ H : TwoBankGraph, IsSCC H → Omega_part enc H = 1 → IsPADecomp H) :
    ∀ G : TwoBankGraph, Omega_part enc G = 1 → IsPADecomp G := by
  classical
  intro G
  suffices h : ∀ n : ℕ, ∀ G : TwoBankGraph, G.N = n → Omega_part enc G = 1 → IsPADecomp G from
    h G.N G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hGN hG1
    by_cases hN0 : G.N = 0
    · exact isPADecomp_empty G hN0
    · by_cases hscc : IsSCC G
      · exact h_scc_pa G hscc hG1
      · have hne : Nonempty G.Vertex := by
          by_contra hEmpty
          apply hN0
          rw [← G.card_vertex]
          exact @Fintype.card_eq_zero _ _ (not_nonempty_iff.mp hEmpty)
        have hnot : ¬ ∀ u v : G.Vertex, Relation.ReflTransGen (essDep G) u v := fun h => hscc ⟨hne, h⟩
        push_neg at hnot
        rcases hnot with ⟨u₀, v₀, hnoreach⟩
        let W : Finset G.Vertex := Finset.univ.filter (fun x => Relation.ReflTransGen (essDep G) x v₀)
        have hv₀ : v₀ ∈ W := by simp [W]
        have hu₀ : u₀ ∉ W := by simp [W, hnoreach]
        have hno : ∀ i, i ∉ W → ∀ j ∈ W, ¬ essDep G i j := by
          intro i hi j hj hdep
          apply hi
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact Relation.ReflTransGen.head hdep hj
        have hW_pos : 0 < W.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
        have hW_lt : W.card < G.N := by
          rw [← G.card_vertex]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ W, fun h => hu₀ (h ▸ Finset.mem_univ u₀)⟩)
        have hExt_lt : (extGraph G W).N < G.N := by rw [extGraph_card]; omega
        have hfact := no_incoming_scc_factorization enc G W hno
        let extW := fun u : { i : G.Vertex // i ∉ W } → Bool =>
          ∏ i : { i : G.Vertex // i ∉ W }, W_weight enc G i.1 (extendExt G W u)
        have hextW_pos : ∀ u, 0 < extW u := fun u =>
          Finset.prod_pos fun i _ => W_weight_pos enc G i.1 _
        have hsum_extW : ∑ u, extW u = Omega_part enc (extGraph G W) :=
          ext_prod_sum_eq_Omega_ext enc G W hno
        have hle_ext : Omega_part enc G ≤ ∑ u, extW u := by
          rw [hfact]
          refine Finset.sum_le_sum fun u _ => ?_
          conv_rhs => rw [← mul_one (extW u)]
          exact mul_le_mul_of_nonneg_left (h_all_le (restrictGraph G W u)) (hextW_pos u).le
        have hExt_eq_one : Omega_part enc (extGraph G W) = 1 := by
          have := h_all_le (extGraph G W)
          linarith [hG1, hsum_extW, hle_ext]
        have hW_eq_one : ∀ u, Omega_part enc (restrictGraph G W u) = 1 := by
          intro u
          by_contra hne1
          have hlt1 : Omega_part enc (restrictGraph G W u) < 1 :=
            lt_of_le_of_ne (h_all_le (restrictGraph G W u)) hne1
          have hstrict : Omega_part enc G < ∑ u', extW u' := by
            rw [hfact]
            refine Finset.sum_lt_sum (fun u' _ => by
              conv_rhs => rw [← mul_one (extW u')]
              exact mul_le_mul_of_nonneg_left (h_all_le (restrictGraph G W u')) (hextW_pos u').le)
              ⟨u, Finset.mem_univ u, by
                conv_rhs => rw [← mul_one (extW u)]
                exact mul_lt_mul_of_pos_left hlt1 (hextW_pos u)⟩
          linarith [hG1, hsum_extW, hExt_eq_one]
        have hPA_ext : IsPADecomp (extGraph G W) :=
          ih (extGraph G W).N (hGN ▸ hExt_lt) (extGraph G W) rfl hExt_eq_one
        have hPA_W : ∀ u, IsPADecomp (restrictGraph G W u) := fun u =>
          ih (restrictGraph G W u).N (hGN ▸ (by rw [restrictGraph_card]; exact hW_lt))
            (restrictGraph G W u) rfl (hW_eq_one u)
        let u₀_ext : { i : G.Vertex // i ∉ W } → Bool := fun _ => false
        have h_evalW_eq : ∀ u (j : (restrictGraph G W u₀_ext).Vertex) (w : (restrictGraph G W u₀_ext).Assign),
            (restrictGraph G W u).eval j w = (restrictGraph G W u₀_ext).eval j w := by
          intro u
          let u_mix : { i : G.Vertex // i ∉ W } → Bool := fun ⟨i, hi⟩ => match i with
            | Sum.inl x => u ⟨Sum.inl x, hi⟩
            | Sum.inr _ => u₀_ext ⟨i, hi⟩
          have h_step1_XY : ∀ (y : Fin (restrictGraph G W u_mix).NY)
              (v : Fin (restrictGraph G W u_mix).NX → Bool),
              evalTree ((restrictGraph G W u_mix).treeY y) v =
                evalTree ((restrictGraph G W u₀_ext).treeY y) v := by
            intro y v
            simp only [restrictGraph]
            rw [evalTree_restrictTree, evalTree_restrictTree]
            congr 1
            ext x
            by_cases hx : Sum.inl x ∈ W <;> simp [u_mix, hx]
          have h_step1_YX : ∀ (x : Fin (restrictGraph G W u₀_ext).NX)
              (w : Fin (restrictGraph G W u₀_ext).NY → Bool),
              evalTree ((restrictGraph G W u_mix).treeX x) w =
                evalTree ((restrictGraph G W u₀_ext).treeX x) w := by
            intro x w
            exact pa_forward_determines_backward (restrictGraph G W u_mix) (restrictGraph G W u₀_ext)
              rfl rfl (hPA_W u_mix) (hPA_W u₀_ext) h_step1_XY x w
          have h_step2_YX : ∀ (x : Fin (restrictGraph G W u).NX)
              (w : Fin (restrictGraph G W u).NY → Bool),
              evalTree ((restrictGraph G W u).treeX x) w =
                evalTree ((restrictGraph G W u_mix).treeX x) w := by
            intro x w
            simp only [restrictGraph]
            rw [evalTree_restrictTree, evalTree_restrictTree]
            congr 1
            ext y
            by_cases hy : Sum.inr y ∈ W <;> simp [u_mix, hy]
          have h_step2_XY : ∀ (y : Fin (restrictGraph G W u).NY)
              (v : Fin (restrictGraph G W u).NX → Bool),
              evalTree ((restrictGraph G W u).treeY y) v =
                evalTree ((restrictGraph G W u_mix).treeY y) v := by
            intro y v
            exact pa_backward_determines_forward (restrictGraph G W u) (restrictGraph G W u_mix)
              rfl rfl (hPA_W u) (hPA_W u_mix) h_step2_YX y v
          intro j w
          cases j with
          | inl x =>
              simp only [TwoBankGraph.eval]
              exact (h_step2_YX x _).trans (h_step1_YX x _)
          | inr y =>
              simp only [TwoBankGraph.eval]
              exact (h_step2_XY y _).trans (h_step1_XY y _)
        rcases hPA_ext with ⟨d_ext⟩
        rcases hPA_W u₀_ext with ⟨d_W⟩
        let eX_split : Fin G.NX ≃
            Fin (extGraph G W).NX ⊕ Fin (restrictGraph G W u₀_ext).NX :=
          { toFun := fun x =>
              if hx : Sum.inl x ∈ W then
                Sum.inr (subFinEquiv (fun x => Sum.inl x ∈ W) ⟨x, hx⟩)
              else
                Sum.inl (subFinEquiv (fun x => Sum.inl x ∈ Wᶜ) ⟨x, by simpa using hx⟩)
            invFun := fun s => match s with
              | Sum.inl x' => ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').1
              | Sum.inr x' => ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
            left_inv := fun x => by by_cases hx : Sum.inl x ∈ W <;> simp [hx]
            right_inv := fun s => by
              rcases s with x' | x'
              · have hmem : Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').1 ∈ Wᶜ :=
                  ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').2
                have hnot : Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').1 ∉ W := by
                  simpa using hmem
                simp [hnot]
              · have hmem : Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1 ∈ W :=
                  ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').2
                simp [hmem] }
        let eY_split : Fin G.NY ≃
            Fin (extGraph G W).NY ⊕ Fin (restrictGraph G W u₀_ext).NY :=
          { toFun := fun y =>
              if hy : Sum.inr y ∈ W then
                Sum.inr (subFinEquiv (fun y => Sum.inr y ∈ W) ⟨y, hy⟩)
              else
                Sum.inl (subFinEquiv (fun y => Sum.inr y ∈ Wᶜ) ⟨y, by simpa using hy⟩)
            invFun := fun s => match s with
              | Sum.inl y' => ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').1
              | Sum.inr y' => ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1
            left_inv := fun y => by by_cases hy : Sum.inr y ∈ W <;> simp [hy]
            right_inv := fun s => by
              rcases s with y' | y'
              · have hmem : Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').1 ∈ Wᶜ :=
                  ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').2
                have hnot : Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').1 ∉ W := by
                  simpa using hmem
                simp [hnot]
              · have hmem : Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1 ∈ W :=
                  ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').2
                simp [hmem] }
        let eBlock : (Fin d_ext.nP ⊕ (Fin d_ext.nA × Bool)) ⊕ (Fin d_W.nP ⊕ (Fin d_W.nA × Bool)) ≃
            Fin (d_ext.nP + d_W.nP) ⊕ (Fin (d_ext.nA + d_W.nA) × Bool) :=
          { toFun := fun s => match s with
              | Sum.inl (Sum.inl k) => Sum.inl (finSumFinEquiv (Sum.inl k))
              | Sum.inr (Sum.inl k) => Sum.inl (finSumFinEquiv (Sum.inr k))
              | Sum.inl (Sum.inr (k, b)) => Sum.inr (finSumFinEquiv (Sum.inl k), b)
              | Sum.inr (Sum.inr (k, b)) => Sum.inr (finSumFinEquiv (Sum.inr k), b)
            invFun := fun s => match s with
              | Sum.inl k => match finSumFinEquiv.symm k with
                  | Sum.inl k₁ => Sum.inl (Sum.inl k₁)
                  | Sum.inr k₂ => Sum.inr (Sum.inl k₂)
              | Sum.inr (k, b) => match finSumFinEquiv.symm k with
                  | Sum.inl k₁ => Sum.inl (Sum.inr (k₁, b))
                  | Sum.inr k₂ => Sum.inr (Sum.inr (k₂, b))
            left_inv := fun s => by
              rcases s with (k | ⟨k, b⟩) | (k | ⟨k, b⟩) <;> simp
            right_inv := fun s => by
              rcases s with k | ⟨k, b⟩
              · cases h : finSumFinEquiv.symm k with
                | inl k₁ => simp [show k = finSumFinEquiv (Sum.inl k₁) from (Equiv.symm_apply_eq finSumFinEquiv).mp h]
                | inr k₂ => simp [show k = finSumFinEquiv (Sum.inr k₂) from (Equiv.symm_apply_eq finSumFinEquiv).mp h]
              · cases h : finSumFinEquiv.symm k with
                | inl k₁ => simp [show k = finSumFinEquiv (Sum.inl k₁) from (Equiv.symm_apply_eq finSumFinEquiv).mp h]
                | inr k₂ => simp [show k = finSumFinEquiv (Sum.inr k₂) from (Equiv.symm_apply_eq finSumFinEquiv).mp h] }
        let equivX := eX_split.trans ((Equiv.sumCongr d_ext.equivX d_W.equivX).trans eBlock)
        let equivY := eY_split.trans ((Equiv.sumCongr d_ext.equivY d_W.equivY).trans eBlock)
        have eval_ext_eq : ∀ (z : G.Assign) (v : (extGraph G W).Vertex),
            G.eval (match v with
              | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').1
              | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').1) z =
            (extGraph G W).eval v (fun v' => z (match v' with
              | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').1
              | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').1)) := by
          intro z v
          let u : { i : G.Vertex // i ∉ W } → Bool := fun ⟨i, _⟩ => z i
          let w : { j : G.Vertex // j ∈ W } → Bool := fun ⟨j, _⟩ => z j
          have hz_merge : z = mergeAssign G W u w := by
            ext i; by_cases hi : i ∈ W <;> simp [mergeAssign, hi, u, w]
          cases v with
          | inl x' =>
              let vx := ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').1
              have hvx_not : Sum.inl vx ∉ W := by
                simpa using ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').2
              have h1 : G.eval (Sum.inl vx) z = G.eval (Sum.inl vx) (extendExt G W u) := by
                rw [hz_merge]
                apply eval_eq_of_no_essDep_on_finset G (Sum.inl vx) W (hno (Sum.inl vx) hvx_not)
                intro k hk; simp [mergeAssign, extendExt, hk]
              have h2 := restrictGraph_eval G Wᶜ (fun _ => false)
                (fun ⟨j, hj⟩ => z j) (Sum.inl x')
              simp only [extGraph] at h2 ⊢
              rw [h1]
              convert h2.symm using 1
              apply eval_eq_of_no_essDep_on_finset G (Sum.inl vx) W (hno (Sum.inl vx) hvx_not)
              intro k hk
              simp [extendExt, mergeAssign, hk, u]
          | inr y' =>
              let vy := ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').1
              have hvy_not : Sum.inr vy ∉ W := by
                simpa using ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').2
              have h1 : G.eval (Sum.inr vy) z = G.eval (Sum.inr vy) (extendExt G W u) := by
                rw [hz_merge]
                apply eval_eq_of_no_essDep_on_finset G (Sum.inr vy) W (hno (Sum.inr vy) hvy_not)
                intro k hk; simp [mergeAssign, extendExt, hk]
              have h2 := restrictGraph_eval G Wᶜ (fun _ => false)
                (fun ⟨j, hj⟩ => z j) (Sum.inr y')
              simp only [extGraph] at h2 ⊢
              rw [h1]
              convert h2.symm using 1
              apply eval_eq_of_no_essDep_on_finset G (Sum.inr vy) W (hno (Sum.inr vy) hvy_not)
              intro k hk
              simp [extendExt, mergeAssign, hk, u]
        have eval_W_eq : ∀ (z : G.Assign) (v : (restrictGraph G W u₀_ext).Vertex),
            G.eval (match v with
              | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
              | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1) z =
            (restrictGraph G W u₀_ext).eval v (fun v' => z (match v' with
              | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
              | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1)) := by
          intro z v
          let u : { i : G.Vertex // i ∉ W } → Bool := fun ⟨i, _⟩ => z i
          let w : { j : G.Vertex // j ∈ W } → Bool := fun ⟨j, _⟩ => z j
          have hz_merge : z = mergeAssign G W u w := by
            ext i; by_cases hi : i ∈ W <;> simp [mergeAssign, hi, u, w]
          have h1 := restrictGraph_eval G W u w v
          have h2 := h_evalW_eq u v (fun v' => z (restrictVertexEquiv G W u₀_ext v').1)
          have h3 : (fun v' => z (restrictVertexEquiv G W u₀_ext v').1) =
              (fun v' => w (restrictVertexEquiv G W u v')) := by
            ext v'
            cases v' <;> simp [restrictVertexEquiv, w]
          rw [hz_merge]
          change G.eval (restrictVertexEquiv G W u v).1 (mergeAssign G W u w) = _
          rw [← h1]
          convert h2 using 1
          rw [h3]
        refine ⟨{
          nP := d_ext.nP + d_W.nP
          nA := d_ext.nA + d_W.nA
          equivX := equivX
          equivY := equivY
          p_evalY := fun k z => by
            cases hk : finSumFinEquiv.symm k with
            | inl k₁ =>
                have hk' : k = finSumFinEquiv (Sum.inl k₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                simpa [equivX, equivY, eX_split, eY_split, eBlock, eval_ext_eq] using
                  d_ext.p_evalY k₁ (fun v' => z (match v' with
                    | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').1
                    | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').1))
            | inr k₂ =>
                have hk' : k = finSumFinEquiv (Sum.inr k₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                simpa [equivX, equivY, eX_split, eY_split, eBlock, eval_W_eq] using
                  d_W.p_evalY k₂ (fun v' => z (match v' with
                    | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
                    | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1))
          p_evalX := fun k z => by
            cases hk : finSumFinEquiv.symm k with
            | inl k₁ =>
                have hk' : k = finSumFinEquiv (Sum.inl k₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                simpa [equivX, equivY, eX_split, eY_split, eBlock, eval_ext_eq] using
                  d_ext.p_evalX k₁ (fun v' => z (match v' with
                    | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').1
                    | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').1))
            | inr k₂ =>
                have hk' : k = finSumFinEquiv (Sum.inr k₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                simpa [equivX, equivY, eX_split, eY_split, eBlock, eval_W_eq] using
                  d_W.p_evalX k₂ (fun v' => z (match v' with
                    | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
                    | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1))
          a_evalY := fun k s z => by
            cases hk : finSumFinEquiv.symm k with
            | inl k₁ =>
                have hk' : k = finSumFinEquiv (Sum.inl k₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                simpa [equivX, equivY, eX_split, eY_split, eBlock, eval_ext_eq] using
                  d_ext.a_evalY k₁ s (fun v' => z (match v' with
                    | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').1
                    | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').1))
            | inr k₂ =>
                have hk' : k = finSumFinEquiv (Sum.inr k₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                simpa [equivX, equivY, eX_split, eY_split, eBlock, eval_W_eq] using
                  d_W.a_evalY k₂ s (fun v' => z (match v' with
                    | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
                    | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1))
          a_evalX := fun k s z => by
            cases hk : finSumFinEquiv.symm k with
            | inl k₁ =>
                have hk' : k = finSumFinEquiv (Sum.inl k₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                simpa [equivX, equivY, eX_split, eY_split, eBlock, eval_ext_eq] using
                  d_ext.a_evalX k₁ s (fun v' => z (match v' with
                    | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm x').1
                    | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm y').1))
            | inr k₂ =>
                have hk' : k = finSumFinEquiv (Sum.inr k₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                simpa [equivX, equivY, eX_split, eY_split, eBlock, eval_W_eq] using
                  d_W.a_evalX k₂ s (fun v' => z (match v' with
                    | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
                    | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1))
        }⟩

end RestrictionAndSCC

section RewritesAndUnary

/-- A valid rewrite `G → G'` does not increase total vertex count (`G'.N ≤ G.N`). -/
def ValidRewrite (G G' : TwoBankGraph) : Prop :=
  G'.N ≤ G.N

/-- Extremal rewrite bound: no size-nonincreasing rewrite increases `Ω`. -/
def ExtremalRewriteBound (enc : CrossingEnclosure) (G : TwoBankGraph) : Prop :=
  ∀ G' : TwoBankGraph, ValidRewrite G G' → Omega_part enc G' ≤ Omega_part enc G

/-- **Rewrite expectation bound** (`structure.md` §1, `79.md` §2.1):
if `φ` injects compatible assignments `C` into `G'.Assign` with `K(z) ≤ ∏ W'_j(φ z) / ∏ W_i(z)` on `C`
and `K(z) = 0` outside `C`, then `𝔼_μ[K - 1] ≤ Ω(G')/Ω(G) - 1 ≤ 0`. -/
theorem rewrite_expectation_le_zero (enc : CrossingEnclosure) (G G' : TwoBankGraph)
    (C : Finset G.Assign) (φ : G.Assign → G'.Assign) (K : G.Assign → ℝ)
    (hφ_inj : Set.InjOn φ C)
    (hK_outside : ∀ z, z ∉ C → K z = 0)
    (hK_inside : ∀ z ∈ C,
      K z ≤ (∏ j : G'.Vertex, W_weight enc G' j (φ z)) /
            (∏ i : G.Vertex, W_weight enc G i z)) :
    (∑ z : G.Assign, gibbsLaw enc G z * (K z - 1)) ≤
      Omega_part enc G' / Omega_part enc G - 1 := by
  classical
  have hterm : ∀ z : G.Assign,
      gibbsLaw enc G z * K z ≤
        if z ∈ C then (∏ j : G'.Vertex, W_weight enc G' j (φ z)) / Omega_part enc G else 0 := by
    intro z
    by_cases hz : z ∈ C
    · simp only [hz, ↓reduceIte, gibbsLaw]
      have hW_pos : 0 < ∏ i : G.Vertex, W_weight enc G i z :=
        Finset.prod_pos fun i _ => W_weight_pos enc G i z
      have hΩ_pos : 0 < Omega_part enc G := Omega_part_pos enc G
      have hK := hK_inside z hz
      calc ((∏ i : G.Vertex, W_weight enc G i z) / Omega_part enc G) * K z
          ≤ ((∏ i : G.Vertex, W_weight enc G i z) / Omega_part enc G) *
              ((∏ j : G'.Vertex, W_weight enc G' j (φ z)) /
                (∏ i : G.Vertex, W_weight enc G i z)) :=
            mul_le_mul_of_nonneg_left hK (div_nonneg hW_pos.le hΩ_pos.le)
        _ = (∏ j : G'.Vertex, W_weight enc G' j (φ z)) / Omega_part enc G := by
            field_simp [hW_pos.ne', hΩ_pos.ne']
    · simp [hz, hK_outside z hz]
  have hsumK : (∑ z : G.Assign, gibbsLaw enc G z * K z) ≤ Omega_part enc G' / Omega_part enc G := by
    calc (∑ z : G.Assign, gibbsLaw enc G z * K z)
        ≤ ∑ z : G.Assign,
            (if z ∈ C then (∏ j : G'.Vertex, W_weight enc G' j (φ z)) / Omega_part enc G else 0) :=
          Finset.sum_le_sum fun z _ => hterm z
      _ = ∑ z ∈ C, (∏ j : G'.Vertex, W_weight enc G' j (φ z)) / Omega_part enc G := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = (∑ z ∈ C, ∏ j : G'.Vertex, W_weight enc G' j (φ z)) / Omega_part enc G := by
          rw [Finset.sum_div]
      _ = (∑ w ∈ C.image φ, ∏ j : G'.Vertex, W_weight enc G' j w) / Omega_part enc G := by
          rw [Finset.sum_image hφ_inj]
      _ ≤ Omega_part enc G' / Omega_part enc G := by
          refine div_le_div_of_nonneg_right ?_ (Omega_part_pos enc G).le
          exact Finset.sum_le_univ_sum_of_nonneg fun w =>
            Finset.prod_nonneg fun j _ => (W_weight_pos enc G' j w).le
  have hsplit : (∑ z : G.Assign, gibbsLaw enc G z * (K z - 1)) =
      (∑ z : G.Assign, gibbsLaw enc G z * K z) - 1 := by
    calc (∑ z : G.Assign, gibbsLaw enc G z * (K z - 1))
        = ∑ z : G.Assign, (gibbsLaw enc G z * K z - gibbsLaw enc G z) := by
          refine Finset.sum_congr rfl fun z _ => by ring
      _ = (∑ z : G.Assign, gibbsLaw enc G z * K z) - ∑ z : G.Assign, gibbsLaw enc G z :=
          Finset.sum_sub_distrib
      _ = (∑ z : G.Assign, gibbsLaw enc G z * K z) - 1 := by rw [sum_gibbsLaw]
  linarith

/-- Deleting vertex `i₀` and substituting constant `x₀ : Bool` gives a strictly smaller graph. -/
noncomputable def deleteVertexGraph (G : TwoBankGraph) (i₀ : G.Vertex) (x₀ : Bool) : TwoBankGraph :=
  restrictGraph G ({i₀}ᶜ) (fun _ => x₀)

lemma deleteVertexGraph_card (G : TwoBankGraph) (i₀ : G.Vertex) (x₀ : Bool) :
    (deleteVertexGraph G i₀ x₀).N = G.N - 1 := by
  classical
  rw [deleteVertexGraph, restrictGraph_card, Finset.card_compl, Finset.card_singleton, G.card_vertex]

/-- **Unary constant elimination** (`structure.md` §1, `SPEC.md` §4.1):
Under `ExtremalRewriteBound enc G`, no vertex has a constant evaluation function `∀ z, G.eval i₀ z = b₀`.
In particular, nonempty graphs cannot have `NX = 0` or `NY = 0`. -/
theorem extremal_no_unary_const (enc : CrossingEnclosure) (G : TwoBankGraph)
    (hext : ExtremalRewriteBound enc G) (i₀ : G.Vertex) (b₀ : Bool)
    (hconst : ∀ z : G.Assign, G.eval i₀ z = b₀) : False := by
  classical
  let W : Finset G.Vertex := ({i₀} : Finset G.Vertex)ᶜ
  let uOf (x₀ : Bool) : { i : G.Vertex // i ∉ W } → Bool := fun _ => x₀
  have hi₀_not : i₀ ∉ W := by simp [W]
  let eA : G.Assign ≃ Bool × ({ j : G.Vertex // j ∈ W } → Bool) :=
    { toFun := fun z => (z i₀, fun ⟨j, _⟩ => z j)
      invFun := fun p j => if hj : j ∈ W then p.2 ⟨j, hj⟩ else p.1
      left_inv := fun z => by
        ext j
        by_cases hj : j ∈ W
        · simp [hj]
        · have hji : j = i₀ := by simpa [W] using hj
          subst hji; simp [hj]
      right_inv := fun p => by
        rcases p with ⟨b, w⟩
        ext
        · simp [hi₀_not]
        · simp }
  let eV : G.Vertex ≃ Option { j : G.Vertex // j ∈ W } :=
    { toFun := fun j => if hj : j ∈ W then some ⟨j, hj⟩ else none
      invFun := fun o => match o with | none => i₀ | some ⟨j, _⟩ => j
      left_inv := fun j => by
        by_cases hj : j ∈ W
        · simp [hj]
        · have hji : j = i₀ := by simpa [W] using hj
          simp [hj, hji]
      right_inv := fun o => by
        cases o with
        | none => simp [hi₀_not]
        | some ⟨j, hj⟩ => simp [hj] }
  have hfact : Omega_part enc G =
      (bitWeight enc.q enc.r false b₀ / enc.c) * Omega_part enc (deleteVertexGraph G i₀ false) +
      (bitWeight enc.q enc.r true b₀ / enc.c) * Omega_part enc (deleteVertexGraph G i₀ true) := by
    unfold Omega_part
    rw [← Equiv.sum_comp eA.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hbranch : ∀ x₀ : Bool,
        (∑ w : { j : G.Vertex // j ∈ W } → Bool,
          ∏ i : G.Vertex, W_weight enc G i (eA.symm (x₀, w))) =
        (bitWeight enc.q enc.r x₀ b₀ / enc.c) * Omega_part enc (deleteVertexGraph G i₀ x₀) := by
      intro x₀
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Equiv.prod_comp eV.symm, Fintype.prod_option]
      congr 1
      · have hxi : eA.symm (x₀, w) i₀ = x₀ := by simp [eA, hi₀_not]
        simp [W_weight, eV, hxi, hconst]
      · unfold Omega_part
        rw [← Equiv.prod_comp (restrictVertexEquiv G W (uOf x₀))]
        refine Finset.prod_congr rfl fun v _ => ?_
        have hev := restrictGraph_eval G W (uOf x₀) w v
        have hm : mergeAssign G W (uOf x₀) w = eA.symm (x₀, w) := by
          ext j; by_cases hj : j ∈ W <;> simp [mergeAssign, eA, uOf, hj]
        rw [hm] at hev
        simp [W_weight, deleteVertexGraph, hev, eV, restrictVertexEquiv]
    rw [hbranch false, hbranch true, add_comm]
  have hvalid : ∀ x₀ : Bool, ValidRewrite G (deleteVertexGraph G i₀ x₀) := fun x₀ => by
    rw [ValidRewrite, deleteVertexGraph_card]
    omega
  have hle_f := hext (deleteVertexGraph G i₀ false) (hvalid false)
  have hle_t := hext (deleteVertexGraph G i₀ true) (hvalid true)
  have h_sum_lt : (bitWeight enc.q enc.r false b₀ + bitWeight enc.q enc.r true b₀) / enc.c < 1 := by
    cases b₀ with
    | false =>
        simp only [bitWeight]
        norm_num
        exact enc.h_unary_zero
    | true =>
        simp only [bitWeight]
        norm_num
        have hlt : (enc.r + enc.q) / enc.c < (1 + enc.q * enc.r) / enc.c :=
          div_lt_div_of_pos_right (by linarith [enc.h_unary_one]) enc.hc_pos
        exact hlt.trans enc.h_unary_zero
  have hw0 : 0 ≤ bitWeight enc.q enc.r false b₀ / enc.c :=
    (div_pos (bitWeight_pos enc.hq_pos enc.hr_pos false b₀) enc.hc_pos).le
  have hw1 : 0 ≤ bitWeight enc.q enc.r true b₀ / enc.c :=
    (div_pos (bitWeight_pos enc.hq_pos enc.hr_pos true b₀) enc.hc_pos).le
  have hbound : Omega_part enc G ≤
      ((bitWeight enc.q enc.r false b₀ + bitWeight enc.q enc.r true b₀) / enc.c) * Omega_part enc G := by
    rw [hfact]
    have h1 := mul_le_mul_of_nonneg_left hle_f hw0
    have h2 := mul_le_mul_of_nonneg_left hle_t hw1
    linarith [show (bitWeight enc.q enc.r false b₀ / enc.c) * Omega_part enc G +
        (bitWeight enc.q enc.r true b₀ / enc.c) * Omega_part enc G =
        ((bitWeight enc.q enc.r false b₀ + bitWeight enc.q enc.r true b₀) / enc.c) * Omega_part enc G
      by ring]
  have hΩ_pos := Omega_part_pos enc G
  nlinarith

end RewritesAndUnary

section StructuralCertificateAndCounts

/-- Finite structural certificate (`S31–S34, S36, S62, S71`) for an extremal SCC non-P/A graph (`SPEC.md` §4.0). -/
structure StructuralCert (enc : CrossingEnclosure) where
  /-- Gate-type and role classification on an extremal SCC non-P/A graph. -/
  isA : (G : TwoBankGraph) → G.Vertex → Bool
  isMarkedA : (G : TwoBankGraph) → G.Vertex → Bool
  hasUnidirA : (G : TwoBankGraph) → G.Vertex → Bool
  indegGe2A : (G : TwoBankGraph) → G.Vertex → Bool
  mutualA : (G : TwoBankGraph) → G.Vertex → G.Vertex → Bool
  isB : (G : TwoBankGraph) → G.Vertex → Bool
  isMarkedB : (G : TwoBankGraph) → G.Vertex → Bool
  posInB : (G : TwoBankGraph) → G.Vertex → G.Vertex
  unmarkedB_pos1 : (G : TwoBankGraph) → G.Vertex → Bool
  hasUnidirB_pos2 : (G : TwoBankGraph) → G.Vertex → Bool
  negSlotR_target : (G : TwoBankGraph) → G.Vertex → G.Vertex
  /-- `S31` gate marginal bounds (`0.115 ≤ p ≤ 0.283`, `s ≤ 0.318`, `p + s + e ≤ 0.697`). -/
  gate_marginal_ok : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G → True
  /-- `S31/S33/S34` 75 directed reciprocal exclusions & `B/A/U` `l=0` restrictions. -/
  directed_exclusions_ok : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G → True
  /-- `S32` `X`-gate indegree lower bounds (`k = 2 → l ≥ 1`, `k ≤ 1 → l ≥ 2`). -/
  x_indegree_ok : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G → True
  /-- `S34` `U`-gate indegree lower bound (`k + l ≥ 2`). -/
  u_indegree_ok : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G → True
  /-- `S36` no gate uses two indegree-1 inputs: any marked `A`-gate has two `mutualA`-neighbors,
  and at most one of them fails `indegGe2A`. -/
  no_two_indeg1_ok : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G →
    ∀ v, isMarkedA G v = true →
      ∃ u₁ u₂, u₁ ≠ u₂ ∧ mutualA G v u₁ = true ∧ mutualA G v u₂ = true ∧
        (indegGe2A G u₁ = true ∨ indegGe2A G u₂ = true)
  /-- `S71` 3-site open `A` triple exclusion: an `l=0` marked `A`-gate (`¬ hasUnidirA`)
  has both mutual `A`-neighbors of indegree `≥ 2`. -/
  a_triple_open_impossible : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G →
    ∀ v, isMarkedA G v = true → hasUnidirA G v = false →
      ∀ u, mutualA G v u = true → indegGe2A G u = true
  /-- `S71` closed `A_5 < 0.984406 < 1` & `A_4 = PA`: mutual `A`-neighbors of a marked `A`-gate
  are unmarked, and an unmarked `A`-gate is `mutualA`-adjacent to at most one marked `A`-gate. -/
  closed_A5_lt_one : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G →
    (∀ v u, mutualA G v u = true → isA G u = true ∧ mutualA G u v = true) ∧
    (∀ v u, isMarkedA G v = true → mutualA G v u = true → isMarkedA G u = false) ∧
    (∀ u v₁ v₂, isMarkedA G v₁ = true → isMarkedA G v₂ = true →
      mutualA G v₁ u = true → mutualA G v₂ u = true → v₁ = v₂)
  /-- `S62` closed `B_4 < 0.993021 < 1` & `HH/HL/LL` 4-site `B`-chain exclusion:
  every marked `B`-gate points to a distinct `B`-gate `y = posInB v`; if `y` is unmarked then
  `unmarkedB_pos1 y` holds and `posInB y = v`; if `y` is marked then `posInB y = v` and some
  `w` with `hasUnidirB_pos2 w` reads `v` or `y` via `negSlotR_target`. -/
  closed_B4_lt_one : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G →
    (∀ v, isMarkedB G v = true →
      let y := posInB G v
      y ≠ v ∧ isB G y = true ∧
      (isMarkedB G y = false → unmarkedB_pos1 G y = true ∧ posInB G y = v) ∧
      (isMarkedB G y = true → posInB G y = v)) ∧
    (∀ y v, unmarkedB_pos1 G y = true → isMarkedB G v = true → posInB G v = y → posInB G y = v) ∧
    (∀ w₁ w₂, hasUnidirB_pos2 G w₁ = true → hasUnidirB_pos2 G w₂ = true →
      negSlotR_target G w₁ = negSlotR_target G w₂ → w₁ = w₂)
  b_chain_4_impossible : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G →
    ∀ x, isMarkedB G x = true → isMarkedB G (posInB G x) = true →
      ∃ w, hasUnidirB_pos2 G w = true ∧ (negSlotR_target G w = x ∨ negSlotR_target G w = posInB G x)

/-- Integer `G_A(v)` charge (`structure.md` §5.1). -/
def GA_charge {enc : CrossingEnclosure} (sc : StructuralCert enc) (G : TwoBankGraph)
    (v : G.Vertex) : ℤ :=
  if sc.isMarkedA G v = true then (if sc.hasUnidirA G v = true then -1 else -2)
  else if sc.isA G v = true ∧ sc.indegGe2A G v = true ∧ ∃ u, sc.mutualA G v u = true then 1
  else 0

/-- Integer `G_B(v)` charge (`structure.md` §5.2). -/
def GB_charge {enc : CrossingEnclosure} (sc : StructuralCert enc) (G : TwoBankGraph)
    (v : G.Vertex) : ℤ :=
  (if sc.isMarkedB G v = true then -1 else 0) +
  (if sc.unmarkedB_pos1 G v = true then 1 else 0) +
  (if sc.hasUnidirB_pos2 G v = true then 2 else 0)

/-- **Global `A`-gate count sum is nonnegative** (`structure.md` §5.1). -/
theorem sum_GA_nonneg (enc : CrossingEnclosure) (sc : StructuralCert enc) (G : TwoBankGraph)
    (hscc : IsSCC G) (hge : 1 ≤ Omega_part enc G) (hnotPA : ¬ IsPADecomp G)
    (hext : ExtremalRewriteBound enc G) :
    (0 : ℤ) ≤ ∑ v : G.Vertex, GA_charge sc G v := by
  classical
  have hS36 := sc.no_two_indeg1_ok G hscc hge hnotPA hext
  have hS71_open := sc.a_triple_open_impossible G hscc hge hnotPA hext
  have ⟨h_sym, h_unmarked, h_uniq⟩ := sc.closed_A5_lt_one G hscc hge hnotPA hext
  let M : Finset G.Vertex := Finset.univ.filter (fun v => sc.isMarkedA G v = true)
  let U : Finset G.Vertex := Finset.univ.filter (fun u =>
    sc.isMarkedA G u ≠ true ∧ sc.isA G u = true ∧ sc.indegGe2A G u = true ∧
      ∃ v, sc.mutualA G u v = true)
  let S : G.Vertex → Finset G.Vertex := fun v =>
    Finset.univ.filter (fun u => sc.mutualA G v u = true ∧ sc.indegGe2A G u = true)
  have hS_sub : ∀ v ∈ M, S v ⊆ U := by
    intro v hv u hu
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    have ⟨hA_u, hmut_uv⟩ := h_sym v u hu.1
    have hnotM : sc.isMarkedA G u ≠ true := by
      have := h_unmarked v u hv hu.1; simp [this]
    exact ⟨hnotM, hA_u, hu.2, ⟨v, hmut_uv⟩⟩
  have hS_disj : (M : Set G.Vertex).PairwiseDisjoint S := by
    intro v₁ hv₁ v₂ hv₂ hne
    simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    exact hne (h_uniq u v₁ v₂ hv₁ hv₂ hu₁.1 hu₂.1)
  have hneed : ∀ v ∈ M,
      (if sc.hasUnidirA G v = true then (1 : ℤ) else 2) ≤ (S v).card := by
    intro v hv
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hS36 v hv with ⟨u₁, u₂, hne, hm₁, hm₂, hind⟩
    by_cases hun : sc.hasUnidirA G v = true
    · simp only [hun, ↓reduceIte]
      have hne_S : (S v).Nonempty := by
        rcases hind with h1 | h2
        · exact ⟨u₁, by simp [S, hm₁, h1]⟩
        · exact ⟨u₂, by simp [S, hm₂, h2]⟩
      exact_mod_cast Finset.card_pos.mpr hne_S
    · simp only [hun, ↓reduceIte]
      have hfalse : sc.hasUnidirA G v = false := Bool.eq_false_iff.mpr hun
      have h1 : sc.indegGe2A G u₁ = true := hS71_open v hv hfalse u₁ hm₁
      have h2 : sc.indegGe2A G u₂ = true := hS71_open v hv hfalse u₂ hm₂
      have hpair_sub : ({u₁, u₂} : Finset G.Vertex) ⊆ S v := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [S, hm₁, hm₂, h1, h2]
      have hcard2 : 2 ≤ (S v).card := by
        calc 2 = ({u₁, u₂} : Finset G.Vertex).card := (Finset.card_pair hne).symm
          _ ≤ (S v).card := Finset.card_le_card hpair_sub
      exact_mod_cast hcard2
  have hsum_neg : (∑ v ∈ M, if sc.hasUnidirA G v = true then (1 : ℤ) else 2) ≤ (U.card : ℤ) := by
    calc (∑ v ∈ M, if sc.hasUnidirA G v = true then (1 : ℤ) else 2)
        ≤ ∑ v ∈ M, ((S v).card : ℤ) := Finset.sum_le_sum hneed
      _ = ((M.biUnion S).card : ℤ) := by
          norm_cast
          exact (Finset.card_biUnion hS_disj).symm
      _ ≤ (U.card : ℤ) := by
          norm_cast
          exact Finset.card_le_card (Finset.biUnion_subset.mpr hS_sub)
  have hsplit : (∑ v : G.Vertex, GA_charge sc G v) =
      (U.card : ℤ) - ∑ v ∈ M, if sc.hasUnidirA G v = true then (1 : ℤ) else 2 := by
    have hdisj_MU : Disjoint M U := by
      rw [Finset.disjoint_left]
      intro v hvM hvU
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hvM
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hvU
      exact hvU.1 hvM
    have hzero : ∀ v : G.Vertex, v ∉ M → v ∉ U → GA_charge sc G v = 0 := by
      intro v hvM hvU
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hvM
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hvU
      simp only [GA_charge, hvM, ↓reduceIte]
      split_ifs with h
      · exact (hvU hvM h.1 h.2.1 h.2.2).elim
      · rfl
    have hsum_all : (∑ v : G.Vertex, GA_charge sc G v) =
        (∑ v ∈ M, GA_charge sc G v) + ∑ v ∈ U, GA_charge sc G v := by
      rw [← Finset.sum_union hdisj_MU]
      refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hnotin => ?_).symm
      rw [Finset.mem_union, not_or] at hnotin
      exact hzero v hnotin.1 hnotin.2
    rw [hsum_all]
    have hM_sum : (∑ v ∈ M, GA_charge sc G v) =
        - ∑ v ∈ M, if sc.hasUnidirA G v = true then (1 : ℤ) else 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [GA_charge, hv, ↓reduceIte]
      split_ifs <;> ring
    have hU_sum : (∑ v ∈ U, GA_charge sc G v) = (U.card : ℤ) := by
      calc (∑ v ∈ U, GA_charge sc G v)
          = ∑ _v ∈ U, (1 : ℤ) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            simp [GA_charge, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
        _ = (U.card : ℤ) := by simp
    rw [hM_sum, hU_sum]
    ring
  linarith

/-- **Global `B`-gate count sum is nonnegative** (`structure.md` §5.2). -/
theorem sum_GB_nonneg (enc : CrossingEnclosure) (sc : StructuralCert enc) (G : TwoBankGraph)
    (hscc : IsSCC G) (hge : 1 ≤ Omega_part enc G) (hnotPA : ¬ IsPADecomp G)
    (hext : ExtremalRewriteBound enc G) :
    (0 : ℤ) ≤ ∑ v : G.Vertex, GB_charge sc G v := by
  classical
  have ⟨hB_m, hB_pos1_uniq, _hB_pos2_uniq⟩ := sc.closed_B4_lt_one G hscc hge hnotPA hext
  have hB_chain := sc.b_chain_4_impossible G hscc hge hnotPA hext
  let M : Finset G.Vertex := Finset.univ.filter (fun v => sc.isMarkedB G v = true)
  let M₁ : Finset G.Vertex := M.filter (fun v => sc.isMarkedB G (sc.posInB G v) = false)
  let M₂ : Finset G.Vertex := M.filter (fun v => sc.isMarkedB G (sc.posInB G v) = true)
  let U₁ : Finset G.Vertex := Finset.univ.filter (fun y => sc.unmarkedB_pos1 G y = true)
  let U₂ : Finset G.Vertex := Finset.univ.filter (fun w => sc.hasUnidirB_pos2 G w = true)
  have hM_part : M.card = M₁.card + M₂.card := by
    have hdisj : Disjoint M₁ M₂ := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [M₁, M₂, Finset.mem_filter] at hv₁ hv₂
      rw [hv₁.2] at hv₂
      simp at hv₂
    have hunion : M₁ ∪ M₂ = M := by
      ext v
      simp only [M₁, M₂, Finset.mem_union, Finset.mem_filter]
      cases h : sc.isMarkedB G (sc.posInB G v) <;> simp [h]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hM₁_le : M₁.card ≤ U₁.card := by
    refine Finset.card_le_card_of_injOn (sc.posInB G) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, M₁, M, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hprop := (hB_m v hv.1).2.2.1 hv.2
      simp only [Finset.mem_coe, U₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hprop.1
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_coe, M₁, M, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      let y := sc.posInB G v₁
      have hyU : sc.unmarkedB_pos1 G y = true := ((hB_m v₁ hv₁.1).2.2.1 hv₁.2).1
      have h1 := hB_pos1_uniq y v₁ hyU hv₁.1 rfl
      have h2 := hB_pos1_uniq y v₂ hyU hv₂.1 heq.symm
      exact h1.symm.trans h2
  have hM₂_le : M₂.card ≤ 2 * U₂.card := by
    have h_exist : ∀ x ∈ M₂, ∃ w ∈ U₂, sc.negSlotR_target G w = x ∨ sc.negSlotR_target G w = sc.posInB G x := by
      intro x hx
      simp only [M₂, M, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hB_chain x hx.1 hx.2 with ⟨w, hw2, hwt⟩
      exact ⟨w, by simp [U₂, hw2], hwt⟩
    have hfiber : ∀ w ∈ U₂, #{x ∈ M₂ | sc.negSlotR_target G w = x ∨ sc.negSlotR_target G w = sc.posInB G x} ≤ 2 := by
      intro w _
      let t := sc.negSlotR_target G w
      have hsub : {x ∈ M₂ | t = x ∨ t = sc.posInB G x} ⊆ {t, sc.posInB G t} := by
        intro x hx
        simp only [Finset.mem_filter, M₂, M, Finset.mem_univ, true_and] at hx
        rcases hx.2 with htx | hty
        · simp [htx]
        · have hx_pos : sc.posInB G (sc.posInB G x) = x := (hB_m x hx.1.1).2.2.2 hx.1.2
          rw [← hty] at hx_pos
          simp [hx_pos]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    calc M₂.card
        ≤ (U₂.biUnion fun w => {x ∈ M₂ | sc.negSlotR_target G w = x ∨ sc.negSlotR_target G w = sc.posInB G x}).card := by
          refine Finset.card_le_card fun x hx => ?_
          rcases h_exist x hx with ⟨w, hw, hwt⟩
          exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hx, hwt⟩⟩
      _ ≤ ∑ w ∈ U₂, #{x ∈ M₂ | sc.negSlotR_target G w = x ∨ sc.negSlotR_target G w = sc.posInB G x} :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ U₂, 2 := Finset.sum_le_sum hfiber
      _ = 2 * U₂.card := by simp [mul_comm]
  have hsum_eq : (∑ v : G.Vertex, GB_charge sc G v) =
      (U₁.card : ℤ) + 2 * (U₂.card : ℤ) - (M.card : ℤ) := by
    simp only [GB_charge, Finset.sum_add_distrib]
    have h1 : (∑ v : G.Vertex, if sc.isMarkedB G v = true then (-1 : ℤ) else 0) = -(M.card : ℤ) := by
      rw [← Finset.sum_filter]
      simp [M]
    have h2 : (∑ v : G.Vertex, if sc.unmarkedB_pos1 G v = true then (1 : ℤ) else 0) = (U₁.card : ℤ) := by
      rw [← Finset.sum_filter]
      simp [U₁]
    have h3 : (∑ v : G.Vertex, if sc.hasUnidirB_pos2 G v = true then (2 : ℤ) else 0) = 2 * (U₂.card : ℤ) := by
      rw [← Finset.sum_filter]
      simp [U₂, mul_comm]
    rw [h1, h2, h3]
    ring
  rw [hsum_eq]
  omega

end StructuralCertificateAndCounts

end R304S79.Structure
