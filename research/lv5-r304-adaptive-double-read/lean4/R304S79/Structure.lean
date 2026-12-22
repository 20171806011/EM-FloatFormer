import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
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

open scoped BigOperators Finset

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
    have h2qr : 0 < 2 * enc.q * enc.r ^ 2 :=
      mul_pos (mul_pos (by norm_num) enc.hq_pos) (sq_pos_of_pos enc.hr_pos)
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
  simp [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight, P_poly]
  ring

private lemma A_quad_weight_sum (q r : ℝ) :
    ∑ a : (Bool × Bool) × (Bool × Bool),
      bitWeight q r a.1.1 (a.2.1 && a.2.2) *
      bitWeight q r a.1.2 (a.2.1 && a.2.2) *
      bitWeight q r a.2.1 (a.1.1 && a.1.2) *
      bitWeight q r a.2.2 (a.1.1 && a.1.2) = A_poly q r := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight, A_poly]
  ring

private lemma sum_pi_fin_prod_eq_one {α : Type*} [Fintype α] :
    ∀ (n : ℕ) (g : α → ℝ), (∑ a : α, g a) = 1 →
      (∑ f : Fin n → α, ∏ k : Fin n, g (f k)) = 1
  | 0, _, _ => by
      simp [Fin.prod_univ_zero]
  | n + 1, g, hg => by
      let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
        { toFun := fun f => (f 0, fun k => f k.succ)
          invFun := fun p i => Fin.cases p.1 p.2 i
          left_inv := fun f => by
            ext i
            refine Fin.cases rfl (fun k => rfl) i
          right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hterm : ∀ a : α, ∀ f : Fin n → α,
          (∏ k : Fin (n + 1), g (e.symm (a, f) k)) = g a * ∏ k : Fin n, g (f k) := by
        intro a f
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hterm, ← Finset.mul_sum, sum_pi_fin_prod_eq_one n g hg, mul_one, hg]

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
                cases s with
                | false =>
                    dsimp
                    have : d.equivX.symm (Sum.inr (k, false)) = x := by rw [← hx, Equiv.symm_apply_apply]
                    rw [this]
                | true =>
                    dsimp
                    have : d.equivX.symm (Sum.inr (k, true)) = x := by rw [← hx, Equiv.symm_apply_apply]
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
                cases s with
                | false =>
                    dsimp
                    have : d.equivY.symm (Sum.inr (k, false)) = y := by rw [← hy, Equiv.symm_apply_apply]
                    rw [this]
                | true =>
                    dsimp
                    have : d.equivY.symm (Sum.inr (k, true)) = y := by rw [← hy, Equiv.symm_apply_apply]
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
    change (∏ i : G.Vertex, W_weight enc G i z) = _
    rw [← Equiv.prod_comp eV.symm]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fintype.prod_bool]
      have hv0 : eV.symm (Sum.inl (k, false)) = Sum.inl (d.equivX.symm (Sum.inl k)) := rfl
      have hv1 : eV.symm (Sum.inl (k, true)) = Sum.inr (d.equivY.symm (Sum.inl k)) := rfl
      have hx : z (Sum.inl (d.equivX.symm (Sum.inl k))) = (f.1 k).1 :=
        congrArg (fun p => (p.1 k).1) hz
      have hy : z (Sum.inr (d.equivY.symm (Sum.inl k))) = (f.1 k).2 :=
        congrArg (fun p => (p.1 k).2) hz
      rw [hv0, hv1]
      dsimp [W_weight]
      rw [d.p_evalX k z, d.p_evalY k z, hx, hy]
      rw [div_mul_div_comm]
      congr 1 <;> ring
    · refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_bool]
      have hff : eV.symm (Sum.inr (k, (false, false))) = Sum.inl (d.equivX.symm (Sum.inr (k, false))) := rfl
      have hft : eV.symm (Sum.inr (k, (false, true))) = Sum.inl (d.equivX.symm (Sum.inr (k, true))) := rfl
      have htf : eV.symm (Sum.inr (k, (true, false))) = Sum.inr (d.equivY.symm (Sum.inr (k, false))) := rfl
      have htt : eV.symm (Sum.inr (k, (true, true))) = Sum.inr (d.equivY.symm (Sum.inr (k, true))) := rfl
      have hx0 : z (Sum.inl (d.equivX.symm (Sum.inr (k, false)))) = (f.2 k).1.1 :=
        congrArg (fun p => (p.2 k).1.1) hz
      have hx1 : z (Sum.inl (d.equivX.symm (Sum.inr (k, true)))) = (f.2 k).1.2 :=
        congrArg (fun p => (p.2 k).1.2) hz
      have hy0 : z (Sum.inr (d.equivY.symm (Sum.inr (k, false)))) = (f.2 k).2.1 :=
        congrArg (fun p => (p.2 k).2.1) hz
      have hy1 : z (Sum.inr (d.equivY.symm (Sum.inr (k, true)))) = (f.2 k).2.2 :=
        congrArg (fun p => (p.2 k).2.2) hz
      rw [hff, hft, htf, htt]
      dsimp [W_weight]
      rw [d.a_evalX k false z, d.a_evalX k true z, d.a_evalY k false z, d.a_evalY k true z,
        hx0, hx1, hy0, hy1]
      simp only [div_mul_div_comm]
      congr 1 <;> ring
  simp_rw [hprod]
  have hPsum : (∑ f1 : Fin d.nP → Bool × Bool, ∏ k : Fin d.nP,
      (bitWeight enc.q enc.r (f1 k).1 (f1 k).2 * bitWeight enc.q enc.r (f1 k).2 (f1 k).1) / enc.c ^ 2) = 1 := by
    refine sum_pi_fin_prod_eq_one d.nP
      (fun p : Bool × Bool => (bitWeight enc.q enc.r p.1 p.2 * bitWeight enc.q enc.r p.2 p.1) / enc.c ^ 2) ?_
    rw [← Finset.sum_div, P_pair_weight_sum, ← enc.hc_sq, div_self (pow_ne_zero 2 enc.hc_pos.ne')]
  have hAsum : (∑ f2 : Fin d.nA → (Bool × Bool) × (Bool × Bool), ∏ k : Fin d.nA,
      (bitWeight enc.q enc.r (f2 k).1.1 ((f2 k).2.1 && (f2 k).2.2) *
       bitWeight enc.q enc.r (f2 k).1.2 ((f2 k).2.1 && (f2 k).2.2) *
       bitWeight enc.q enc.r (f2 k).2.1 ((f2 k).1.1 && (f2 k).1.2) *
       bitWeight enc.q enc.r (f2 k).2.2 ((f2 k).1.1 && (f2 k).1.2)) / enc.c ^ 4) = 1 := by
    refine sum_pi_fin_prod_eq_one d.nA
      (fun a : (Bool × Bool) × (Bool × Bool) =>
        (bitWeight enc.q enc.r a.1.1 (a.2.1 && a.2.2) *
         bitWeight enc.q enc.r a.1.2 (a.2.1 && a.2.2) *
         bitWeight enc.q enc.r a.2.1 (a.1.1 && a.1.2) *
         bitWeight enc.q enc.r a.2.2 (a.1.1 && a.1.2)) / enc.c ^ 4) ?_
    rw [← Finset.sum_div, A_quad_weight_sum, enc.hc_pow4, div_self (pow_ne_zero 4 enc.hc_pos.ne')]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hAsum, mul_one]
  exact hPsum

private lemma copy_ne_and_distinct {nx : ℕ} {x x₀ x₁ : Fin nx} (hne : x₀ ≠ x₁) :
    ¬ (∀ v : Fin nx → Bool, v x = (v x₀ && v x₁)) := by
  intro h
  have hv := h (fun i => decide (i = x))
  simp only [decide_true] at hv
  rcases (Bool.and_eq_true _ _).mp hv.symm with ⟨h0, h1⟩
  have hx0 : x = x₀ := (of_decide_eq_true h0).symm
  have hx1 : x = x₁ := (of_decide_eq_true h1).symm
  exact hne (hx0.symm.trans hx1)

private lemma and_pair_eq_and_pair {nx : ℕ} {x₀ x₁ x₀' x₁' : Fin nx}
    (hne : x₀ ≠ x₁) (hne' : x₀' ≠ x₁')
    (h : ∀ v : Fin nx → Bool, (v x₀ && v x₁) = (v x₀' && v x₁')) :
    (x₀ = x₀' ∧ x₁ = x₁') ∨ (x₀ = x₁' ∧ x₁ = x₀') := by
  have h1 := h (fun i => decide (i = x₀ ∨ i = x₁))
  simp only [decide_true, Bool.true_and, or_true, true_or] at h1
  have hx₀' : x₀' = x₀ ∨ x₀' = x₁ := by
    have := Eq.symm h1
    simp [Bool.and_eq_true] at this
    exact this.1
  have hx₁' : x₁' = x₀ ∨ x₁' = x₁ := by
    have := Eq.symm h1
    simp [Bool.and_eq_true] at this
    exact this.2
  rcases hx₀' with rfl | rfl <;> rcases hx₁' with h' | h'
  · exact (hne' h'.symm).elim
  · exact Or.inl ⟨rfl, h'.symm⟩
  · exact Or.inr ⟨h'.symm, rfl⟩
  · exact (hne' h'.symm).elim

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
          have hx₂_sym : d₂.equivX.symm (Sum.inl k₂) = x := hx'_eq
          have hp₁ := d₁.p_evalX k₁ z₁
          have hp₂ := d₂.p_evalX k₂ z₂
          simp only [G₁, TwoBankGraph.eval, hx₁_sym, z₁] at hp₁
          simp only [G₂, TwoBankGraph.eval, hx₂_sym, hy₂_sym, z₂] at hp₂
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
        simp only [G₂, TwoBankGraph.eval, hy₀_sym, z] at h2
        exact h1.symm.trans h2)
      let x₀'' := d₂.equivX.symm (Sum.inr (k₂₁, false))
      let x₁'' := d₂.equivX.symm (Sum.inr (k₂₁, true))
      have hne'' : x₀'' ≠ x₁'' := fun h => by have := d₂.equivX.symm.injective h; simp at this
      have hpair₁ := and_pair_eq_and_pair hne₁ hne'' (fun v => by
        have h1 := hy_eval true v
        let z : G₂.Assign := fun a => match a with | Sum.inl i => v i | Sum.inr _ => false
        have h2 := d₂.a_evalY k₂₁ s₂₁ z
        simp only [G₂, TwoBankGraph.eval, hy₁_sym, z] at h2
        exact h1.symm.trans h2)
      have hk_eq : k₂₀ = k₂₁ := by
        have hx₀_mem' : x₀ = x₀' ∨ x₀ = x₁' := by rcases hpair₀ with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        have hx₀_mem'' : x₀ = x₀'' ∨ x₀ = x₁'' := by rcases hpair₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
        rcases hx₀_mem' with h1 | h1 <;> rcases hx₀_mem'' with h2 | h2
        · have := congrArg d₂.equivX (h1.symm.trans h2); simp [x₀', x₀''] at this; exact this
        · have := congrArg d₂.equivX (h1.symm.trans h2); simp [x₀', x₁''] at this
        · have := congrArg d₂.equivX (h1.symm.trans h2); simp [x₁', x₀''] at this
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
        · exact ⟨true, hA.symm⟩
        · exact ⟨true, hB.symm⟩
        · exact ⟨false, hB.symm⟩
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
      simp only [G₁, TwoBankGraph.eval, hx₁_sym, z₁] at ha₁
      simp only [G₂, TwoBankGraph.eval, hx'_sym, z₂] at ha₂
      rw [ha₁, ha₂]
      change (w y₀ && w y₁) = (w y₀' && w y₁')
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
      by_cases h : p j
      · simp only [restrictTree, h, ↓reduceDIte, evalTree]
        cases v' (toSub j h) <;> simp [evalTree1_restrictTree1]
      · simp only [restrictTree, h, ↓reduceDIte]
        rw [evalTree_promoteReadTree1]
        dsimp [evalTree]
        simp only [h, ↓reduceDIte]
        cases hu : u j h <;> simp [hu, evalTree1_restrictTree1]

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
    left_inv := fun v => by
      cases v with
      | inl x' => exact congrArg Sum.inl (eX.apply_symm_apply x')
      | inr y' => exact congrArg Sum.inr (eY.apply_symm_apply y')
    right_inv := fun ⟨j, hj⟩ => by
      cases j with
      | inl x =>
          exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val (eX.symm_apply_apply ⟨x, hj⟩)))
      | inr y =>
          exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val (eY.symm_apply_apply ⟨y, hj⟩))) }

private lemma restrictGraph_eval (G : TwoBankGraph) (W : Finset G.Vertex)
    (u : { i : G.Vertex // i ∉ W } → Bool) (w : { j : G.Vertex // j ∈ W } → Bool)
    (v : (restrictGraph G W u).Vertex) :
    (restrictGraph G W u).eval v (fun v' => w (restrictVertexEquiv G W u v')) =
      G.eval (restrictVertexEquiv G W u v).1 (mergeAssign G W u w) := by
  cases v with
  | inl x' =>
      simp only [restrictGraph, TwoBankGraph.eval, restrictVertexEquiv]
      rw [evalTree_restrictTree]
      congr 1
      ext y
      by_cases hy : Sum.inr y ∈ W
      · simp only [hy, ↓reduceDIte, mergeAssign]
        congr 1
        apply Subtype.ext
        exact congrArg Sum.inr (congrArg Subtype.val ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm_apply_apply ⟨y, hy⟩))
      · simp [hy, mergeAssign]
  | inr y' =>
      simp only [restrictGraph, TwoBankGraph.eval, restrictVertexEquiv]
      rw [evalTree_restrictTree]
      congr 1
      ext x
      by_cases hx : Sum.inl x ∈ W
      · simp only [hx, ↓reduceDIte, mergeAssign]
        congr 1
        apply Subtype.ext
        exact congrArg Sum.inl (congrArg Subtype.val ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm_apply_apply ⟨x, hx⟩))
      · simp [hx, mergeAssign]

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
      right_inv := fun s => by
        rcases s with ⟨i, hi⟩ | ⟨j, hj⟩
        · simp [hi]
        · simp [hj] }
  unfold Omega_part
  rw [← Equiv.sum_comp eAssign.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp (Equiv.arrowCongr (restrictVertexEquiv G W u).symm (Equiv.refl Bool)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (∏ i : G.Vertex, W_weight enc G i (mergeAssign G W u w)) =
    (∏ i : { i : G.Vertex // i ∉ W }, W_weight enc G i.1 (extendExt G W u)) *
      ∏ v : (restrictGraph G W u).Vertex,
        W_weight enc (restrictGraph G W u) v
          ((Equiv.arrowCongr (restrictVertexEquiv G W u).symm (Equiv.refl Bool)) w)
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
    have hv1 : eVert.symm (Sum.inr (restrictVertexEquiv G W u v)) =
        (restrictVertexEquiv G W u v).1 := rfl
    have harg : (Equiv.arrowCongr (restrictVertexEquiv G W u).symm (Equiv.refl Bool)) w =
        fun v' => w (restrictVertexEquiv G W u v') := rfl
    have hbit : mergeAssign G W u w (restrictVertexEquiv G W u v).1 =
        w (restrictVertexEquiv G W u v) := by
      simp [mergeAssign, (restrictVertexEquiv G W u v).2]
    rw [hv1, harg]
    simp only [W_weight, hev, hbit]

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
    change u (eV v) = _
    simp [extendExt, (eV v).2]
  simp only [W_weight, hev_ext, hbit]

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
  push Not at hnot
  rcases hnot with ⟨u₀, v₀, hnoreach⟩
  let W : Finset G.Vertex := Finset.univ.filter (fun x => Relation.ReflTransGen (essDep G) x v₀)
  have hv₀ : v₀ ∈ W := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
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
  | ind n ih =>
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
        push Not at hnot
        rcases hnot with ⟨u₀, v₀, hnoreach⟩
        let W : Finset G.Vertex := Finset.univ.filter (fun x => Relation.ReflTransGen (essDep G) x v₀)
        have hv₀ : v₀ ∈ W := by
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Relation.ReflTransGen.refl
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
            | Sum.inl x => u₀_ext ⟨Sum.inl x, hi⟩
            | Sum.inr y => u ⟨Sum.inr y, hi⟩
          have h_step1_XY : ∀ (y : Fin (restrictGraph G W u_mix).NY)
              (v : Fin (restrictGraph G W u_mix).NX → Bool),
              evalTree ((restrictGraph G W u_mix).treeY y) v =
                evalTree ((restrictGraph G W u₀_ext).treeY y) v := by
            intro y v
            dsimp only [restrictGraph, u_mix] at y v ⊢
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
            dsimp only [restrictGraph, u_mix] at x w ⊢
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
                exact congrArg Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).apply_symm_apply x')
              · have hmem : Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1 ∈ W :=
                  ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').2
                simp [hmem]
                exact congrArg Sum.inr ((subFinEquiv (fun x => Sum.inl x ∈ W)).apply_symm_apply x') }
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
                exact congrArg Sum.inl ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).apply_symm_apply y')
              · have hmem : Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1 ∈ W :=
                  ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').2
                simp [hmem]
                exact congrArg Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).apply_symm_apply y') }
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
              have harg_ext : (fun v' : (extGraph G W).Vertex => z (match v' with
                  | Sum.inl a => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm a).1
                  | Sum.inr b => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm b).1)) =
                  (fun v' => (fun ⟨j, _⟩ => z j) (restrictVertexEquiv G Wᶜ (fun _ => false) v')) := by
                ext v'; cases v' <;> rfl
              have h3 : G.eval (Sum.inl vx) (extendExt G W u) =
                  G.eval (restrictVertexEquiv G Wᶜ (fun _ => false) (Sum.inl x')).1
                    (mergeAssign G Wᶜ (fun _ => false) (fun ⟨j, _⟩ => z j)) := by
                change G.eval (Sum.inl vx) (extendExt G W u) =
                  G.eval (Sum.inl vx) (mergeAssign G Wᶜ (fun _ => false) (fun ⟨j, _⟩ => z j))
                apply eval_eq_of_no_essDep_on_finset G (Sum.inl vx) W (hno (Sum.inl vx) hvx_not)
                intro k hk
                simp [extendExt, mergeAssign, hk, u]
              exact h1.trans (h3.trans (h2.symm.trans (congrArg ((extGraph G W).eval (Sum.inl x')) harg_ext.symm)))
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
              have harg_ext : (fun v' : (extGraph G W).Vertex => z (match v' with
                  | Sum.inl a => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm a).1
                  | Sum.inr b => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm b).1)) =
                  (fun v' => (fun ⟨j, _⟩ => z j) (restrictVertexEquiv G Wᶜ (fun _ => false) v')) := by
                ext v'; cases v' <;> rfl
              have h3 : G.eval (Sum.inr vy) (extendExt G W u) =
                  G.eval (restrictVertexEquiv G Wᶜ (fun _ => false) (Sum.inr y')).1
                    (mergeAssign G Wᶜ (fun _ => false) (fun ⟨j, _⟩ => z j)) := by
                change G.eval (Sum.inr vy) (extendExt G W u) =
                  G.eval (Sum.inr vy) (mergeAssign G Wᶜ (fun _ => false) (fun ⟨j, _⟩ => z j))
                apply eval_eq_of_no_essDep_on_finset G (Sum.inr vy) W (hno (Sum.inr vy) hvy_not)
                intro k hk
                simp [extendExt, mergeAssign, hk, u]
              exact h1.trans (h3.trans (h2.symm.trans (congrArg ((extGraph G W).eval (Sum.inr y')) harg_ext.symm)))
        have eval_W_eq : ∀ (z : G.Assign) (v : (restrictGraph G W u₀_ext).Vertex),
            G.eval (match v with
              | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
              | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1) z =
            (restrictGraph G W u₀_ext).eval v (fun v' => z (match v' with
              | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
              | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1)) := by
          intro z v
          let vx := (restrictVertexEquiv G W u₀_ext v).1
          have hv_eq : (match v with
              | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
              | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1) = vx := by
            cases v <;> rfl
          have harg_eq : (fun v' => z (match v' with
              | Sum.inl x' => Sum.inl ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm x').1
              | Sum.inr y' => Sum.inr ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm y').1)) =
              (fun v' => z (restrictVertexEquiv G W u₀_ext v').1) := by
            ext v'; cases v' <;> rfl
          rw [hv_eq, harg_eq]
          let u : { i : G.Vertex // i ∉ W } → Bool := fun ⟨i, _⟩ => z i
          let w : { j : G.Vertex // j ∈ W } → Bool := fun ⟨j, _⟩ => z j
          have hz_merge : z = mergeAssign G W u w := by
            ext i; by_cases hi : i ∈ W <;> simp [mergeAssign, hi, u, w]
          have hv_u : (restrictVertexEquiv G W u v).1 = vx := by cases v <;> rfl
          have h1 := restrictGraph_eval G W u w v
          have h2 := h_evalW_eq u v (fun v' => z (restrictVertexEquiv G W u₀_ext v').1)
          have h3 : (fun v' => z (restrictVertexEquiv G W u₀_ext v').1) =
              (fun v' => w (restrictVertexEquiv G W u v')) := by
            ext v'; cases v' <;> simp [restrictVertexEquiv, w]
          have h1' : (restrictGraph G W u).eval v (fun v' => w (restrictVertexEquiv G W u v')) =
              G.eval vx z := by
            rw [h1, hv_u, ← hz_merge]
          calc G.eval vx z
              = (restrictGraph G W u).eval v (fun v' => w (restrictVertexEquiv G W u v')) := h1'.symm
            _ = (restrictGraph G W u).eval v (fun v' => z (restrictVertexEquiv G W u₀_ext v').1) := by
                  rw [← h3]
                  rfl
            _ = (restrictGraph G W u₀_ext).eval v (fun v' => z (restrictVertexEquiv G W u₀_ext v').1) := h2
        have hb_P_ext : ∀ k₁ : Fin d_ext.nP,
            eBlock.symm (Sum.inl (finSumFinEquiv (Sum.inl k₁))) = Sum.inl (Sum.inl k₁) := by
          intro k₁
          change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl k₁)) with
            | Sum.inl k₁ => Sum.inl (Sum.inl k₁)
            | Sum.inr k₂ => Sum.inr (Sum.inl k₂)) = Sum.inl (Sum.inl k₁)
          rw [finSumFinEquiv.symm_apply_apply]
        have hb_P_W : ∀ k₂ : Fin d_W.nP,
            eBlock.symm (Sum.inl (finSumFinEquiv (Sum.inr k₂))) = Sum.inr (Sum.inl k₂) := by
          intro k₂
          change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k₂)) with
            | Sum.inl k₁ => Sum.inl (Sum.inl k₁)
            | Sum.inr k₂ => Sum.inr (Sum.inl k₂)) = Sum.inr (Sum.inl k₂)
          rw [finSumFinEquiv.symm_apply_apply]
        have hb_A_ext : ∀ (k₁ : Fin d_ext.nA) (s : Bool),
            eBlock.symm (Sum.inr (finSumFinEquiv (Sum.inl k₁), s)) = Sum.inl (Sum.inr (k₁, s)) := by
          intro k₁ s
          change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl k₁)) with
            | Sum.inl k₁ => Sum.inl (Sum.inr (k₁, s))
            | Sum.inr k₂ => Sum.inr (Sum.inr (k₂, s))) = Sum.inl (Sum.inr (k₁, s))
          rw [finSumFinEquiv.symm_apply_apply]
        have hb_A_W : ∀ (k₂ : Fin d_W.nA) (s : Bool),
            eBlock.symm (Sum.inr (finSumFinEquiv (Sum.inr k₂), s)) = Sum.inr (Sum.inr (k₂, s)) := by
          intro k₂ s
          change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k₂)) with
            | Sum.inl k₁ => Sum.inl (Sum.inr (k₁, s))
            | Sum.inr k₂ => Sum.inr (Sum.inr (k₂, s))) = Sum.inr (Sum.inr (k₂, s))
          rw [finSumFinEquiv.symm_apply_apply]
        have hX_P_ext : ∀ k₁ : Fin d_ext.nP,
            equivX.symm (Sum.inl (finSumFinEquiv (Sum.inl k₁))) =
              ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm (d_ext.equivX.symm (Sum.inl k₁))).1 := by
          intro k₁
          change eX_split.symm ((Equiv.sumCongr d_ext.equivX d_W.equivX).symm
            (eBlock.symm (Sum.inl (finSumFinEquiv (Sum.inl k₁))))) = _
          rw [hb_P_ext k₁]; rfl
        have hX_P_W : ∀ k₂ : Fin d_W.nP,
            equivX.symm (Sum.inl (finSumFinEquiv (Sum.inr k₂))) =
              ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm (d_W.equivX.symm (Sum.inl k₂))).1 := by
          intro k₂
          change eX_split.symm ((Equiv.sumCongr d_ext.equivX d_W.equivX).symm
            (eBlock.symm (Sum.inl (finSumFinEquiv (Sum.inr k₂))))) = _
          rw [hb_P_W k₂]; rfl
        have hX_A_ext : ∀ (k₁ : Fin d_ext.nA) (s : Bool),
            equivX.symm (Sum.inr (finSumFinEquiv (Sum.inl k₁), s)) =
              ((subFinEquiv (fun x => Sum.inl x ∈ Wᶜ)).symm (d_ext.equivX.symm (Sum.inr (k₁, s)))).1 := by
          intro k₁ s
          change eX_split.symm ((Equiv.sumCongr d_ext.equivX d_W.equivX).symm
            (eBlock.symm (Sum.inr (finSumFinEquiv (Sum.inl k₁), s)))) = _
          rw [hb_A_ext k₁ s]; rfl
        have hX_A_W : ∀ (k₂ : Fin d_W.nA) (s : Bool),
            equivX.symm (Sum.inr (finSumFinEquiv (Sum.inr k₂), s)) =
              ((subFinEquiv (fun x => Sum.inl x ∈ W)).symm (d_W.equivX.symm (Sum.inr (k₂, s)))).1 := by
          intro k₂ s
          change eX_split.symm ((Equiv.sumCongr d_ext.equivX d_W.equivX).symm
            (eBlock.symm (Sum.inr (finSumFinEquiv (Sum.inr k₂), s)))) = _
          rw [hb_A_W k₂ s]; rfl
        have hY_P_ext : ∀ k₁ : Fin d_ext.nP,
            equivY.symm (Sum.inl (finSumFinEquiv (Sum.inl k₁))) =
              ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm (d_ext.equivY.symm (Sum.inl k₁))).1 := by
          intro k₁
          change eY_split.symm ((Equiv.sumCongr d_ext.equivY d_W.equivY).symm
            (eBlock.symm (Sum.inl (finSumFinEquiv (Sum.inl k₁))))) = _
          rw [hb_P_ext k₁]; rfl
        have hY_P_W : ∀ k₂ : Fin d_W.nP,
            equivY.symm (Sum.inl (finSumFinEquiv (Sum.inr k₂))) =
              ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm (d_W.equivY.symm (Sum.inl k₂))).1 := by
          intro k₂
          change eY_split.symm ((Equiv.sumCongr d_ext.equivY d_W.equivY).symm
            (eBlock.symm (Sum.inl (finSumFinEquiv (Sum.inr k₂))))) = _
          rw [hb_P_W k₂]; rfl
        have hY_A_ext : ∀ (k₁ : Fin d_ext.nA) (s : Bool),
            equivY.symm (Sum.inr (finSumFinEquiv (Sum.inl k₁), s)) =
              ((subFinEquiv (fun y => Sum.inr y ∈ Wᶜ)).symm (d_ext.equivY.symm (Sum.inr (k₁, s)))).1 := by
          intro k₁ s
          change eY_split.symm ((Equiv.sumCongr d_ext.equivY d_W.equivY).symm
            (eBlock.symm (Sum.inr (finSumFinEquiv (Sum.inl k₁), s)))) = _
          rw [hb_A_ext k₁ s]; rfl
        have hY_A_W : ∀ (k₂ : Fin d_W.nA) (s : Bool),
            equivY.symm (Sum.inr (finSumFinEquiv (Sum.inr k₂), s)) =
              ((subFinEquiv (fun y => Sum.inr y ∈ W)).symm (d_W.equivY.symm (Sum.inr (k₂, s)))).1 := by
          intro k₂ s
          change eY_split.symm ((Equiv.sumCongr d_ext.equivY d_W.equivY).symm
            (eBlock.symm (Sum.inr (finSumFinEquiv (Sum.inr k₂), s)))) = _
          rw [hb_A_W k₂ s]; rfl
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
                rw [hY_P_ext k₁, hX_P_ext k₁]
                have he := eval_ext_eq z (Sum.inr (d_ext.equivY.symm (Sum.inl k₁)))
                exact he.trans (d_ext.p_evalY k₁ _)
            | inr k₂ =>
                have hk' : k = finSumFinEquiv (Sum.inr k₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                rw [hY_P_W k₂, hX_P_W k₂]
                have he := eval_W_eq z (Sum.inr (d_W.equivY.symm (Sum.inl k₂)))
                exact he.trans (d_W.p_evalY k₂ _)
          p_evalX := fun k z => by
            cases hk : finSumFinEquiv.symm k with
            | inl k₁ =>
                have hk' : k = finSumFinEquiv (Sum.inl k₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                rw [hX_P_ext k₁, hY_P_ext k₁]
                have he := eval_ext_eq z (Sum.inl (d_ext.equivX.symm (Sum.inl k₁)))
                exact he.trans (d_ext.p_evalX k₁ _)
            | inr k₂ =>
                have hk' : k = finSumFinEquiv (Sum.inr k₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                rw [hX_P_W k₂, hY_P_W k₂]
                have he := eval_W_eq z (Sum.inl (d_W.equivX.symm (Sum.inl k₂)))
                exact he.trans (d_W.p_evalX k₂ _)
          a_evalY := fun k s z => by
            cases hk : finSumFinEquiv.symm k with
            | inl k₁ =>
                have hk' : k = finSumFinEquiv (Sum.inl k₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                rw [hY_A_ext k₁ s, hX_A_ext k₁ false, hX_A_ext k₁ true]
                have he := eval_ext_eq z (Sum.inr (d_ext.equivY.symm (Sum.inr (k₁, s))))
                exact he.trans (d_ext.a_evalY k₁ s _)
            | inr k₂ =>
                have hk' : k = finSumFinEquiv (Sum.inr k₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                rw [hY_A_W k₂ s, hX_A_W k₂ false, hX_A_W k₂ true]
                have he := eval_W_eq z (Sum.inr (d_W.equivY.symm (Sum.inr (k₂, s))))
                exact he.trans (d_W.a_evalY k₂ s _)
          a_evalX := fun k s z => by
            cases hk : finSumFinEquiv.symm k with
            | inl k₁ =>
                have hk' : k = finSumFinEquiv (Sum.inl k₁) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                rw [hX_A_ext k₁ s, hY_A_ext k₁ false, hY_A_ext k₁ true]
                have he := eval_ext_eq z (Sum.inl (d_ext.equivX.symm (Sum.inr (k₁, s))))
                exact he.trans (d_ext.a_evalX k₁ s _)
            | inr k₂ =>
                have hk' : k = finSumFinEquiv (Sum.inr k₂) := (Equiv.symm_apply_eq finSumFinEquiv).mp hk
                subst hk'
                rw [hX_A_W k₂ s, hY_A_W k₂ false, hY_A_W k₂ true]
                have he := eval_W_eq z (Sum.inl (d_W.equivX.symm (Sum.inr (k₂, s))))
                exact he.trans (d_W.a_evalX k₂ s _)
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
      _ = (∑ z : G.Assign, gibbsLaw enc G z * K z) - ∑ z : G.Assign, gibbsLaw enc G z := by
          rw [Finset.sum_sub_distrib]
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
      invFun := fun (o : Option { j : G.Vertex // j ∈ W }) => match o with
        | none => i₀
        | some ⟨j, _⟩ => j
      left_inv := fun j => by
        by_cases hj : j ∈ W
        · simp [hj]
        · have hji : j = i₀ := by simpa [W] using hj
          simp only [hj, ↓reduceDIte]
          exact hji.symm
      right_inv := fun o => by
        rcases o with _ | ⟨j, hj⟩
        · simp [hi₀_not]
        · simp [hj] }
  have hfact : Omega_part enc G =
      (bitWeight enc.q enc.r false b₀ / enc.c) * Omega_part enc (deleteVertexGraph G i₀ false) +
      (bitWeight enc.q enc.r true b₀ / enc.c) * Omega_part enc (deleteVertexGraph G i₀ true) := by
    conv_lhs => unfold Omega_part
    rw [← Equiv.sum_comp eA.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hbranch : ∀ x₀ : Bool,
        (∑ w : { j : G.Vertex // j ∈ W } → Bool,
          ∏ i : G.Vertex, W_weight enc G i (eA.symm (x₀, w))) =
        (bitWeight enc.q enc.r x₀ b₀ / enc.c) * Omega_part enc (deleteVertexGraph G i₀ x₀) := by
      intro x₀
      unfold Omega_part deleteVertexGraph
      rw [← Equiv.sum_comp (Equiv.arrowCongr (restrictVertexEquiv G W (uOf x₀)).symm (Equiv.refl Bool)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Equiv.prod_comp eV.symm, Fintype.prod_option]
      congr 1
      · have hxi : eA.symm (x₀, w) i₀ = x₀ := by simp [eA, hi₀_not]
        have hev_i0 : eV.symm none = i₀ := rfl
        simp [W_weight, hev_i0, hxi, hconst]
      · rw [← Equiv.prod_comp (restrictVertexEquiv G W (uOf x₀))]
        refine Finset.prod_congr rfl fun v _ => ?_
        have hev : (restrictGraph G ({i₀}ᶜ) (fun _ => x₀)).eval v
            (fun v' => w (restrictVertexEquiv G W (uOf x₀) v')) =
            G.eval (restrictVertexEquiv G W (uOf x₀) v).1 (eA.symm (x₀, w)) := by
          have h0 := restrictGraph_eval G W (uOf x₀) w v
          have hm : mergeAssign G W (uOf x₀) w = eA.symm (x₀, w) := by
            ext j; by_cases hj : j ∈ W <;> simp [mergeAssign, eA, uOf, hj]
          rw [hm] at h0
          exact h0
        have hevV : eV.symm (some (restrictVertexEquiv G W (uOf x₀) v)) =
            (restrictVertexEquiv G W (uOf x₀) v).1 := rfl
        have harg : (Equiv.arrowCongr (restrictVertexEquiv G W (uOf x₀)).symm (Equiv.refl Bool)) w =
            fun v' => w (restrictVertexEquiv G W (uOf x₀) v') := rfl
        have hbit : w (restrictVertexEquiv G W (uOf x₀) v) =
            eA.symm (x₀, w) (restrictVertexEquiv G W (uOf x₀) v).1 := by
          simp [eA, (restrictVertexEquiv G W (uOf x₀) v).2]
        rw [harg]
        simp only [W_weight, hevV, ← hev, hbit]
        rfl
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
    calc Omega_part enc G
        = (bitWeight enc.q enc.r false b₀ / enc.c) * Omega_part enc (deleteVertexGraph G i₀ false) +
          (bitWeight enc.q enc.r true b₀ / enc.c) * Omega_part enc (deleteVertexGraph G i₀ true) := hfact
      _ ≤ (bitWeight enc.q enc.r false b₀ / enc.c) * Omega_part enc G +
          (bitWeight enc.q enc.r true b₀ / enc.c) * Omega_part enc G :=
          add_le_add (mul_le_mul_of_nonneg_left hle_f hw0) (mul_le_mul_of_nonneg_left hle_t hw1)
      _ = ((bitWeight enc.q enc.r false b₀ + bitWeight enc.q enc.r true b₀) / enc.c) * Omega_part enc G := by
          ring
  have hΩ_pos := Omega_part_pos enc G
  have hlt := mul_lt_mul_of_pos_right h_sum_lt hΩ_pos
  linarith

end RewritesAndUnary

section StructuralCertificateAndCounts

open Classical

/-- Canonical `P` copy gate: `G.eval v z = z b` for all `z`. -/
def isCopyGate (G : TwoBankGraph) (v b : G.Vertex) : Prop :=
  ∀ z : G.Assign, G.eval v z = z b

/-- Canonical `B` gate (`b(1 - a)`): `pos ≠ neg` and `G.eval v z = (z pos && !(z neg))`. -/
def isBGate (G : TwoBankGraph) (v pos neg : G.Vertex) : Prop :=
  pos ≠ neg ∧ ∀ z : G.Assign, G.eval v z = (z pos && !(z neg))

/-- Canonical `A` gate (`bc`): `x₀ ≠ x₁` and `G.eval v z = (z x₀ && z x₁)`. -/
def isAGate (G : TwoBankGraph) (v x₀ x₁ : G.Vertex) : Prop :=
  x₀ ≠ x₁ ∧ ∀ z : G.Assign, G.eval v z = (z x₀ && z x₁)

/-- Canonical `X` gate (`b ⊕ c`): `x₀ ≠ x₁` and `G.eval v z = xor (z x₀) (z x₁)`. -/
def isXGate (G : TwoBankGraph) (v x₀ x₁ : G.Vertex) : Prop :=
  x₀ ≠ x₁ ∧ ∀ z : G.Assign, G.eval v z = xor (z x₀) (z x₁)

/-- Canonical `T` gate (`(1 - a)b + ac`): distinct `sel, b, c` and mux evaluation. -/
def isTGate (G : TwoBankGraph) (v sel b c : G.Vertex) : Prop :=
  sel ≠ b ∧ sel ≠ c ∧ b ≠ c ∧
    ∀ z : G.Assign, G.eval v z = ((!(z sel) && z b) || (z sel && z c))

/-- Canonical `U` gate (`(1 - a)b + a(1 - c)`): distinct `sel, b, c` and mux-neg evaluation. -/
def isUGate (G : TwoBankGraph) (v sel b c : G.Vertex) : Prop :=
  sel ≠ b ∧ sel ≠ c ∧ b ≠ c ∧
    ∀ z : G.Assign, G.eval v z = ((!(z sel) && z b) || (z sel && !(z c)))

/-- Input roles across the 6 canonical depth-2 gate families (`structure.md` §2). -/
inductive GateRole : Type
  | P | B | A | X | T | U | R | M | D | N | I
  deriving DecidableEq

/-- Vertex `u` reads `v` with canonical role `r` (`structure.md` §2). -/
def usesWithRole (G : TwoBankGraph) (u v : G.Vertex) : GateRole → Prop
  | .P => isCopyGate G u v
  | .B => ∃ neg, isBGate G u v neg
  | .R => ∃ pos, isBGate G u pos v
  | .A => ∃ other, isAGate G u v other
  | .X => ∃ other, isXGate G u v other
  | .T => ∃ sel c, isTGate G u sel v c
  | .M => ∃ b c, isTGate G u v b c
  | .D => ∃ sel b, isTGate G u sel b v
  | .U => ∃ sel c, isUGate G u sel v c
  | .N => ∃ b c, isUGate G u v b c
  | .I => ∃ sel b, isUGate G u sel b v

/-- Mutual-neighbor count `k = |U₀(v)|` (`structure.md` §2). -/
noncomputable def mutualCount (G : TwoBankGraph) (v : G.Vertex) : ℕ :=
  #{u : G.Vertex | essDep G v u ∧ essDep G u v}

/-- Unilateral incoming-user count `l` (`u` reads `v`, `v` does not read `u`, `structure.md` §2). -/
noncomputable def unidirCount (G : TwoBankGraph) (v : G.Vertex) : ℕ :=
  #{w : G.Vertex | essDep G w v ∧ ¬ essDep G v w}

/-- Total indegree `k + l` (users `w` essentially reading `v`, `structure.md` §2). -/
noncomputable def inDegCount (G : TwoBankGraph) (v : G.Vertex) : ℕ :=
  #{w : G.Vertex | essDep G w v}

/-- Gibbs marginal probability `p = μ(z_v = 1)`. -/
noncomputable def probTrue (enc : CrossingEnclosure) (G : TwoBankGraph) (v : G.Vertex) : ℝ :=
  ∑ z : G.Assign, if z v = true then gibbsLaw enc G z else 0

/-- Gibbs prediction marginal `s = μ(eval_v(z) = 1)`. -/
noncomputable def probPredTrue (enc : CrossingEnclosure) (G : TwoBankGraph) (v : G.Vertex) : ℝ :=
  ∑ z : G.Assign, if G.eval v z = true then gibbsLaw enc G z else 0

/-- Gibbs error marginal `e = μ(eval_v(z) ≠ z_v)`. -/
noncomputable def probErr (enc : CrossingEnclosure) (G : TwoBankGraph) (v : G.Vertex) : ℝ :=
  ∑ z : G.Assign, if G.eval v z ≠ z v then gibbsLaw enc G z else 0

/-- Closed 5-vertex `A`-graph `A_5` (`structure.md` §5.1, `S71`). -/
def IsClosedA5 (G : TwoBankGraph) : Prop :=
  ∃ (v₁ v₂ u x₁ x₂ : G.Vertex),
    v₁ ≠ v₂ ∧ u ≠ x₁ ∧ u ≠ x₂ ∧ x₁ ≠ x₂ ∧
    (∀ w : G.Vertex, w = v₁ ∨ w = v₂ ∨ w = u ∨ w = x₁ ∨ w = x₂) ∧
    isAGate G v₁ u x₁ ∧ isAGate G v₂ u x₂ ∧
    isAGate G u v₁ v₂ ∧ isAGate G x₁ v₁ v₂ ∧ isAGate G x₂ v₁ v₂

/-- Closed 4-vertex `B`-graph `B_4` (`structure.md` §5.2, `S62`). -/
def IsClosedB4 (G : TwoBankGraph) : Prop :=
  ∃ (x y u v : G.Vertex),
    x ≠ y ∧ u ≠ v ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧
    (∀ w : G.Vertex, w = x ∨ w = y ∨ w = u ∨ w = v) ∧
    isBGate G x y u ∧ isBGate G y x v ∧ isBGate G u v x ∧ isBGate G v u y

/-- Concrete `A`-gate predicate derived from `G.eval`. -/
def isA_G (G : TwoBankGraph) (v : G.Vertex) : Prop :=
  ∃ x₀ x₁, isAGate G v x₀ x₁

/-- Concrete mutual `A`-neighbor relation derived from `G.eval` and `essDep`. -/
def mutualA_G (G : TwoBankGraph) (v u : G.Vertex) : Prop :=
  isA_G G v ∧ isA_G G u ∧ essDep G v u ∧ essDep G u v

/-- Concrete unilateral-user indicator (`l > 0`) for `A`-roots. -/
def hasUnidirA_G (G : TwoBankGraph) (v : G.Vertex) : Prop :=
  0 < unidirCount G v

/-- Concrete indegree-`≥ 2` predicate for `A`-gates. -/
def indegGe2A_G (G : TwoBankGraph) (v : G.Vertex) : Prop :=
  2 ≤ inDegCount G v

/-- Concrete marked `A`-root predicate (`structure.md` §5.1): an `A`-gate whose two inputs are
mutual `A`-gates sharing a common other address `w ≠ v`. -/
def isMarkedA_G (G : TwoBankGraph) (v : G.Vertex) : Prop :=
  ∃ x₀ x₁, isAGate G v x₀ x₁ ∧ isA_G G x₀ ∧ isA_G G x₁ ∧
    essDep G x₀ v ∧ essDep G x₁ v ∧ ∃ w, w ≠ v ∧ essDep G x₀ w ∧ essDep G x₁ w

/-- Concrete `B`-gate predicate derived from `G.eval`. -/
def isB_G (G : TwoBankGraph) (v : G.Vertex) : Prop :=
  ∃ pos neg, isBGate G v pos neg

/-- Concrete `S`-mark predicate (`structure.md` §4): a `B`-gate whose select bit does not read back. -/
def hasSMark_G (G : TwoBankGraph) (y : G.Vertex) : Prop :=
  ∃ pos neg, isBGate G y pos neg ∧ ¬ essDep G neg y

/-- Concrete marked `B`-root predicate (`structure.md` §5.2): `l = 0`, reverse roles `BR`,
and positive input without `S`-mark. -/
def isMarkedB_G (G : TwoBankGraph) (x : G.Vertex) : Prop :=
  unidirCount G x = 0 ∧
    ∃ pos neg, isBGate G x pos neg ∧ usesWithRole G pos x .B ∧
      usesWithRole G neg x .R ∧ ¬ hasSMark_G G pos

/-- Concrete `+1` unmarked `B`-gate (`structure.md` §5.2). -/
def unmarkedB_pos1_G (G : TwoBankGraph) (y : G.Vertex) : Prop :=
  ¬ isMarkedB_G G y ∧
    ∃ pos neg, isBGate G y pos neg ∧ essDep G pos y ∧ essDep G neg y ∧
      usesWithRole G pos y .B

/-- Concrete `+2` `B`-gate (`structure.md` §5.2): `l > 0` with negative input reading back as `R`. -/
def hasUnidirB_pos2_G (G : TwoBankGraph) (w : G.Vertex) : Prop :=
  0 < unidirCount G w ∧
    ∃ pos neg, isBGate G w pos neg ∧ usesWithRole G neg w .R

lemma essDep_of_isAGate {G : TwoBankGraph} {v x₀ x₁ b : G.Vertex} (h : isAGate G v x₀ x₁) :
    essDep G v b ↔ b = x₀ ∨ b = x₁ := by
  constructor
  · rintro ⟨z, hz⟩
    by_contra hne
    rw [not_or] at hne
    apply hz
    rw [h.2, h.2, flipAt_ne _ (Ne.symm hne.1), flipAt_ne _ (Ne.symm hne.2)]
  · rintro (rfl | rfl)
    · refine ⟨fun _ => true, ?_⟩
      simp [h.2, flipAt, h.1.symm]
    · refine ⟨fun _ => true, ?_⟩
      simp [h.2, flipAt, h.1]

lemma essDep_of_isBGate {G : TwoBankGraph} {v pos neg b : G.Vertex} (h : isBGate G v pos neg) :
    essDep G v b ↔ b = pos ∨ b = neg := by
  constructor
  · rintro ⟨z, hz⟩
    by_contra hne
    rw [not_or] at hne
    apply hz
    rw [h.2, h.2, flipAt_ne _ (Ne.symm hne.1), flipAt_ne _ (Ne.symm hne.2)]
  · rintro (rfl | rfl)
    · refine ⟨fun j => decide (j = b), ?_⟩
      simp [h.2, flipAt, h.1.symm]
    · refine ⟨fun j => decide (j = pos), ?_⟩
      simp [h.2, flipAt, h.1, h.1.symm]

lemma isAGate_symm {G : TwoBankGraph} {v x₀ x₁ : G.Vertex} (h : isAGate G v x₀ x₁) :
    isAGate G v x₁ x₀ :=
  ⟨h.1.symm, fun z => by rw [h.2 z, Bool.and_comm]⟩

lemma isAGate_unique {G : TwoBankGraph} {v x₀ x₁ x₀' x₁' : G.Vertex}
    (h1 : isAGate G v x₀ x₁) (h2 : isAGate G v x₀' x₁') :
    (x₀ = x₀' ∧ x₁ = x₁') ∨ (x₀ = x₁' ∧ x₁ = x₀') := by
  have h12 : ∀ z : G.Assign, (z x₀ && z x₁) = (z x₀' && z x₁') := fun z =>
    (h1.2 z).symm.trans (h2.2 z)
  have hz := h12 (fun j => decide (j = x₀ ∨ j = x₁))
  simp only [decide_true, Bool.true_and, or_true, true_or] at hz
  have hx₀' : x₀' = x₀ ∨ x₀' = x₁ := by
    have := Eq.symm hz
    simp [Bool.and_eq_true] at this
    exact this.1
  have hx₁' : x₁' = x₀ ∨ x₁' = x₁ := by
    have := Eq.symm hz
    simp [Bool.and_eq_true] at this
    exact this.2
  rcases hx₀' with rfl | rfl <;> rcases hx₁' with h' | h'
  · exact (h2.1 h'.symm).elim
  · exact Or.inl ⟨rfl, h'.symm⟩
  · exact Or.inr ⟨h'.symm, rfl⟩
  · exact (h2.1 h'.symm).elim

lemma isBGate_unique {G : TwoBankGraph} {v pos neg pos' neg' : G.Vertex}
    (h1 : isBGate G v pos neg) (h2 : isBGate G v pos' neg') :
    pos = pos' ∧ neg = neg' := by
  have h12 : ∀ z : G.Assign, (z pos && !(z neg)) = (z pos' && !(z neg')) := fun z =>
    (h1.2 z).symm.trans (h2.2 z)
  have hpos : pos = pos' := by
    have hz := h12 (fun j => decide (j = pos))
    have hne : neg ≠ pos := h1.1.symm
    simp only [decide_true, decide_eq_false hne, Bool.not_false, Bool.and_true] at hz
    have hR := Eq.symm hz
    simp [Bool.and_eq_true] at hR
    exact hR.1.symm
  have hneg : neg = neg' := by
    have hz := h12 (fun j => decide (j ≠ neg))
    have hpos_ne : pos ≠ neg := h1.1
    simp only [ne_eq, decide_not, decide_eq_false hpos_ne, Bool.not_false, decide_true,
      Bool.not_true, Bool.and_true] at hz
    have hR := Eq.symm hz
    simp [Bool.and_eq_true] at hR
    exact hR.2.symm
  exact ⟨hpos, hneg⟩

/-- Canonical positive input of a `B`-gate. -/
noncomputable def posOfB (G : TwoBankGraph) (x : G.Vertex) : G.Vertex :=
  if h : isB_G G x then Classical.choose h else x

/-- Canonical negative/select input of a `B`-gate. -/
noncomputable def negOfB (G : TwoBankGraph) (w : G.Vertex) : G.Vertex :=
  if h : isB_G G w then Classical.choose (Classical.choose_spec h) else w

lemma posOfB_eq {G : TwoBankGraph} {x y u : G.Vertex} (h : isBGate G x y u) :
    posOfB G x = y := by
  have hB : isB_G G x := ⟨y, u, h⟩
  simp only [posOfB, hB, ↓reduceDIte]
  rcases Classical.choose_spec hB with ⟨u', h'⟩
  exact (isBGate_unique h' h).1

lemma negOfB_eq {G : TwoBankGraph} {w p n : G.Vertex} (h : isBGate G w p n) :
    negOfB G w = n := by
  have hB : isB_G G w := ⟨p, n, h⟩
  simp only [negOfB, hB, ↓reduceDIte]
  have h' := Classical.choose_spec (Classical.choose_spec hB)
  exact (isBGate_unique h' h).2

private lemma closed_subset_eq_univ_of_isSCC {G : TwoBankGraph} (hscc : IsSCC G)
    (S : Set G.Vertex) (hv₀ : ∃ v₀, v₀ ∈ S)
    (hclosed : ∀ a ∈ S, ∀ b, essDep G a b → b ∈ S) : ∀ t : G.Vertex, t ∈ S := by
  rcases hv₀ with ⟨v₀, hv₀⟩
  intro t
  have hreach := hscc.2 v₀ t
  induction hreach with
  | refl => exact hv₀
  | tail _ hbc ih => exact hclosed _ ih _ hbc

private lemma isPADecomp_of_A4_inl {G : TwoBankGraph} (vx vw : Fin G.NX) (yx₀ yx₁ : Fin G.NY)
    (hneX : vx ≠ vw) (hneY : yx₀ ≠ yx₁)
    (hX : ∀ x : Fin G.NX, x = vx ∨ x = vw) (hY : ∀ y : Fin G.NY, y = yx₀ ∨ y = yx₁)
    (hvx : isAGate G (Sum.inl vx) (Sum.inr yx₀) (Sum.inr yx₁))
    (hvw : isAGate G (Sum.inl vw) (Sum.inr yx₀) (Sum.inr yx₁))
    (hy₀ : isAGate G (Sum.inr yx₀) (Sum.inl vx) (Sum.inl vw))
    (hy₁ : isAGate G (Sum.inr yx₁) (Sum.inl vx) (Sum.inl vw)) :
    IsPADecomp G := by
  refine ⟨{
    nP := 0
    nA := 1
    equivX := {
      toFun := fun x => if x = vx then Sum.inr (0, false) else Sum.inr (0, true)
      invFun := fun s => match s with
        | Sum.inl k => Fin.elim0 k
        | Sum.inr (_, false) => vx
        | Sum.inr (_, true) => vw
      left_inv := fun x => by
        rcases hX x with rfl | rfl
        · simp
        · simp [hneX.symm]
      right_inv := fun s => by
        rcases s with k | ⟨k, b⟩
        · exact Fin.elim0 k
        · have hk : k = 0 := Subsingleton.elim k 0
          subst hk
          cases b <;> simp [hneX.symm]
    }
    equivY := {
      toFun := fun y => if y = yx₀ then Sum.inr (0, false) else Sum.inr (0, true)
      invFun := fun s => match s with
        | Sum.inl k => Fin.elim0 k
        | Sum.inr (_, false) => yx₀
        | Sum.inr (_, true) => yx₁
      left_inv := fun y => by
        rcases hY y with rfl | rfl
        · simp
        · simp [hneY.symm]
      right_inv := fun s => by
        rcases s with k | ⟨k, b⟩
        · exact Fin.elim0 k
        · have hk : k = 0 := Subsingleton.elim k 0
          subst hk
          cases b <;> simp [hneY.symm]
    }
    p_evalY := fun k => Fin.elim0 k
    p_evalX := fun k => Fin.elim0 k
    a_evalY := fun k s z => by
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      cases s
      · exact hy₀.2 z
      · exact hy₁.2 z
    a_evalX := fun k s z => by
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      cases s
      · exact hvx.2 z
      · exact hvw.2 z
  }⟩

private lemma isAGate_swap {G : TwoBankGraph} {a b c : G.Vertex} (h : isAGate G a b c) :
    isAGate G.swap (match a with | Sum.inl x => Sum.inr x | Sum.inr y => Sum.inl y)
      (match b with | Sum.inl x => Sum.inr x | Sum.inr y => Sum.inl y)
      (match c with | Sum.inl x => Sum.inr x | Sum.inr y => Sum.inl y) := by
  refine ⟨fun heq => h.1 ?_, fun z => ?_⟩
  · cases b <;> cases c <;> cases heq <;> rfl
  · let z' : G.Assign := fun v => match v with | Sum.inl x => z (Sum.inr x) | Sum.inr y => z (Sum.inl y)
    have hfa := h.2 z'
    cases a <;> cases b <;> cases c <;> exact hfa

private lemma isPADecomp_of_A4 {G : TwoBankGraph} (v w x₀ x₁ : G.Vertex)
    (hneVW : v ≠ w) (hneX : x₀ ≠ x₁)
    (hall : ∀ t : G.Vertex, t = v ∨ t = w ∨ t = x₀ ∨ t = x₁)
    (hv : isAGate G v x₀ x₁) (hw : isAGate G w x₀ x₁)
    (hx₀ : isAGate G x₀ v w) (hx₁ : isAGate G x₁ v w) :
    IsPADecomp G := by
  cases hv_bank : v with
  | inl vx =>
      have hx₀_opp : ∃ yx₀ : Fin G.NY, x₀ = Sum.inr yx₀ := by
        have hd := (essDep_of_isAGate hv).mpr (Or.inl rfl)
        rcases essDep_opposite_bank hd with ⟨_, y, h1, h2⟩ | ⟨_, _, h1, _⟩
        · exact ⟨y, h2⟩
        · rw [hv_bank] at h1; cases h1
      have hx₁_opp : ∃ yx₁ : Fin G.NY, x₁ = Sum.inr yx₁ := by
        have hd := (essDep_of_isAGate hv).mpr (Or.inr rfl)
        rcases essDep_opposite_bank hd with ⟨_, y, h1, h2⟩ | ⟨_, _, h1, _⟩
        · exact ⟨y, h2⟩
        · rw [hv_bank] at h1; cases h1
      rcases hx₀_opp with ⟨yx₀, rfl⟩
      rcases hx₁_opp with ⟨yx₁, rfl⟩
      have hw_same : ∃ vw : Fin G.NX, w = Sum.inl vw := by
        have hd := (essDep_of_isAGate hx₀).mpr (Or.inr rfl)
        rcases essDep_opposite_bank hd with ⟨_, _, h1, _⟩ | ⟨_, x, _, h2⟩
        · cases h1
        · exact ⟨x, h2⟩
      rcases hw_same with ⟨vw, rfl⟩
      subst hv_bank
      have hX : ∀ x : Fin G.NX, x = vx ∨ x = vw := fun x => by
        rcases hall (Sum.inl x) with h | h | h | h
        · exact Or.inl (Sum.inl.inj h)
        · exact Or.inr (Sum.inl.inj h)
        · cases h
        · cases h
      have hY : ∀ y : Fin G.NY, y = yx₀ ∨ y = yx₁ := fun y => by
        rcases hall (Sum.inr y) with h | h | h | h
        · cases h
        · cases h
        · exact Or.inl (Sum.inr.inj h)
        · exact Or.inr (Sum.inr.inj h)
      exact isPADecomp_of_A4_inl vx vw yx₀ yx₁ (fun h => hneVW (congrArg Sum.inl h))
        (fun h => hneX (congrArg Sum.inr h)) hX hY hv hw hx₀ hx₁
  | inr vy =>
      have hx₀_opp : ∃ xx₀ : Fin G.NX, x₀ = Sum.inl xx₀ := by
        have hd := (essDep_of_isAGate hv).mpr (Or.inl rfl)
        rcases essDep_opposite_bank hd with ⟨_, _, h1, _⟩ | ⟨_, x, h1, h2⟩
        · rw [hv_bank] at h1; cases h1
        · exact ⟨x, h2⟩
      have hx₁_opp : ∃ xx₁ : Fin G.NX, x₁ = Sum.inl xx₁ := by
        have hd := (essDep_of_isAGate hv).mpr (Or.inr rfl)
        rcases essDep_opposite_bank hd with ⟨_, _, h1, _⟩ | ⟨_, x, h1, h2⟩
        · rw [hv_bank] at h1; cases h1
        · exact ⟨x, h2⟩
      rcases hx₀_opp with ⟨xx₀, rfl⟩
      rcases hx₁_opp with ⟨xx₁, rfl⟩
      have hw_same : ∃ vw : Fin G.NY, w = Sum.inr vw := by
        have hd := (essDep_of_isAGate hx₀).mpr (Or.inr rfl)
        rcases essDep_opposite_bank hd with ⟨_, y, _, h2⟩ | ⟨_, _, h1, _⟩
        · exact ⟨y, h2⟩
        · cases h1
      rcases hw_same with ⟨vw, rfl⟩
      subst hv_bank
      have hX : ∀ x : Fin G.swap.NX, x = vy ∨ x = vw := fun x => by
        rcases hall (Sum.inr x) with h | h | h | h
        · exact Or.inl (Sum.inr.inj h)
        · exact Or.inr (Sum.inr.inj h)
        · cases h
        · cases h
      have hY : ∀ y : Fin G.swap.NY, y = xx₀ ∨ y = xx₁ := fun y => by
        rcases hall (Sum.inl y) with h | h | h | h
        · cases h
        · cases h
        · exact Or.inl (Sum.inl.inj h)
        · exact Or.inr (Sum.inl.inj h)
      have hswap_pa : IsPADecomp G.swap :=
        isPADecomp_of_A4_inl vy vw xx₀ xx₁ (fun h => hneVW (congrArg Sum.inr h))
          (fun h => hneX (congrArg Sum.inl h)) hX hY
          (by simpa using isAGate_swap hv) (by simpa using isAGate_swap hw)
          (by simpa using isAGate_swap hx₀) (by simpa using isAGate_swap hx₁)
      rcases hswap_pa with ⟨d⟩
      exact ⟨d.swap⟩

/-- Finite structural certificate (`S31–S34, S36, S62, S71`) anchored directly to `G.eval`, `essDep G`,
and `gibbsLaw enc G` (`SPEC.md` §4.0). No `→ True` stubs or unconstrained gate/role oracle fields. -/
structure StructuralCert (enc : CrossingEnclosure) where
  /-- `S31` gate marginal bounds (`0.115 ≤ p ≤ 0.283`, `s ≤ 0.318`, `p + s + e ≤ 0.697`). -/
  gate_marginal_ok : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G → ∀ v : G.Vertex,
      (115 : ℝ) / 1000 ≤ probTrue enc G v ∧ probTrue enc G v ≤ (283 : ℝ) / 1000 ∧
      probPredTrue enc G v ≤ (318 : ℝ) / 1000 ∧
      probTrue enc G v + probPredTrue enc G v + probErr enc G v ≤ (697 : ℝ) / 1000
  /-- `S31/S33/S34` directed reciprocal exclusions & `B/A/U` `l=0` restrictions (`structure.md` §3). -/
  directed_exclusions_ok : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G →
    (∀ v u, isCopyGate G v u → usesWithRole G u v .P) ∧
    (∀ v u, ¬ (usesWithRole G v u .A ∧
      (usesWithRole G u v .R ∨ usesWithRole G u v .N ∨
       usesWithRole G u v .U ∨ usesWithRole G u v .I))) ∧
    (∀ v pos neg, isBGate G v pos neg → unidirCount G v = 0 →
      essDep G pos v ∧ (mutualCount G v = 1 → usesWithRole G pos v .B ∨ usesWithRole G pos v .M)) ∧
    (∀ v x₀ x₁, isAGate G v x₀ x₁ → unidirCount G v = 0 →
      (usesWithRole G x₀ v .A ∨ usesWithRole G x₀ v .T ∨ usesWithRole G x₀ v .D ∨
       usesWithRole G x₁ v .A ∨ usesWithRole G x₁ v .T ∨ usesWithRole G x₁ v .D) ∧
      (¬ usesWithRole G x₀ v .M ∧ ¬ usesWithRole G x₁ v .M)) ∧
    (∀ v sel b c, isUGate G v sel b c → unidirCount G v = 0 →
      (usesWithRole G b v .D ∧ (usesWithRole G sel v .B ∨ usesWithRole G sel v .M)) ∨
      (usesWithRole G sel v .D ∧
        (usesWithRole G c v .R ∨ usesWithRole G c v .T ∨ usesWithRole G c v .I)) ∨
      (¬ essDep G b v ∧ (usesWithRole G sel v .B ∨ usesWithRole G sel v .M) ∧
        usesWithRole G c v .I))
  /-- `S32` `X`-gate indegree lower bounds (`k = 2 → l ≥ 1`, `k ≤ 1 → l ≥ 2`). -/
  x_indegree_ok : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G → ∀ v x₀ x₁, isXGate G v x₀ x₁ →
      (mutualCount G v = 2 → 1 ≤ unidirCount G v) ∧
      (mutualCount G v ≤ 1 → 2 ≤ unidirCount G v)
  /-- `S34` `U`-gate indegree lower bound (`k + l ≥ 2`). -/
  u_indegree_ok : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G → ∀ v sel b c, isUGate G v sel b c → 2 ≤ inDegCount G v
  /-- `S36` no gate uses two indegree-1 inputs: a marked `A`-gate cannot have both inputs
  of indegree `< 2`. -/
  no_two_indeg1_ok : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G → ∀ v x₀ x₁,
      isMarkedA_G G v → isAGate G v x₀ x₁ →
      indegGe2A_G G x₀ ∨ indegGe2A_G G x₁
  /-- `S71` 3-site open `A` triple exclusion: an `l = 0` marked `A`-gate has both mutual
  `A`-neighbors of indegree `≥ 2`. -/
  a_triple_open_impossible : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G → ∀ v,
      isMarkedA_G G v → ¬ hasUnidirA_G G v →
      ∀ u, mutualA_G G v u → indegGe2A_G G u
  /-- `S71` closed 5-vertex `A`-graph bound (`Ω(A_5) < 0.984406`). -/
  closed_A5_lt_one : ∀ H : TwoBankGraph, IsClosedA5 H →
    Omega_part enc H < (984406 : ℝ) / 1000000
  /-- `S62` closed 4-vertex `B`-graph bound (`Ω(B_4) < 0.993021`). -/
  closed_B4_lt_one : ∀ H : TwoBankGraph, IsClosedB4 H →
    Omega_part enc H < (993021 : ℝ) / 1000000
  /-- `S62` `HH/HL/LL` 4-site open `B`-chain exclusion under `ExtremalRewriteBound enc G`. -/
  b_chain_4_impossible : ∀ G : TwoBankGraph, IsSCC G → 1 ≤ Omega_part enc G → ¬ IsPADecomp G →
    ExtremalRewriteBound enc G → ∀ x y u v p_u p_v : G.Vertex,
      isMarkedB_G G x → isMarkedB_G G y →
      isBGate G x y u → isBGate G y x v →
      isBGate G u p_u x → isBGate G v p_v y →
      unidirCount G u = 0 → unidirCount G v = 0 →
      (p_u ≠ v ∨ p_v ≠ u) → False

/-- Integer `G_A(v)` charge (`structure.md` §5.1), determined directly from `G`. -/
noncomputable def GA_charge (G : TwoBankGraph) (v : G.Vertex) : ℤ :=
  if isMarkedA_G G v then (if hasUnidirA_G G v then -1 else -2)
  else if isA_G G v ∧ indegGe2A_G G v ∧ ∃ u, mutualA_G G v u then 1
  else 0

/-- Integer `G_B(v)` charge (`structure.md` §5.2), determined directly from `G`. -/
noncomputable def GB_charge (G : TwoBankGraph) (v : G.Vertex) : ℤ :=
  (if isMarkedB_G G v then -1 else 0) +
  (if unmarkedB_pos1_G G v then 1 else 0) +
  (if hasUnidirB_pos2_G G v then 2 else 0)

private lemma isAGate_of_two_deps {G : TwoBankGraph} {a b c : G.Vertex}
    (hA : isA_G G a) (hne : b ≠ c) (hb : essDep G a b) (hc : essDep G a c) :
    isAGate G a b c := by
  rcases hA with ⟨x₀, x₁, ha⟩
  rcases (essDep_of_isAGate ha).mp hb with rfl | rfl <;>
    rcases (essDep_of_isAGate ha).mp hc with h | h
  · subst h; exact (hne rfl).elim
  · subst h; exact ha
  · subst h; exact isAGate_symm ha
  · subst h; exact (hne rfl).elim

private lemma a_diamond_closed_contradiction (G : TwoBankGraph)
    (hscc : IsSCC G) (hnotPA : ¬ IsPADecomp G)
    {v u other w : G.Vertex}
    (hv : isAGate G v u other) (hw_ne : w ≠ v)
    (hother_v : essDep G other v) (hother_w : essDep G other w) (hotherA : isA_G G other)
    (hu_marked : isMarkedA_G G u) (huv : essDep G u v) (hu_w : essDep G u w) : False := by
  rcases hu_marked with ⟨y₀, y₁, huA, hy₀A, hy₁A, hy₀u, hy₁u, z, hzne, hy₀z, hy₁z⟩
  have huAG : isAGate G u v w := isAGate_of_two_deps ⟨y₀, y₁, huA⟩ hw_ne.symm huv hu_w
  have hwA : isA_G G w := by
    rcases (essDep_of_isAGate huA).mp hu_w with rfl | rfl
    · exact hy₀A
    · exact hy₁A
  have hwu : essDep G w u := by
    rcases (essDep_of_isAGate huA).mp hu_w with rfl | rfl
    · exact hy₀u
    · exact hy₁u
  have hvz : essDep G v z := by
    rcases (essDep_of_isAGate huA).mp huv with rfl | rfl
    · exact hy₀z
    · exact hy₁z
  have hwz : essDep G w z := by
    rcases (essDep_of_isAGate huA).mp hu_w with rfl | rfl
    · exact hy₀z
    · exact hy₁z
  have hz_eq : z = other := by
    rcases (essDep_of_isAGate hv).mp hvz with rfl | rfl
    · exact (hzne rfl).elim
    · rfl
  subst hz_eq
  have hwAG : isAGate G w u z := isAGate_of_two_deps hwA hv.1 hwu hwz
  have hoAG : isAGate G z v w := isAGate_of_two_deps hotherA hw_ne.symm hother_v hother_w
  let S : Set G.Vertex := {a | a = v ∨ a = w ∨ a = u ∨ a = z}
  have hall : ∀ t : G.Vertex, t = v ∨ t = w ∨ t = u ∨ t = z := by
    refine closed_subset_eq_univ_of_isSCC hscc S ⟨v, Or.inl rfl⟩ ?_
    intro a ha b hab
    rcases ha with rfl | rfl | rfl | rfl
    · rcases (essDep_of_isAGate hv).mp hab with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases (essDep_of_isAGate hwAG).mp hab with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases (essDep_of_isAGate huAG).mp hab with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases (essDep_of_isAGate hoAG).mp hab with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  exact hnotPA (isPADecomp_of_A4 v w u z hw_ne.symm hv.1 hall hv hwAG huAG hoAG)

private lemma marked_A_other_of_pair {G : TwoBankGraph} {v₁ v₂ u : G.Vertex}
    (hv₁ : isMarkedA_G G v₁) (hne : v₁ ≠ v₂) (hvu : essDep G v₁ u)
    (huAG : isAGate G u v₁ v₂) :
    ∃ other, isAGate G v₁ u other ∧ isAGate G other v₁ v₂ := by
  rcases hv₁ with ⟨x₀, x₁, hvA, hx₀A, hx₁A, hx₀v, hx₁v, w, hw_ne, hx₀w, hx₁w⟩
  rcases (essDep_of_isAGate hvA).mp hvu with rfl | rfl
  · have hw_v₂ : w = v₂ := by
      rcases (essDep_of_isAGate huAG).mp hx₀w with h | h
      · exact (hw_ne h).elim
      · exact h
    subst hw_v₂
    exact ⟨x₁, hvA, isAGate_of_two_deps hx₁A hne hx₁v hx₁w⟩
  · have hw_v₂ : w = v₂ := by
      rcases (essDep_of_isAGate huAG).mp hx₁w with h | h
      · exact (hw_ne h).elim
      · exact h
    subst hw_v₂
    exact ⟨x₀, isAGate_symm hvA, isAGate_of_two_deps hx₀A hne hx₀v hx₀w⟩

/-- **Global `A`-gate count sum is nonnegative** (`structure.md` §5.1). -/
theorem sum_GA_nonneg (enc : CrossingEnclosure) (sc : StructuralCert enc) (G : TwoBankGraph)
    (hscc : IsSCC G) (hge : 1 ≤ Omega_part enc G) (hnotPA : ¬ IsPADecomp G)
    (hext : ExtremalRewriteBound enc G) :
    (0 : ℤ) ≤ ∑ v : G.Vertex, GA_charge G v := by
  have hS36 := sc.no_two_indeg1_ok G hscc hge hnotPA hext
  have hS71_open := sc.a_triple_open_impossible G hscc hge hnotPA hext
  have h_unmarked : ∀ v u, isMarkedA_G G v → mutualA_G G v u → ¬ isMarkedA_G G u := by
    intro v u hv hmut hu
    rcases hv with ⟨x₀, x₁, hvA, hx₀A, hx₁A, hx₀v, hx₁v, w, hw_ne, hx₀w, hx₁w⟩
    rcases (essDep_of_isAGate hvA).mp hmut.2.2.1 with rfl | rfl
    · exact a_diamond_closed_contradiction G hscc hnotPA hvA hw_ne hx₁v hx₁w hx₁A hu hmut.2.2.2 hx₀w
    · exact a_diamond_closed_contradiction G hscc hnotPA (isAGate_symm hvA) hw_ne hx₀v hx₀w hx₀A hu hmut.2.2.2 hx₁w
  have h_uniq : ∀ u v₁ v₂, isMarkedA_G G v₁ → isMarkedA_G G v₂ →
      mutualA_G G v₁ u → mutualA_G G v₂ u → v₁ = v₂ := by
    intro u v₁ v₂ hv₁ hv₂ hm₁ hm₂
    by_contra hne
    have huAG : isAGate G u v₁ v₂ := isAGate_of_two_deps hm₁.2.1 hne hm₁.2.2.2 hm₂.2.2.2
    rcases marked_A_other_of_pair hv₁ hne hm₁.2.2.1 huAG with ⟨other₁, hv₁AG, ho₁AG⟩
    rcases marked_A_other_of_pair hv₂ (Ne.symm hne) hm₂.2.2.1 (isAGate_symm huAG) with
      ⟨other₂, hv₂AG, ho₂AG⟩
    have ho₂AG' : isAGate G other₂ v₁ v₂ := isAGate_symm ho₂AG
    let S : Set G.Vertex := {a | a = v₁ ∨ a = v₂ ∨ a = u ∨ a = other₁ ∨ a = other₂}
    have hall : ∀ t : G.Vertex, t = v₁ ∨ t = v₂ ∨ t = u ∨ t = other₁ ∨ t = other₂ := by
      refine closed_subset_eq_univ_of_isSCC hscc S ⟨v₁, Or.inl rfl⟩ ?_
      intro a ha b hab
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · rcases (essDep_of_isAGate hv₁AG).mp hab with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rcases (essDep_of_isAGate hv₂AG).mp hab with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rcases (essDep_of_isAGate huAG).mp hab with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases (essDep_of_isAGate ho₁AG).mp hab with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases (essDep_of_isAGate ho₂AG').mp hab with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    by_cases h12 : other₁ = other₂
    · subst h12
      have hall4 : ∀ t : G.Vertex, t = v₁ ∨ t = v₂ ∨ t = u ∨ t = other₁ := fun t => by
        rcases hall t with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
      exact hnotPA (isPADecomp_of_A4 v₁ v₂ u other₁ hne hv₁AG.1 hall4 hv₁AG hv₂AG huAG ho₁AG)
    · have hA5 : IsClosedA5 G :=
        ⟨v₁, v₂, u, other₁, other₂, hne, hv₁AG.1, hv₂AG.1, h12, hall,
          hv₁AG, hv₂AG, huAG, ho₁AG, ho₂AG'⟩
      have hlt := sc.closed_A5_lt_one G hA5
      linarith
  let M : Finset G.Vertex := Finset.univ.filter (fun v => isMarkedA_G G v)
  let U : Finset G.Vertex := Finset.univ.filter (fun u =>
    ¬ isMarkedA_G G u ∧ isA_G G u ∧ indegGe2A_G G u ∧ ∃ v, mutualA_G G u v)
  let S : G.Vertex → Finset G.Vertex := fun v =>
    Finset.univ.filter (fun u => mutualA_G G v u ∧ indegGe2A_G G u)
  have hS_sub : ∀ v ∈ M, S v ⊆ U := by
    intro v hv u hu
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmut_uv : mutualA_G G u v := ⟨hu.1.2.1, hu.1.1, hu.1.2.2.2, hu.1.2.2.1⟩
    exact ⟨h_unmarked v u hv hu.1, hu.1.2.1, hu.2, ⟨v, hmut_uv⟩⟩
  have hS_disj : (M : Set G.Vertex).PairwiseDisjoint S := by
    intro v₁ hv₁ v₂ hv₂ hne
    simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    exact hne (h_uniq u v₁ v₂ hv₁ hv₂ hu₁.1 hu₂.1)
  have hneed : ∀ v ∈ M,
      (if hasUnidirA_G G v then (1 : ℤ) else 2) ≤ (S v).card := by
    intro v hv
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨u₁, u₂, hvA, hu₁A, hu₂A, hu₁v, hu₂v, w, hw_ne, hu₁w, hu₂w⟩
    have hv_marked : isMarkedA_G G v :=
      ⟨u₁, u₂, hvA, hu₁A, hu₂A, hu₁v, hu₂v, w, hw_ne, hu₁w, hu₂w⟩
    have hm₁ : mutualA_G G v u₁ :=
      ⟨⟨u₁, u₂, hvA⟩, hu₁A, (essDep_of_isAGate hvA).mpr (Or.inl rfl), hu₁v⟩
    have hm₂ : mutualA_G G v u₂ :=
      ⟨⟨u₁, u₂, hvA⟩, hu₂A, (essDep_of_isAGate hvA).mpr (Or.inr rfl), hu₂v⟩
    by_cases hun : hasUnidirA_G G v
    · simp only [hun, ↓reduceIte]
      have hind := hS36 v u₁ u₂ hv_marked hvA
      have hne_S : (S v).Nonempty := by
        rcases hind with h1 | h2
        · exact ⟨u₁, by simp [S, hm₁, h1]⟩
        · exact ⟨u₂, by simp [S, hm₂, h2]⟩
      exact_mod_cast Finset.card_pos.mpr hne_S
    · simp only [hun, ↓reduceIte]
      have h1 : indegGe2A_G G u₁ := hS71_open v hv_marked hun u₁ hm₁
      have h2 : indegGe2A_G G u₂ := hS71_open v hv_marked hun u₂ hm₂
      have hpair_sub : ({u₁, u₂} : Finset G.Vertex) ⊆ S v := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [S, hm₁, hm₂, h1, h2]
      have hcard2 : 2 ≤ (S v).card := by
        calc 2 = ({u₁, u₂} : Finset G.Vertex).card := (Finset.card_pair hvA.1).symm
          _ ≤ (S v).card := Finset.card_le_card hpair_sub
      exact_mod_cast hcard2
  have hsum_neg : (∑ v ∈ M, if hasUnidirA_G G v then (1 : ℤ) else 2) ≤ (U.card : ℤ) := by
    calc (∑ v ∈ M, if hasUnidirA_G G v then (1 : ℤ) else 2)
        ≤ ∑ v ∈ M, ((S v).card : ℤ) := Finset.sum_le_sum hneed
      _ = ((M.biUnion S).card : ℤ) := by
          norm_cast
          exact (Finset.card_biUnion hS_disj).symm
      _ ≤ (U.card : ℤ) := by
          norm_cast
          exact Finset.card_le_card (Finset.biUnion_subset.mpr hS_sub)
  have hsplit : (∑ v : G.Vertex, GA_charge G v) =
      (U.card : ℤ) - ∑ v ∈ M, if hasUnidirA_G G v then (1 : ℤ) else 2 := by
    have hdisj_MU : Disjoint M U := by
      rw [Finset.disjoint_left]
      intro v hvM hvU
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hvM
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hvU
      exact hvU.1 hvM
    have hzero : ∀ v : G.Vertex, v ∉ M → v ∉ U → GA_charge G v = 0 := by
      intro v hvM hvU
      simp only [M, U, Finset.mem_filter, Finset.mem_univ, true_and] at hvM hvU
      have hnot : ¬ (isA_G G v ∧ indegGe2A_G G v ∧ ∃ u, mutualA_G G v u) :=
        fun h => hvU ⟨hvM, h⟩
      simp only [GA_charge, hvM, hnot, ↓reduceIte]
    have hsum_all : (∑ v : G.Vertex, GA_charge G v) =
        (∑ v ∈ M, GA_charge G v) + ∑ v ∈ U, GA_charge G v := by
      rw [← Finset.sum_union hdisj_MU]
      refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hnotin => ?_).symm
      rw [Finset.mem_union, not_or] at hnotin
      exact hzero v hnotin.1 hnotin.2
    rw [hsum_all]
    have hM_sum : (∑ v ∈ M, GA_charge G v) =
        - ∑ v ∈ M, if hasUnidirA_G G v then (1 : ℤ) else 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      by_cases hun : hasUnidirA_G G v <;> simp [GA_charge, hv, hun]
    have hU_sum : (∑ v ∈ U, GA_charge G v) = (U.card : ℤ) := by
      calc (∑ v ∈ U, GA_charge G v)
          = ∑ _v ∈ U, (1 : ℤ) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            simp [GA_charge, hv.1, hv.2]
        _ = (U.card : ℤ) := by simp
    rw [hM_sum, hU_sum]
    ring
  linarith

private def isBankX (G : TwoBankGraph) : G.Vertex → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- **Global `B`-gate count sum is nonnegative** (`structure.md` §5.2). -/
theorem sum_GB_nonneg (enc : CrossingEnclosure) (sc : StructuralCert enc) (G : TwoBankGraph)
    (hscc : IsSCC G) (hge : 1 ≤ Omega_part enc G) (hnotPA : ¬ IsPADecomp G)
    (hext : ExtremalRewriteBound enc G) :
    (0 : ℤ) ≤ ∑ v : G.Vertex, GB_charge G v := by
  have hS33 := (sc.directed_exclusions_ok G hscc hge hnotPA hext).2.2.1
  let M : Finset G.Vertex := Finset.univ.filter (fun v => isMarkedB_G G v)
  let M₁ : Finset G.Vertex := M.filter (fun v => ¬ isMarkedB_G G (posOfB G v))
  let M₂ : Finset G.Vertex := M.filter (fun v => isMarkedB_G G (posOfB G v))
  let U₁ : Finset G.Vertex := Finset.univ.filter (fun y => unmarkedB_pos1_G G y)
  let U₂ : Finset G.Vertex := Finset.univ.filter (fun w => hasUnidirB_pos2_G G w)
  have hM_part : M.card = M₁.card + M₂.card := by
    have hdisj : Disjoint M₁ M₂ := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [M₁, M₂, Finset.mem_filter] at hv₁ hv₂
      exact hv₁.2 hv₂.2
    have hunion : M₁ ∪ M₂ = M := by
      ext v
      simp only [M₁, M₂, Finset.mem_union, Finset.mem_filter]
      by_cases h : isMarkedB_G G (posOfB G v) <;> simp [h]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hM₁_le : M₁.card ≤ U₁.card := by
    refine Finset.card_le_card_of_injOn (posOfB G) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, M₁, M, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx.1 with ⟨_, y, u, hxB, hyxB, _, hynoS⟩
      rw [posOfB_eq hxB] at hx ⊢
      rcases hyxB with ⟨v, hyB⟩
      have hv_dep : essDep G v y := by
        by_contra hnot
        exact hynoS ⟨x, v, hyB, hnot⟩
      have hx_dep : essDep G x y := (essDep_of_isBGate hxB).mpr (Or.inl rfl)
      simp only [Finset.mem_coe, U₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.2, x, v, hyB, hx_dep, hv_dep, ⟨u, hxB⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, M₁, M, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      rcases hx₁.1 with ⟨_, y₁, u₁, hx₁B, hy₁x₁B, _, _⟩
      rcases hx₂.1 with ⟨_, y₂, u₂, hx₂B, hy₂x₂B, _, _⟩
      have hy_eq : y₁ = y₂ := by
        rw [← posOfB_eq hx₁B, ← posOfB_eq hx₂B]
        exact heq
      subst hy_eq
      rcases hy₁x₁B with ⟨v₁, hyB₁⟩
      rcases hy₂x₂B with ⟨v₂, hyB₂⟩
      exact (isBGate_unique hyB₁ hyB₂).1
  have hM₂_le : M₂.card ≤ 2 * U₂.card := by
    have h_exist : ∀ x ∈ M₂, ∃ w ∈ U₂, negOfB G w = x ∨ negOfB G w = posOfB G x := by
      intro x hx
      simp only [M₂, M, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx_marked : isMarkedB_G G x := hx.1
      rcases hx.1 with ⟨_, y, u, hxB, hyxB, huxR, _⟩
      have hpos_x : posOfB G x = y := posOfB_eq hxB
      have hy_marked : isMarkedB_G G y := hpos_x ▸ hx.2
      rcases hyxB with ⟨v, hyB⟩
      rcases huxR with ⟨p_u, huB⟩
      have hy_marked' := hy_marked
      rcases hy_marked' with ⟨_, y', v', hyB', _, hvyR', _⟩
      have hy_uniq := isBGate_unique hyB' hyB
      have hv_eq : v' = v := hy_uniq.2
      rw [hv_eq] at hyB' hvyR'
      rcases hvyR' with ⟨p_v, hvB⟩
      by_cases hu0 : 0 < unidirCount G u
      · have hw : hasUnidirB_pos2_G G u := ⟨hu0, p_u, x, huB, ⟨y, hxB⟩⟩
        exact ⟨u, by simp [U₂, hw], Or.inl (negOfB_eq huB)⟩
      · by_cases hv0 : 0 < unidirCount G v
        · have hw : hasUnidirB_pos2_G G v := ⟨hv0, p_v, y, hvB, ⟨x, hyB⟩⟩
          exact ⟨v, by simp [U₂, hw], Or.inr ((negOfB_eq hvB).trans hpos_x.symm)⟩
        · have hu_zero : unidirCount G u = 0 := by omega
          have hv_zero : unidirCount G v = 0 := by omega
          by_cases hloop : p_u = v ∧ p_v = u
          · exfalso
            rcases hloop with ⟨hp_u, hp_v⟩
            rw [hp_u] at huB
            rw [hp_v] at hvB
            have hbank_ne : ∀ {a b : G.Vertex}, essDep G a b → isBankX G a ≠ isBankX G b := by
              intro a b hd
              rcases essDep_opposite_bank hd with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> simp [isBankX]
            have hxy : x ≠ y := by
              intro heq; subst heq
              exact hbank_ne ((essDep_of_isBGate hxB).mpr (Or.inl rfl)) rfl
            have hxu : x ≠ u := by
              intro heq; subst heq
              exact hbank_ne ((essDep_of_isBGate hxB).mpr (Or.inr rfl)) rfl
            have hyv : y ≠ v := by
              intro heq; subst heq
              exact hbank_ne ((essDep_of_isBGate hyB).mpr (Or.inr rfl)) rfl
            have huv : u ≠ v := by
              intro heq
              have h1 := hbank_ne ((essDep_of_isBGate hxB).mpr (Or.inr rfl))
              have h2 := hbank_ne ((essDep_of_isBGate hyB).mpr (Or.inr rfl))
              have h3 := hbank_ne ((essDep_of_isBGate hxB).mpr (Or.inl rfl))
              rw [heq] at h1
              revert h1 h2 h3
              cases isBankX G x <;> cases isBankX G y <;> cases isBankX G v <;> simp
            have hxv : x ≠ v := by
              intro heq
              subst heq
              exact hxB.1 (isBGate_unique hxB hvB).1
            have hyu : y ≠ u := by
              intro heq
              subst heq
              exact hyB.1 (isBGate_unique hyB huB).1
            let S : Set G.Vertex := {a | a = x ∨ a = y ∨ a = u ∨ a = v}
            have hall : ∀ w : G.Vertex, w = x ∨ w = y ∨ w = u ∨ w = v := by
              refine closed_subset_eq_univ_of_isSCC hscc S ⟨x, Or.inl rfl⟩ ?_
              intro a ha b hab
              rcases ha with rfl | rfl | rfl | rfl
              · rcases (essDep_of_isBGate hxB).mp hab with rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · rcases (essDep_of_isBGate hyB).mp hab with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr rfl))
              · rcases (essDep_of_isBGate huB).mp hab with rfl | rfl
                · exact Or.inr (Or.inr (Or.inr rfl))
                · exact Or.inl rfl
              · rcases (essDep_of_isBGate hvB).mp hab with rfl | rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inl rfl)
            have hB4 : IsClosedB4 G :=
              ⟨x, y, u, v, hxy, huv, hxu, hxv, hyu, hyv, hall, hxB, hyB, huB, hvB⟩
            have hlt := sc.closed_B4_lt_one G hB4
            linarith
          · exfalso
            exact sc.b_chain_4_impossible G hscc hge hnotPA hext x y u v p_u p_v
              hx_marked hy_marked hxB hyB huB hvB hu_zero hv_zero (not_and_or.mp hloop)
    have hfiber : ∀ w ∈ U₂, #{x ∈ M₂ | negOfB G w = x ∨ negOfB G w = posOfB G x} ≤ 2 := by
      intro w _
      let t := negOfB G w
      have hsub : {x ∈ M₂ | t = x ∨ t = posOfB G x} ⊆ {t, posOfB G t} := by
        intro x hx
        simp only [Finset.mem_filter, M₂, M, Finset.mem_univ, true_and] at hx
        rcases hx.2 with htx | hty
        · simp [htx]
        · rcases hx.1.1 with ⟨_, y, u, hxB, hyxB, _, _⟩
          rcases hyxB with ⟨v, hyB⟩
          have hpos_x : posOfB G x = y := posOfB_eq hxB
          have hpos_y : posOfB G y = x := posOfB_eq hyB
          have htx_eq : posOfB G t = x := by
            rw [hty, hpos_x, hpos_y]
          simp [htx_eq]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    calc M₂.card
        ≤ (U₂.biUnion fun w => {x ∈ M₂ | negOfB G w = x ∨ negOfB G w = posOfB G x}).card := by
          refine Finset.card_le_card fun x hx => ?_
          rcases h_exist x hx with ⟨w, hw, hwt⟩
          exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hx, hwt⟩⟩
      _ ≤ ∑ w ∈ U₂, #{x ∈ M₂ | negOfB G w = x ∨ negOfB G w = posOfB G x} :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ U₂, 2 := Finset.sum_le_sum hfiber
      _ = 2 * U₂.card := by simp [mul_comm]
  have hsum_eq : (∑ v : G.Vertex, GB_charge G v) =
      (U₁.card : ℤ) + 2 * (U₂.card : ℤ) - (M.card : ℤ) := by
    simp only [GB_charge, Finset.sum_add_distrib]
    have h1 : (∑ v : G.Vertex, if isMarkedB_G G v then (-1 : ℤ) else 0) = -(M.card : ℤ) := by
      rw [← Finset.sum_filter]
      simp [M]
    have h2 : (∑ v : G.Vertex, if unmarkedB_pos1_G G v then (1 : ℤ) else 0) = (U₁.card : ℤ) := by
      rw [← Finset.sum_filter]
      simp [U₁]
    have h3 : (∑ v : G.Vertex, if hasUnidirB_pos2_G G v then (2 : ℤ) else 0) = 2 * (U₂.card : ℤ) := by
      rw [← Finset.sum_filter]
      simp [U₂, mul_comm]
    rw [h1, h2, h3]
    ring
  rw [hsum_eq]
  omega

end StructuralCertificateAndCounts

end R304S79.Structure

