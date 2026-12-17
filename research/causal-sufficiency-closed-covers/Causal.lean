import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic

/-!
A finite-horizon support-certificate theorem and a sharp two-cut width separation.
Stages are indexed by the number of stages *after* them; terminal depth is 0.
All actions are selected simultaneously for a memory/request row, not per world.
-/
namespace Causal

section Support
variable {X M Q P O G : Type}

structure Arena (X M Q P O G : Type) where
  offered : ℕ → X → Q → Prop
  safe : ℕ → X → M → Q → G → P → Prop
  edge : ℕ → X → M → Q → G → P → O → X → Prop
  write : ℕ → M → Q → G → P → O → M
  finish : M → X → Prop

def Plan (M Q P G : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => G × (M → Q → P) × Plan M Q P G n

variable (a : Arena X M Q P O G)

def win : (n : ℕ) → Plan M Q P G n → M → X → Prop
  | 0, _, m, x => a.finish m x
  | n+1, π, m, x => ∀ q, a.offered n x q →
      a.safe n x m q π.1 (π.2.1 m q) ∧
      ∀ o y, a.edge n x m q π.1 (π.2.1 m q) o y →
        win n π.2.2 (a.write n m q π.1 (π.2.1 m q) o) y

def stepOK (n : ℕ) (S U : M → X → Prop) (g : G) (m : M) (q : Q) (p : P) : Prop :=
  ∀ x, S m x → a.offered n x q →
    a.safe n x m q g p ∧
    ∀ o y, a.edge n x m q g p o y → U (a.write n m q g p o) y

def viable : ℕ → (M → X → Prop) → Prop
  | 0, S => ∀ m x, S m x → a.finish m x
  | n+1, S => ∃ (U : M → X → Prop) (g : G),
      viable n U ∧ ∀ m q, ∃ p, stepOK a n S U g m q p

/-- A tuple of cells, not just each cell on its own, has a single realizing suffix. -/
theorem realization (n : ℕ) (S : M → X → Prop) :
    viable a n S ↔ ∃ π : Plan M Q P G n, ∀ m x, S m x → win a n π m x := by
  induction n generalizing S with
  | zero =>
    constructor
    · intro h
      exact ⟨(), h⟩
    · rintro ⟨_, h⟩
      exact h
  | succ n ih =>
    constructor
    · intro hs
      obtain ⟨U, g, hU, rows⟩ := hs
      obtain ⟨tail, ht⟩ := (ih U).mp hU
      obtain ⟨row, hr⟩ := Classical.axiomOfChoice
        (fun m => Classical.axiomOfChoice (rows m))
      refine ⟨(g, row, tail), ?_⟩
      intro m x hx
      refine fun q hq => ⟨(hr m q x hx hq).1, ?_⟩
      intro o y hxy
      exact ht _ y ((hr m q x hx hq).2 o y hxy)
    · rintro ⟨π, hp⟩
      refine ⟨win a n π.2.2, π.1, (ih _).mpr ⟨π.2.2, fun _ _ z => z⟩, ?_⟩
      exact fun m q => ⟨π.2.1 m q, fun x hx hq => hp m x hx q hq⟩

theorem down (n : ℕ) {S U : M → X → Prop}
    (h : viable a n U) (hs : ∀ m x, S m x → U m x) : viable a n S := by
  obtain ⟨π, hw⟩ := (realization a n U).mp h
  exact (realization a n S).mpr ⟨π, fun m x z => hw m x (hs m x z)⟩

/-- An old observation can leave several latent worlds possible; the encoder sees
only that observation. Nothing in the transition law grants access to x. -/
theorem start_iff {I : Type} (n : ℕ) (starts : I → X → Prop) :
    (∃ S, viable a n S ∧ ∀ i, ∃ m, ∀ x, starts i x → S m x) ↔
    ∃ (e : I → M) (π : Plan M Q P G n), ∀ i x, starts i x → win a n π (e i) x := by
  constructor
  · rintro ⟨S, hs, he⟩
    obtain ⟨π, hw⟩ := (realization a n S).mp hs
    obtain ⟨e, h⟩ := Classical.axiomOfChoice he
    exact ⟨e, π, fun i x hx => hw _ _ (h i x hx)⟩
  · rintro ⟨e, π, h⟩
    exact ⟨win a n π, (realization a n _).mpr ⟨π, fun _ _ z => z⟩,
      fun i => ⟨e i, h i⟩⟩
end Support

/-! A first answer is required; the public challenge then arrives once, with
no replay. Terminal acceptability can be multi-valued. -/
section TwoCuts
variable {H R U L P E : Type}

structure Code (tag : H → R) (ok : H → U → P → Prop) (E L : Type) where
  enc : H → E
  answer : E → R
  update : E → U → L
  read : L → P
  tagged : ∀ h, answer (enc h) = tag h
  valid : ∀ h u, ok h u (read (update (enc h) u))

/-- Collapse the old alphabet to the tag times the entire response vector. -/
def compact {tag : H → R} {ok : H → U → P → Prop}
    (c : Code tag ok E L) : Code tag ok (R × (U → L)) L where
  enc h := (tag h, c.update (c.enc h))
  answer p := p.1
  update p := p.2
  read := c.read
  tagged _ := rfl
  valid := c.valid

theorem compact_width [Fintype R] [Fintype U] [Fintype L] [DecidableEq U] :
    Fintype.card (R × (U → L)) = Fintype.card R * Fintype.card L ^ Fintype.card U := by
  rw [Fintype.card_prod, Fintype.card_fun]

/-- Existence of one chosen set of terminal ports and a rectangular cover. -/
theorem rectangles (tag : H → R) (ok : H → U → P → Prop) :
    Nonempty (Code tag ok E L) ↔
    ∃ (port : L → P) (book : E → R × (U → L)), ∀ h, ∃ e,
      (book e).1 = tag h ∧ ∀ u, ok h u (port ((book e).2 u)) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.read, fun e => (c.answer e, c.update e), fun h =>
      ⟨c.enc h, c.tagged h, c.valid h⟩⟩
  · rintro ⟨port, book, h⟩
    obtain ⟨e, he⟩ := Classical.axiomOfChoice h
    exact ⟨⟨e, fun t => (book t).1, fun t => (book t).2, port,
      fun w => (he w).1, fun w => (he w).2⟩⟩
end TwoCuts


section RowColumn
variable {R S U E L : Type}

def permit (h : R × (U → S)) (u : U) (p : R ⊕ S) : Prop :=
  p = Sum.inl h.1 ∨ p = Sum.inr (h.2 u)

abbrev Device (R S U E L : Type) := Code (Prod.fst : R × (U → S) → R) permit E L

def rowOnly (R S U : Type) : Device R S U R R where
  enc h := h.1
  answer i := i
  update i _ := i
  read i := .inl i
  tagged _ := rfl
  valid _ _ := Or.inl rfl

/-- Keep selected row modes as one type each; for remaining rows keep the
entire next-address vector, and send only the selected coordinate onward. -/
def split (D : R → Prop) [DecidablePred D] (S U : Type) :
    Device R S U ({i // D i} ⊕ ({i // ¬ D i} × (U → S))) ({i // D i} ⊕ S) where
  enc h := if j : D h.1 then .inl ⟨h.1,j⟩ else .inr (⟨h.1,j⟩, h.2)
  answer e := e.elim Subtype.val (fun t => t.1.val)
  update e u := e.elim Sum.inl (fun t => .inr (t.2 u))
  read l := l.elim (fun i => .inl i.val) Sum.inr
  tagged h := by by_cases j : D h.1 <;> simp [j]
  valid h u := by by_cases j : D h.1 <;> simp [j, permit]

variable (c : Device R S U E L)
def active (i : R) : Prop := ∃ l, c.read l = .inl i

/-- A missing row port forces every column choice at that row. -/
theorem forced {i : R} (hi : ¬ active c i) (j : U → S) (u : U) :
    c.read (c.update (c.enc (i,j)) u) = .inr (j u) := by
  rcases c.valid (i,j) u with h|h
  · exact (hi ⟨_, h⟩).elim
  · exact h

theorem late_rows [Fintype R] [Fintype L] (h : ∀ i, active c i) :
    Fintype.card R ≤ Fintype.card L := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
  apply Fintype.card_le_of_injective f
  intro i j e
  exact Sum.inl.inj ((hf i).symm.trans ((congrArg c.read e).trans (hf j)))

include c in
theorem early_rows [Fintype R] [Fintype E] (s : S) :
    Fintype.card R ≤ Fintype.card E := by
  apply Fintype.card_le_of_injective (fun i => c.enc (i, fun _ => s))
  intro i j e
  exact (c.tagged (i, fun _ => s)).symm.trans
    ((congrArg c.answer e).trans (c.tagged (j, fun _ => s)))

theorem late_split [Fintype {i // active c i}] [Fintype S] [Fintype L]
    (u : U) {i : R} (h : ¬ active c i) :
    Fintype.card {i // active c i} + Fintype.card S ≤ Fintype.card L := by
  let ports : ({i // active c i} ⊕ S) → R ⊕ S :=
    Sum.elim (fun a => .inl a.val) Sum.inr
  have hinj : Function.Injective ports := by
    intro a b e
    cases a <;> cases b <;> simp [ports] at e ⊢
    · exact Subtype.ext e
    · exact e
  have witness : ∀ t, ∃ l, c.read l = ports t := by
    rintro (a|j)
    · exact a.property
    · exact ⟨_, forced c h (fun _ => j) u⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice witness
  rw [← Fintype.card_sum]
  apply Fintype.card_le_of_injective f
  intro a b e
  exact hinj ((hf a).symm.trans ((congrArg c.read e).trans (hf b)))

theorem early_split [Fintype R] [Fintype S] [Fintype U] [DecidableEq U] [Fintype E]
    [Fintype {i // active c i}] [Fintype {i // ¬ active c i}] (s : S) :
    Fintype.card {i // active c i} +
      (Fintype.card R - Fintype.card {i // active c i}) *
      Fintype.card S ^ Fintype.card U ≤ Fintype.card E := by
  let words := {i // active c i} ⊕ ({i // ¬ active c i} × (U → S))
  let rep : words → R × (U → S) :=
    Sum.elim (fun a => (a.val, fun _ => s)) (fun t => (t.1.val, t.2))
  have hi : Function.Injective (fun w => c.enc (rep w)) := by
    intro a b h
    have tags : (rep a).1 = (rep b).1 :=
      (c.tagged _).symm.trans ((congrArg c.answer h).trans (c.tagged _))
    cases a with
    | inl i =>
      cases b with
      | inl k => exact congrArg Sum.inl (Subtype.ext tags)
      | inr k =>
        change i.val = k.1.val at tags
        exact (k.1.property (tags ▸ i.property)).elim
    | inr i =>
      cases b with
      | inl k =>
        change i.1.val = k.val at tags
        exact (i.1.property (tags.symm ▸ k.property)).elim
      | inr k =>
        refine congrArg Sum.inr (Prod.ext (Subtype.ext tags) ?_)
        funext u
        apply Sum.inr.inj (α := R)
        exact (forced c i.1.property i.2 u).symm.trans
          ((congrArg (fun e => c.read (c.update e u)) h).trans
            (forced c k.1.property k.2 u))
  have hc := Fintype.card_le_of_injective _ hi
  change Fintype.card ({i // active c i} ⊕ ({i // ¬ active c i} × (U → S))) ≤ _ at hc
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_subtype_compl] at hc
  exact hc

/-- Cardinality budgets; a physical implementation may leave cells unused. -/
def fits (R S U : Type) (K Lmax : ℕ) : Prop :=
  ∃ (E L : Type) (_ : Fintype E) (_ : Fintype L),
    Nonempty (Device R S U E L) ∧ Fintype.card E ≤ K ∧ Fintype.card L ≤ Lmax


/-- Exact width region for all finite row and challenge sets, all finite
nonempty column sets and arbitrary integer budgets (no rounding in the proof). -/
theorem width_region [Fintype R] [Fintype S] [Fintype U]
    [Nonempty U] [Nonempty S] (K Lmax : ℕ) :
    fits R S U K Lmax ↔
    (Fintype.card R ≤ K ∧ Fintype.card R ≤ Lmax) ∨
    ∃ z, z ≤ Fintype.card R ∧ z + Fintype.card S ≤ Lmax ∧
      z + (Fintype.card R - z) * (Fintype.card S ^ Fintype.card U) ≤ K := by
  classical
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨u⟩ := ‹Nonempty U›
  constructor
  · rintro ⟨E, L, iE, iL, ⟨d⟩, hE, hL⟩
    by_cases ha : ∀ i, active d i
    · exact Or.inl ⟨(early_rows d s).trans hE, (late_rows d ha).trans hL⟩
    · obtain ⟨i, hi⟩ := not_forall.mp ha
      exact Or.inr ⟨_, Fintype.card_subtype_le (active d),
        (late_split d u hi).trans hL, (early_split d s).trans hE⟩
  · rintro (⟨hE, hL⟩|⟨z, hz, hL, hE⟩)
    · exact ⟨R, R, inferInstance, inferInstance, ⟨rowOnly R S U⟩, hE, hL⟩
    · obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset R)) (n := z) (by simpa using hz)
      let D : R → Prop := fun i => i ∈ A
      have hc : Fintype.card {i // D i} = z := (Fintype.card_coe A).trans hA
      refine ⟨_, _, inferInstance, inferInstance, ⟨split D S U⟩, ?_, ?_⟩
      · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_subtype_compl, hc]
        exact hE
      · rw [Fintype.card_sum, hc]
        exact hL

theorem cost_antitone {r a b v : ℕ} (hab : a ≤ b) (hbr : b ≤ r) (hv : 0 < v) :
    b + (r - b) * v ≤ a + (r - a) * v := by
  have e : r - a = (r - b) + (b - a) := by omega
  rw [e, Nat.add_mul]
  have h : b - a ≤ (b - a) * v := by
    simpa using Nat.mul_le_mul_left (b - a) (show 1 ≤ v from hv)
  omega

theorem exact_middle [Fintype R] [Fintype S] [Fintype U]
    [Nonempty U] [Nonempty S] (K Lmax : ℕ) (lo : Fintype.card S ≤ Lmax)
    (hi : Lmax < Fintype.card R) :
    fits R S U K Lmax ↔
    Lmax - Fintype.card S +
      (Fintype.card R - (Lmax - Fintype.card S)) * Fintype.card S ^ Fintype.card U ≤ K := by
  rw [width_region]
  constructor
  · rintro (⟨_, h⟩|⟨z, _, hL, hE⟩)
    · omega
    · exact le_trans (cost_antitone (by omega) (by omega)
        (Nat.pow_pos Fintype.card_pos)) hE
  · intro h
    exact Or.inr ⟨_, by omega, by omega, h⟩

theorem one_bit_cliff (U : Type) [Fintype U] [Nonempty U] (K : ℕ) :
    (fits (Fin 3) (Fin 2) U K 2 ↔ 3 * (2 ^ Fintype.card U) ≤ K) ∧
    (fits (Fin 3) (Fin 2) U K 3 ↔ 3 ≤ K) := by
  constructor
  · simpa using (exact_middle (R := Fin 3) (S := Fin 2) (U := U) K 2 (by decide) (by decide))
  · constructor
    · rintro ⟨E,L,iE,iL,⟨d⟩,hE,_⟩
      simpa using (early_rows d 0).trans hE
    · intro h
      exact (width_region K 3).mpr (Or.inl ⟨by simpa, by decide⟩)

end RowColumn

/-! Adaptive reading of a fresh bit; a miss is an explicit erasure.
A stopped decision can be padded by ignoring further replies. -/
section Adaptive
variable {P : Type}
def Tree (P : Type) : ℕ → Type
  | 0 => Bool
  | n+1 => P × (Option Bool → Tree P n)

def run (hit : P → Bool) (b : Bool) : (n : ℕ) → Tree P n → Bool
  | 0, t => t
  | n+1, t => run hit b n (t.2 (if hit t.1 then some b else none))

def erased : (n : ℕ) → Tree P n → (Fin n → P)
  | 0, _ => Fin.elim0
  | n+1, t => Fin.cons t.1 (erased n (t.2 none))

theorem erased_hit (hit : P → Bool) (n : ℕ) (t : Tree P n)
    (h : ∀ b, run hit b n t = b) : ∃ i, hit (erased n t i) = true := by
  induction n with
  | zero =>
    have e := (h false).symm.trans (h true)
    exact Bool.false_ne_true e |>.elim
  | succ n ih =>
    by_cases e : hit t.1 = true
    · exact ⟨0, by simpa [erased]⟩
    · obtain ⟨i, hi⟩ := ih (t.2 none) (fun b => by simpa [run,e] using h b)
      exact ⟨i.succ, by simpa [erased] using hi⟩

def answerConst (p : P) (b : Bool) : (n : ℕ) → Tree P n
  | 0 => b
  | n + 1 => (p, fun _ => answerConst p b n)

theorem const_correct (p : P) (b t : Bool) (hit : P → Bool) (n : ℕ) :
    run hit b n (answerConst p t n) = t := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def scan : (n : ℕ) → (Fin n → P) → Tree P n
  | 0, _ => false
  | n+1, s => (s 0, fun
    | none => scan n (fun i => s i.succ)
    | some b => answerConst (s 0) b n)

theorem scan_correct (hit : P → Bool) (n : ℕ) (s : Fin n → P)
    (h : ∃ i, hit (s i) = true) (b : Bool) : run hit b n (scan n s) = b := by
  induction n with
  | zero =>
    obtain ⟨i, _⟩ := h
    exact Fin.elim0 i
  | succ n ih =>
    by_cases e : hit (s 0) = true
    · simp [run, scan, e, const_correct]
    · obtain ⟨i, hi⟩ := h
      cases i using Fin.cases with
      | zero => exact (e hi).elim
      | succ i =>
        simpa [run, scan, e] using ih (fun j => s j.succ) ⟨i, hi⟩

theorem adapt_list {H R U E L : Type} (tag : H → R) (hit : H → U → P → Bool)
    (n : ℕ) :
    Nonempty (Code tag (fun h u t => ∀ b, run (hit h u) b n t = b) E L) ↔
    Nonempty (Code tag (fun h u (s : Fin n → P) => ∃ i : Fin n, hit h u (s i) = true) E L) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨⟨c.enc, c.answer, c.update, fun l => erased n (c.read l), c.tagged,
      fun h u => erased_hit _ _ _ (c.valid h u)⟩⟩
  · rintro ⟨c⟩
    exact ⟨⟨c.enc, c.answer, c.update, fun l => scan n (c.read l), c.tagged,
      fun h u => scan_correct _ _ _ (c.valid h u)⟩⟩
end Adaptive

section Batch
variable {R S U J E L : Type}

abbrev Batch (R S U J E L : Type) :=
  Code (Prod.fst : R × (U → S) → R)
    (fun h u (p : J → R ⊕ S) => ∃ j, permit h u (p j)) E L

def fitsBatch (R S U J : Type) (K N : ℕ) : Prop :=
  ∃ (E L : Type) (_ : Fintype E) (_ : Fintype L),
    Nonempty (Batch R S U J E L) ∧ Fintype.card E ≤ K ∧ Fintype.card L ≤ N

variable (c : Batch R S U J E L)
def marked (i : R) : Prop := ∃ l : L × J, c.read l.1 l.2 = .inl i

/-- A counting device for the converse, not an executable selector: rows with
no row port are additionally given all hidden witness-slot indices. -/
noncomputable def expand :
    Device R S U ({i // marked c i} ⊕
      ({e // ¬ marked c (c.answer e)} × (U → J))) (L × J) := by
  classical
  refine {
    enc := fun h => if m : marked c h.1 then .inl ⟨h.1,m⟩ else
      .inr (⟨c.enc h, by rw [c.tagged]; exact m⟩, fun u => (c.valid h u).choose)
    answer := fun e => e.elim Subtype.val (fun t => c.answer t.1.val)
    update := fun e u => e.elim (fun i => i.property.choose)
      (fun t => (c.update t.1.val u, t.2 u))
    read := fun l => c.read l.1 l.2
    tagged := ?_
    valid := ?_ }
  · intro h
    by_cases hA : marked c h.1
    · simp [hA]
    · simpa [hA] using c.tagged h
  · intro h u
    by_cases hA : marked c h.1
    · simp only [dite_eq_left hA]
      exact Or.inl hA.choose_spec
    · simp only [dite_eq_right hA]
      exact (c.valid h u).choose_spec

/-- The marked rows cannot occupy fewer early modes than their count. -/
theorem charged_rows [Fintype {i // marked c i}]
    [Fintype {e // marked c (c.answer e)}] (s : S) :
    Fintype.card {i // marked c i} ≤ Fintype.card {e // marked c (c.answer e)} := by
  let f : {i // marked c i} → {e // marked c (c.answer e)} := fun i =>
    ⟨c.enc (i.val, fun _ => s), by rw [c.tagged]; exact i.property⟩
  apply Fintype.card_le_of_injective f
  intro i k h
  exact Subtype.ext ((c.tagged (i.val, fun _ => s)).symm.trans
    ((congrArg (fun e => c.answer e.val) h).trans (c.tagged (k.val, fun _ => s))))

theorem batch_lower [Fintype R] [Fintype S] [Fintype U] [Fintype J] [Fintype E]
    [Fintype {i // marked c i}] (s : S) :
    (Fintype.card R - Fintype.card {i // marked c i}) * Fintype.card S ^ Fintype.card U ≤
    (Fintype.card E - Fintype.card {i // marked c i}) * Fintype.card J ^ Fintype.card U := by
  classical
  have he := early_split (expand c) s
  have eq : Fintype.card {i // active (expand c) i} =
      Fintype.card {i // marked c i} := Fintype.card_congr (Equiv.refl _)
  rw [eq] at he
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_subtype_compl (fun e => marked c (c.answer e))] at he
  have hz := charged_rows c s
  exact le_trans (Nat.le_of_add_le_add_left he)
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hz _))

/-- Fill unused slots with any fixed port; pack each necessary row into its
own slot of one terminal list. -/
noncomputable def packedRows (U : Type) (f : R ↪ (L × J)) (s : S) :
    Batch R S U J R L where
  enc h := h.1
  answer i := i
  update i _ := (f i).1
  read l j := Function.extend f Sum.inl (fun _ => Sum.inr s) (l,j)
  tagged _ := rfl
  valid h _ := ⟨(f h.1).2, Or.inl (f.injective.extend_apply _ _ h.1)⟩

noncomputable def packedSplit {B : Type} (D : R → Prop) [DecidablePred D] (U : Type)
    (f : {i // D i} ↪ (L × J)) (bins : S ≃ B × J) (s : S) :
    Batch R S U J ({i // D i} ⊕ ({i // ¬D i} × (U → B))) (L ⊕ B) where
  enc h := if t : D h.1 then .inl ⟨h.1,t⟩ else
    .inr (⟨h.1,t⟩, fun u => (bins (h.2 u)).1)
  answer e := e.elim Subtype.val (fun t => t.1.val)
  update e u := e.elim (fun i => .inl (f i).1) (fun t => .inr (t.2 u))
  read l j := l.elim
    (fun a => Function.extend f (fun i => Sum.inl i.val) (fun _ => Sum.inr s) (a,j))
    (fun b => .inr (bins.symm (b,j)))
  tagged h := by by_cases t : D h.1 <;> simp [t]
  valid h u := by
    by_cases t : D h.1
    · simp only [dite_eq_left t]
      exact ⟨(f ⟨h.1,t⟩).2, Or.inl
        (f.injective.extend_apply (fun i => Sum.inl i.val) (fun _ => Sum.inr s) ⟨h.1,t⟩)⟩
    · simp only [dite_eq_right t]
      exact ⟨(bins (h.2 u)).2, Or.inr (congrArg Sum.inr (bins.symm_apply_apply (h.2 u)))⟩

/-- Exact two-cut memory/read frontier whenever the number of column ports
is divisible by the hard read cap. -/
theorem batch_region [Fintype R] [Fintype S] [Fintype U] [Fintype J]
    [Nonempty S] [Nonempty U] [Nonempty J] (K N b : ℕ) (hs : Fintype.card S = b * Fintype.card J) :
    fitsBatch R S U J K N ↔
    (Fintype.card R ≤ K ∧ Fintype.card R ≤ N * Fintype.card J) ∨
    ∃ z, z ≤ Fintype.card R ∧ z + Fintype.card S ≤ N * Fintype.card J ∧
      z + (Fintype.card R - z) * b ^ Fintype.card U ≤ K := by
  classical
  have pj : 0 < Fintype.card J := Fintype.card_pos
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨s⟩ := ‹Nonempty S›
  constructor
  · rintro ⟨E,L,iE,iL,⟨d⟩,hE,hL⟩
    have rowE : Fintype.card R ≤ Fintype.card E := by
      apply Fintype.card_le_of_injective (fun i => d.enc (i,fun _ => s))
      intro i j e
      exact (d.tagged (i, fun _ => s)).symm.trans
        ((congrArg d.answer e).trans (d.tagged (j, fun _ => s)))
    have bounds : Fintype.card (L × J) ≤ N * Fintype.card J := by
      rw [Fintype.card_prod]; exact Nat.mul_le_mul_right _ hL
    have eq : Fintype.card {i // active (expand d) i} =
        Fintype.card {i // marked d i} := Fintype.card_congr (Equiv.refl _)
    by_cases h : ∀ i, marked d i
    · exact Or.inl ⟨rowE.trans hE, (late_rows (expand d) h).trans bounds⟩
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have hz := Fintype.card_subtype_le (marked d)
      have hm := late_split (expand d) u (i := i) hi
      rw [eq] at hm
      have hc := batch_lower d s
      rw [hs, Nat.mul_pow, ← Nat.mul_assoc] at hc
      have ho := Nat.le_of_mul_le_mul_right hc (Nat.pow_pos pj)
      exact Or.inr ⟨_, hz, hm.trans bounds, by omega⟩
  · rintro (⟨hE,hL⟩|⟨z,hz,hL,hE⟩)
    · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := R) (β := Fin N × J)
        (by simpa using hL)
      exact ⟨_, _, inferInstance, inferInstance, ⟨packedRows U f s⟩, hE, by simp⟩
    · obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset R)) (n := z) (by simpa using hz)
      let D : R → Prop := fun i => i ∈ A
      have hc : Fintype.card {i // D i} = z := (Fintype.card_coe A).trans hA
      have hb : b ≤ N := Nat.le_of_mul_le_mul_right (by omega) pj
      obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (α := {i // D i}) (β := Fin (N-b) × J) (by
          rw [hc, Fintype.card_prod, Fintype.card_fin, Nat.sub_mul]
          omega)
      let bins : S ≃ Fin b × J := Fintype.equivOfCardEq (by simpa using hs)
      refine ⟨_, _, inferInstance, inferInstance, ⟨packedSplit D U f bins s⟩, ?_, ?_⟩
      · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_subtype_compl, hc, Fintype.card_fin]
        exact hE
      · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        omega

theorem batch_middle [Fintype R] [Fintype S] [Fintype U] [Fintype J]
    [Nonempty S] [Nonempty U] [Nonempty J] (K N b : ℕ)
    (hs : Fintype.card S = b * Fintype.card J)
    (lo : Fintype.card S ≤ N * Fintype.card J) (hi : N * Fintype.card J < Fintype.card R) :
    fitsBatch R S U J K N ↔
    N * Fintype.card J - Fintype.card S +
     (Fintype.card R - (N * Fintype.card J - Fintype.card S)) * b ^ Fintype.card U ≤ K := by
  have hb : 0 < b := by
    by_cases h : b = 0
    · simp [h] at hs
    · omega
  rw [batch_region K N b hs]
  constructor
  · rintro (⟨_,h⟩|⟨z,_,hL,hE⟩)
    · omega
    · exact le_trans (cost_antitone (by omega) (by omega) (Nat.pow_pos hb)) hE
  · intro h
    exact Or.inr ⟨_, by omega, by omega, h⟩

theorem one_more_read (U : Type) [Fintype U] [Nonempty U] (K : ℕ) :
    fitsBatch (Fin 3) (Fin 2) U (Fin 2) K 1 ↔ 3 ≤ K := by
  simpa using batch_middle (R := Fin 3) (S := Fin 2) (U := U) (J := Fin 2)
    K 1 1 (by decide) (by decide) (by decide)
end Batch

/-! Reduction of zero excess risk to support feasibility. The scalar can be
any linearly ordered commutative ring. Kernels need only be nonnegative;
for the probabilistic application they are probability masses. -/
section Bellman
variable {X M Q P O G K I : Type}
variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

theorem weighted_tight [Fintype I] (v c : K) (w f g : I → K)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, 0 < w i → f i ≤ g i)
    (hv : v ≤ c + ∑ i, w i * f i) :
    v ≤ c + ∑ i, w i * g i ∧
    (c + ∑ i, w i * g i = v ↔
      c + ∑ i, w i * f i = v ∧ ∀ i, 0 < w i → f i = g i) := by
  have m : ∀ i ∈ Finset.univ, w i * f i ≤ w i * g i := by
    intro i _
    rcases lt_or_eq_of_le (hw i) with hi|hi
    · exact mul_le_mul_of_nonneg_left (h i hi) (hw i)
    · simp [← hi]
  have lb := add_le_add_right (Finset.sum_le_sum m) c
  refine ⟨le_trans hv lb, ?_⟩
  constructor
  · intro hg
    have hf := le_antisymm (by rw [← hg]; exact lb) hv
    have eq := (add_right_inj c).mp (hf.trans hg.symm)
    have point := (Finset.sum_eq_sum_iff_of_le m).mp eq
    exact ⟨hf, fun i hi => mul_left_cancel₀ (ne_of_gt hi) (point i (Finset.mem_univ i))⟩
  · rintro ⟨hf, hi⟩
    rw [← hf, add_right_inj]
    symm
    apply (Finset.sum_eq_sum_iff_of_le m).mpr
    intro i _
    rcases lt_or_eq_of_le (hw i) with e|e
    · rw [hi i e]
    · simp [← e]

variable [Fintype O] [Fintype X]

structure Benchmark (X M Q P O G K : Type) [Fintype O] [Fintype X]
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] where
  ask : ℕ → X → Q
  valid : ℕ → X → M → G → P → Prop
  price : ℕ → X → M → G → P → K
  weight : ℕ → X → M → G → P → O × X → K
  update : ℕ → M → Q → G → P → O → M
  value : ℕ → X → K
  nonneg : ∀ n x m g p z, 0 ≤ weight n x m g p z
  lower : ∀ n x m g p, valid n x m g p → value (n+1) x ≤
    price n x m g p + ∑ z : O × X, weight n x m g p z * value n z.2

variable (b : Benchmark X M Q P O G K)
def strictArena (tight : Bool) : Arena X M Q P O G where
  offered n x q := q = b.ask n x
  safe n x m _ g p := b.valid n x m g p ∧ (tight = true →
    b.price n x m g p + ∑ z : O × X, b.weight n x m g p z * b.value n z.2 = b.value (n+1) x)
  edge n x m _ g p o y := 0 < b.weight n x m g p (o,y)
  write := b.update
  finish _ _ := True

def cost : (n : ℕ) → Plan M Q P G n → M → X → K
  | 0, _, _, x => b.value 0 x
  | n+1, π, m, x =>
    let q := b.ask n x
    let p := π.2.1 m q
    b.price n x m π.1 p + ∑ z : O × X, b.weight n x m π.1 p z *
      cost n π.2.2 (b.update n m q π.1 p z.1) z.2

theorem step (tight : Bool) (n : ℕ) (π : Plan M Q P G (n+1)) (m : M) (x : X) :
    win (strictArena b tight) (n+1) π m x ↔
    let q := b.ask n x
    let p := π.2.1 m q
    b.valid n x m π.1 p ∧
    (tight = true → b.price n x m π.1 p +
      ∑ z : O × X, b.weight n x m π.1 p z * b.value n z.2 = b.value (n+1) x) ∧
    ∀ z : O × X, 0 < b.weight n x m π.1 p z →
      win (strictArena b tight) n π.2.2 (b.update n m q π.1 p z.1) z.2 := by
  constructor
  · intro h
    have e := h (b.ask n x) rfl
    exact ⟨e.1.1, e.1.2, fun z => e.2 z.1 z.2⟩
  · intro h q he
    change q = b.ask n x at he
    subst q
    exact ⟨⟨h.1,h.2.1⟩, fun o y => h.2.2 (o,y)⟩

theorem refines (n : ℕ) (π : Plan M Q P G n) (m : M) (x : X) :
    win (strictArena b true) n π m x → win (strictArena b false) n π m x := by
  induction n generalizing m x with
  | zero => exact fun _ => True.intro
  | succ n ih =>
    rw [step,step]
    exact fun h => ⟨h.1, by simp, fun z hw => ih _ _ _ (h.2.2 z hw)⟩

theorem bellman (n : ℕ) (π : Plan M Q P G n) (m : M) (x : X)
    (h : win (strictArena b false) n π m x) :
    b.value n x ≤ cost b n π m x ∧
    (cost b n π m x = b.value n x ↔ win (strictArena b true) n π m x) := by
  induction n generalizing m x with
  | zero =>
    exact ⟨le_rfl, ⟨fun _ => True.intro, fun _ => rfl⟩⟩
  | succ n ih =>
    let q := b.ask n x
    let p := π.2.1 m q
    let j := fun z : O × X => cost b n π.2.2 (b.update n m q π.1 p z.1) z.2
    have hx := (step b false n π m x).mp h
    have hnxt := fun z hw => ih _ _ _ (hx.2.2 z hw)
    have aux := weighted_tight (b.value (n+1) x) (b.price n x m π.1 p)
      (b.weight n x m π.1 p) (fun z => b.value n z.2) j
      (b.nonneg n x m π.1 p) (fun z hw => (hnxt z hw).1)
      (b.lower n x m π.1 p hx.1)
    refine ⟨aux.1, aux.2.trans ?_⟩
    rw [step]
    constructor
    · rintro ⟨he,hh⟩
      exact ⟨hx.1, fun _ => he, fun z hw => (hnxt z hw).2.mp (hh z hw).symm⟩
    · intro he
      exact ⟨he.2.1 rfl, fun z hw => ((hnxt z hw).2.mpr (he.2.2 z hw)).symm⟩

theorem simultaneous (n : ℕ) (S : M → X → Prop) :
    viable (strictArena b true) n S ↔
    ∃ π : Plan M Q P G n, ∀ m x, S m x →
      win (strictArena b false) n π m x ∧ cost b n π m x = b.value n x := by
  rw [realization]
  constructor
  · rintro ⟨π, h⟩
    refine ⟨π, ?_⟩
    intro m x hs
    have hw := refines b n π m x (h m x hs)
    exact ⟨hw,(bellman b n π m x hw).2.mpr (h m x hs)⟩
  · rintro ⟨π, h⟩
    exact ⟨π, fun m x hs => (bellman b n π m x (h m x hs).1).2.mp (h m x hs).2⟩

/-- Each model has its own full-history comparator. The implementation
(including the encoder) is common, and only positive initial masses constrain it. -/
theorem zero_excess {D : Type} [Fintype I] (n : ℕ) (w : D → I × X → K)
    (hw : ∀ d z, 0 ≤ w d z) :
    (∃ S, viable (strictArena b true) n S ∧
      ∀ i, ∃ m, ∀ x, (∃ d, 0 < w d (i,x)) → S m x) ↔
    ∃ (e : I → M) (π : Plan M Q P G n),
      (∀ d (z : I × X), 0 < w d z → win (strictArena b false) n π (e z.1) z.2) ∧
      (∀ d, ∑ z : I × X, w d z * cost b n π (e z.1) z.2 =
            ∑ z : I × X, w d z * b.value n z.2) := by
  rw [start_iff]
  constructor
  · rintro ⟨e,π,h⟩
    have hvalid := fun d (z : I × X) (hz : 0 < w d z) =>
      refines b n π (e z.1) z.2 (h z.1 z.2 ⟨d,hz⟩)
    refine ⟨e,π,hvalid,?_⟩
    intro d
    apply Finset.sum_congr rfl
    intro z _
    rcases lt_or_eq_of_le (hw d z) with hz|hz
    · rw [(bellman b n π _ _ (hvalid d z hz)).2.mpr (h z.1 z.2 ⟨d,hz⟩)]
    · simp [← hz]
  · rintro ⟨e,π,hvalid,h⟩
    refine ⟨e,π,?_⟩
    rintro i x ⟨d,hx⟩
    have point := weighted_tight (∑ z : I × X, w d z * b.value n z.2) 0 (w d)
      (fun z => b.value n z.2) (fun z => cost b n π (e z.1) z.2) (hw d)
      (fun z hz => (bellman b n π _ _ (hvalid d z hz)).1) (by simp)
    have hpt := (point.2.mp (by simpa using h d)).2 (i,x) hx
    exact (bellman b n π (e i) x (hvalid d (i,x) hx)).2.mp hpt.symm
end Bellman

section ForcedIO
variable {X Q R M : Type}
def Signature (Q R : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => Q → R × Signature Q R n
variable (reply : ℕ → X → Q → R) (next : ℕ → X → Q → X)
def sig : (n : ℕ) → X → Signature Q R n
  | 0, _ => ()
  | n+1, x => fun q => (reply n x q, sig n (next n x q))

/-- Deterministic encoder at each layer, free row tables, all states obligated. -/
def fixed (T : ℕ) (M : Type) : Prop :=
  ∃ (e : ℕ → X → M) (out : ℕ → M → Q → R) (put : ℕ → M → Q → M),
    ∀ n, n < T → ∀ x q, out n (e (n+1) x) q = reply n x q ∧
       put n (e (n+1) x) q = e n (next n x q)

theorem forced_quotient [Nonempty X] [Nonempty M] (T : ℕ) :
    fixed reply next T M ↔
      ∀ n, n ≤ T → Nonempty (Set.range (sig reply next n) ↪ M) := by
  classical
  constructor
  · rintro ⟨e,out,put,h⟩
    have refine : ∀ n, n ≤ T → ∀ x y, e n x = e n y →
        sig reply next n x = sig reply next n y := by
      intro n
      induction n with
      | zero => exact fun _ _ _ _ => rfl
      | succ n ih =>
        intro hn x y hxy
        funext q
        have ha := h n hn x q
        have hb := h n hn y q
        rw [hxy] at ha
        exact Prod.ext (ha.1.symm.trans hb.1)
          (ih (by omega) _ _ (ha.2.symm.trans hb.2))
    intro n hn
    let repr := fun v : Set.range (sig reply next n) => v.property.choose
    refine ⟨⟨fun v => e n (repr v), ?_⟩⟩
    intro a b he
    exact Subtype.ext (a.property.choose_spec.symm.trans
      ((refine n hn (repr a) (repr b) he).trans b.property.choose_spec))
  · intro h
    let e : ℕ → X → M := fun n x => if hn : n ≤ T then
      (h n hn).some (Set.rangeFactorization (sig reply next n) x)
      else Classical.arbitrary M
    have he : ∀ n, n ≤ T → ∀ x y, e n x = e n y ↔
        sig reply next n x = sig reply next n y := by
      intro n hn x y
      simp only [e, dite_eq_left hn, EmbeddingLike.apply_eq_iff_eq]
      exact ⟨fun hxy => congrArg Subtype.val hxy, fun hxy => Subtype.ext hxy⟩
    let repr := fun n m => Function.invFun (e (n+1)) m
    refine ⟨e, fun n m q => reply n (repr n m) q,
      fun n m q => e n (next n (repr n m) q), ?_⟩
    intro n hn x q
    have eq := congrFun ((he (n+1) hn (repr n (e (n+1) x)) x).mp
      Function.apply_invFun_apply) q
    exact ⟨congrArg Prod.fst eq, (he n (by omega) _ _).mpr (congrArg Prod.snd eq)⟩
end ForcedIO

#print axioms realization
#print axioms down
#print axioms start_iff
#print axioms compact
#print axioms compact_width
#print axioms rectangles
#print axioms rowOnly
#print axioms split
#print axioms forced
#print axioms late_rows
#print axioms early_rows
#print axioms late_split
#print axioms early_split
#print axioms width_region
#print axioms cost_antitone
#print axioms exact_middle
#print axioms one_bit_cliff
#print axioms erased_hit
#print axioms const_correct
#print axioms scan_correct
#print axioms adapt_list
#print axioms expand
#print axioms charged_rows
#print axioms batch_lower
#print axioms packedRows
#print axioms packedSplit
#print axioms batch_region
#print axioms batch_middle
#print axioms one_more_read
#print axioms weighted_tight
#print axioms step
#print axioms refines
#print axioms bellman
#print axioms simultaneous
#print axioms zero_excess
#print axioms forced_quotient
end Causal
