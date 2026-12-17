import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Finset

noncomputable section
namespace Active

/-- Words and feedback trees indexed by their length. -/
abbrev Word (A : Type) : ℕ → Type := Nat.rec Unit (fun _ X => A × X)
abbrev Tree (A B : Type) : ℕ → Type := Nat.rec Unit (fun _ X => A × (B → X))

def route {A B : Type} : (n : ℕ) → Tree A B n → Word B n → Word A n
  | 0, _, _ => ()
  | n+1, t, b => (t.1, route n (t.2 b.1) b.2)

def Fits {A : Type} [Fintype A] (b : ℕ) :
    (n : ℕ) → ℕ → (Word A n → Prop) → Prop
  | 0, k, S => S () → 0 < k
  | n+1, k, S => ∃ m : A → ℕ,
      (∑ a, m a) = k ∧ ∀ a, Fits b n (m a * b) (fun w => S (a,w))

def Covered {A B : Type} (n : ℕ) {K : Type} (f : K → Tree A B n)
    (S : Word A n → Prop) : Prop :=
  ∀ w, S w → ∃ i b, route n (f i) b = w

theorem coverage_iff {A B : Type} [Fintype A] [Fintype B]
    (n : ℕ) (K : Type) [Fintype K] (S : Word A n → Prop) :
    (∃ f : K → Tree A B n, Covered n f S) ↔
    Fits (Fintype.card B) n (Fintype.card K) S := by
  classical
  induction n generalizing K with
  | zero =>
    constructor
    · rintro ⟨f,h⟩
      rw [Fits]
      intro hs
      obtain ⟨i,_,_⟩ := h () hs
      exact Fintype.card_pos_iff.mpr ⟨i⟩
    · intro h
      rw [Fits] at h
      refine ⟨fun _ => (), ?_⟩
      rintro ⟨⟩ hs
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (h hs)
      exact ⟨i,(),rfl⟩
  | succ n ih =>
    rw [Fits]
    constructor
    · rintro ⟨f, hf⟩
      let root (i : K) : A := (f i).1
      let I (a : A) := {i : K // root i = a}
      refine ⟨fun a => Fintype.card (I a), ?_, ?_⟩
      · simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv root)
      · intro a
        rw [← Fintype.card_prod, ← ih (I a × B)]
        refine ⟨fun j => (f j.1.1).2 j.2, ?_⟩
        intro w hw
        obtain ⟨i, ⟨b,v⟩, he⟩ := hf (a,w) hw
        have he' : ((f i).1, route n ((f i).2 b) v) = (a,w) := he
        exact ⟨(⟨i, (Prod.mk.inj he').1⟩, b), v, (Prod.mk.inj he').2⟩
    · rintro ⟨m, hm, h⟩
      have h' (a : A) : ∃ g : (Fin (m a) × B) → Tree A B n,
          Covered n g (fun w => S (a,w)) := by
        apply (ih (Fin (m a) × B) _).mpr
        simpa only [Fintype.card_prod, Fintype.card_fin] using h a
      choose g hg using h'
      let e : K ≃ (Σ a : A, Fin (m a)) := Fintype.equivOfCardEq (by
        simpa only [Fintype.card_sigma, Fintype.card_fin] using hm.symm)
      let family (u : Σ a : A, Fin (m a)) : Tree A B (n+1) := (u.1, fun b => g u.1 (u.2,b))
      refine ⟨fun i => family (e i), ?_⟩
      rintro ⟨a,w⟩ hw
      obtain ⟨⟨j,b⟩,v,hv⟩ := hg a w hw
      refine ⟨e.symm ⟨a,j⟩, (b,v), ?_⟩
      change route _ (family (e (e.symm ⟨a,j⟩))) (b,v) = (a,w)
      rw [e.apply_symm_apply]
      exact congrArg (fun x => (a,x)) hv


section Allocation
open scoped Classical
variable {A : Type} [Fintype A] [Nonempty A]

/-- A k-way split uses k copies in total. -/
abbrev Split (A : Type) [Fintype A] (k : ℕ) :=
  { m : A → Fin (k+1) // (∑ a, (m a).val) = k }

def splitOf {k : ℕ} (m : A → ℕ) (hm : (∑ a, m a) = k) : Split A k :=
  ⟨fun a => ⟨m a, Nat.lt_succ_of_le (hm ▸ single_le_sum (f := m)
    (fun _ _ => Nat.zero_le _) (mem_univ a))⟩, hm⟩

theorem has_split (A : Type) [Fintype A] [Nonempty A] (k : ℕ) : Nonempty (Split A k) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  exact ⟨splitOf (fun x => if x = a then k else 0) (by simp)⟩

def peak {I : Type} [Fintype I] (h : Nonempty I) (f : I → ℝ) : ℝ :=
  univ.sup' (univ_nonempty_iff.mpr h) f

theorem peak_spec {I : Type} [Fintype I] (h : Nonempty I) (f : I → ℝ) :
    (∀ i, f i ≤ peak h f) ∧ ∃ i, f i = peak h f := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (univ_nonempty_iff.mpr h) f
  exact ⟨fun j => le_sup' f (mem_univ j), i, hi.symm⟩

/-- The untruncated weighted prefix capacity. -/
def cap (b : ℕ) : (n : ℕ) → ℕ → (Word A n → ℝ) → ℝ
  | 0, k, d => if 0 < k then d () else 0
  | n+1, k, d => peak (has_split A k) (fun m =>
      ∑ a, cap b n ((m.val a).val * b) (fun w => d (a,w)))

omit [Nonempty A] in
def weight : (n : ℕ) → (Word A n → ℝ) → (Word A n → Prop) → ℝ
  | 0, d, S => if S () then d () else 0
  | n+1, d, S => ∑ a, weight n (fun w => d (a,w)) (fun w => S (a,w))

theorem cap_iff (b n k : ℕ) (d : Word A n → ℝ) (hd : ∀ w, 0 ≤ d w) :
    (∀ S, Fits b n k S → weight n d S ≤ cap b n k d) ∧
    ∃ S, Fits b n k S ∧ weight n d S = cap b n k d := by
  induction n generalizing k with
  | zero =>
    constructor
    · intro S hS
      rw [Fits] at hS
      rw [weight,cap]
      by_cases h : S ()
      · simp [h,hS h]
      · rw [ite_eq_right h]
        split
        · exact hd ()
        · exact le_rfl
    · refine ⟨fun _ => 0 < k, ?_, ?_⟩
      · rw [Fits]; exact id
      · simp [weight,cap]
  | succ n ih =>
    let score (m : Split A k) := ∑ a, cap b n ((m.val a).val*b) (fun w => d (a,w))
    obtain ⟨bound, winner, hw⟩ := peak_spec (has_split A k) score
    rw [cap]
    constructor
    · intro S hS
      rw [Fits] at hS
      obtain ⟨m,hm,h⟩ := hS
      rw [weight]
      apply le_trans _ (bound (splitOf m hm))
      exact sum_le_sum (fun a _ => (ih (m a*b) (fun w => d (a,w))
        (fun w => hd (a,w))).1 _ (h a))
    · have step (a : A) := (ih ((winner.val a).val*b)
        (fun w => d (a,w)) (fun w => hd (a,w))).2
      choose S hS hs using step
      refine ⟨fun w => S w.1 w.2, ?_, ?_⟩
      · rw [Fits]
        exact ⟨fun a => (winner.val a).val,winner.property,hS⟩
      · rw [weight]
        exact Eq.trans (sum_congr rfl (fun a _ => hs a)) hw

end Allocation


section Transfer
open scoped Classical
variable {A B Z W : Type}

@[instance_reducible] def wordFin (A : Type) [Fintype A] : (n : ℕ) → Fintype (Word A n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    let _instW := wordFin A n
    inferInstanceAs (Fintype (A × Word A n))

theorem weight_sum [Fintype A] (n : ℕ) (d : Word A n → ℝ)
    (S : Word A n → Prop) :
    weight n d S = @Finset.sum _ _ _ (@univ (Word A n) (wordFin A n))
      (fun w => if S w then d w else 0) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    let _instW := wordFin A n
    rw [weight,wordFin]
    change _ = ∑ w : A × Word A n, if S w then d w else 0
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl (fun a _ => ih (fun w => d (a,w)) (fun w => S (a,w)))

/-- Positive variation. For probability rows this equals half their L1 distance. -/
def tv [Fintype Z] (p q : Z → ℝ) := ∑ z, max (p z - q z) 0

theorem feedback_bound [Fintype Z] [Fintype W] (p q : W → Z → ℝ)
    (r : Z → W) (l : Z → ℝ) (hl : ∀ z, 0 ≤ l z ∧ l z ≤ 1)
    (d : W → ℝ) (hd : ∀ w, tv (p w) (q w) ≤ d w)
    (S : W → Prop) (hs : ∀ z, S (r z)) :
    (∑ z, p (r z) z * l z) - (∑ z, q (r z) z * l z) ≤
      ∑ w, if S w then d w else 0 := by
  rw [← sum_sub_distrib, ← sum_fiberwise univ r (fun z => p (r z) z * l z - q (r z) z * l z)]
  apply sum_le_sum
  intro w _
  by_cases hw : S w
  · rw [ite_eq_left hw]
    apply le_trans _ (hd w)
    unfold tv
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun z => r z = w) univ)
      (fun _ _ _ => le_max_right _ _))
    refine sum_le_sum (fun z hz => ?_)
    rw [(mem_filter.mp hz).2, ← sub_mul]
    obtain ⟨hl0, hl1⟩ := hl z
    rcases le_total (p w z - q w z) 0 with h|h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h hl0) (le_max_right _ _)
    · exact le_trans (mul_le_of_le_one_right h hl1) (le_max_left _ _)
  · rw [ite_eq_right hw]
    have he : univ.filter (fun z => r z = w) = ∅ := by
      ext z
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro h
      exact hw (h ▸ hs z)
    rw [he,sum_empty]

theorem adaptive_bound [Fintype A] [Nonempty A] [Fintype B] [Fintype Z]
    (n : ℕ) (p q : Word A n → Z → ℝ)
    (t : Tree A B n) (obs : Z → Word B n) (l : Z → ℝ)
    (hl : ∀ z, 0 ≤ l z ∧ l z ≤ 1)
    (d : Word A n → ℝ) (hd : ∀ w, tv (p w) (q w) ≤ d w) :
    (∑ z, p (route n t (obs z)) z * l z) -
      (∑ z, q (route n t (obs z)) z * l z) ≤ cap (Fintype.card B) n 1 d := by
  let S (w : Word A n) := ∃ b, route n t b = w
  let _instW := wordFin A n
  have hs : Fits (Fintype.card B) n 1 S := by
    have h : ∃ f : Unit → Tree A B n, Covered n f S := by
      refine ⟨fun _ => t, ?_⟩
      rintro w ⟨b,hb⟩
      exact ⟨(),b,hb⟩
    simpa only [Fintype.card_unit] using (coverage_iff n Unit S (B := B)).mp h
  have hd0 (w) : 0 ≤ d w := le_trans (sum_nonneg (fun _ _ => le_max_right _ _)) (hd w)
  apply le_trans _ ((cap_iff _ _ _ d hd0).1 _ hs)
  rw [weight_sum]
  exact feedback_bound p q (fun z => route n t (obs z)) l hl d hd S
    (fun z => ⟨obs z,rfl⟩)

theorem selected_words [Fintype A] [Nonempty A] (B : Type) [Fintype B]
    (n : ℕ) (d : Word A n → ℝ) (hd : ∀ w, 0 ≤ d w) :
    ∃ (t : Tree A B n) (S : Word A n → Prop),
      (∀ w, S w → ∃ b, route n t b = w) ∧
      weight n d S = cap (Fintype.card B) n 1 d := by
  obtain ⟨S,hS,h⟩ := (cap_iff (Fintype.card B) n 1 d hd).2
  have hS' : Fits (Fintype.card B) n (Fintype.card Unit) S := by
    simpa only [Fintype.card_unit] using hS
  obtain ⟨f,hf⟩ := (coverage_iff n Unit S (B := B)).mpr hS'
  refine ⟨f (),S,?_,h⟩
  intro w hw
  obtain ⟨⟨⟩,b,hb⟩ := hf w hw
  exact ⟨b,hb⟩

end Transfer

end Active

#print axioms Active.coverage_iff
#print axioms Active.has_split
#print axioms Active.peak_spec
#print axioms Active.cap_iff
#print axioms Active.weight_sum
#print axioms Active.feedback_bound
#print axioms Active.adaptive_bound
#print axioms Active.selected_words
