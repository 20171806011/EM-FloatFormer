import PeriodicRotation

/-! Physical widths count only reachable names. The auxiliary finite-carrier
definition used in Period.lean agrees exactly with the stated charges. -/
noncomputable section
namespace PhaseCost
open Finset
variable {A B M : Type} {test : (ℕ → A) → B → Prop} {T p W : ℕ}

def UnionCap (test : (ℕ → A) → B → Prop) (T p W : ℕ) : Prop :=
  ∃ (M : Type) (m : Machine A B M) (V : Finset M),
    V.card ≤ W ∧ (∀ x t, t ≤ T → run m p x t ∈ V) ∧
    ∀ x, test x (m.out (run m p x T))

def PhaseCap (test : (ℕ → A) → B → Prop) (T p W : ℕ) : Prop :=
  ∃ (M : Type) (m : Machine A B M) (V : ℕ → Finset M),
    (∀ r, (V r).card ≤ W) ∧ (∀ x t, t ≤ T → run m p x t ∈ V (t%p)) ∧
    ∀ x, test x (m.out (run m p x T))

def PeakCap (test : (ℕ → A) → B → Prop) (T W : ℕ) : Prop :=
  ∃ (M : Type) (m : Machine A B M) (V : ℕ → Finset M),
    (∀ t, (V t).card ≤ W) ∧ (∀ x t, t ≤ T → run m 0 x t ∈ V t) ∧
    ∀ x, test x (m.out (run m 0 x T))

theorem finite_union (h : Fits test T p W) : UnionCap test T p W := by
  obtain ⟨M, hM, card, m, ok⟩ := h
  let _ : Fintype M := hM
  exact ⟨M, m, univ, by rwa [card_univ], fun _ _ _ => mem_univ _, ok⟩

theorem phase_layers (h : UnionCap test T p W) : PhaseCap test T p W := by
  obtain ⟨M, m, V, card, reach, ok⟩ := h
  exact ⟨M, m, fun _ => V, fun _ => card, reach, ok⟩

/-- On reachable phase/name pairs only, an arbitrary list of finite name
sets admits lossless encoding into one common carrier. -/
theorem name_codes (V : ℕ → Finset M) (size : ∀ i, (V i).card ≤ W)
    (m₀ : M) (positive : 0 < W) :
    ∃ (code : ℕ → M → Fin W) (decode : ℕ → Fin W → M),
      ∀ i m, m ∈ V i → decode i (code i m) = m := by
  classical
  have choose (i) : Nonempty (↥(V i) ↪ Fin W) :=
    Function.Embedding.nonempty_of_card_le (by simpa using size i)
  let e := fun i => Classical.choice (choose i)
  let code := fun i m => if h : m ∈ V i then e i ⟨m,h⟩ else (⟨0,positive⟩ : Fin W)
  let dec := fun i z => if h : ∃ y, e i y = z then (Classical.choose h).val else m₀
  refine ⟨code, dec, ?_⟩
  intro i m h
  have yes : ∃ y, e i y = e i ⟨m,h⟩ := ⟨_,rfl⟩
  simp only [dec, code, dite_eq_left h, dite_eq_left yes]
  exact congrArg Subtype.val ((e i).injective (Classical.choose_spec yes))

def before (p r : ℕ) := if p = 0 then r-1 else previous p r

theorem before_tag (p t : ℕ) : before p ((t+1)%p) = t%p := by
  unfold before
  by_cases h : p = 0
  · simp [h]
  · rw [ite_eq_right h, previous_phase (Nat.pos_of_ne_zero h)]

theorem compact_names (sample : A) (h : PhaseCap test T p W) : Fits test T p W := by
  obtain ⟨M, m, V, size, valid, ok⟩ := h
  have positive : 0 < W := (Finset.card_pos.mpr
    ⟨_,valid (fun _ => sample) 0 (Nat.zero_le T)⟩).trans_le (size _)
  obtain ⟨code, dec, undo⟩ := name_codes V size m.start positive
  let n : Machine A B (Fin W) :=
    ⟨code 0 m.start,
     fun r z a => code r (m.write r (dec (before p r) z) a),
     fun z => m.out (dec (T%p) z)⟩
  refine ⟨Fin W, inferInstance, (Fintype.card_fin W).le, n, ?_⟩
  intro x
  have sim (t) (ht : t ≤ T) : run n p x t = code (t%p) (run m p x t) := by
    induction t with
    | zero => simp [n, run]
    | succ t ih =>
      rw [run, ih (by omega)]
      dsimp only [n]
      rw [before_tag, undo _ _ (valid x t (by omega))]
      rfl
  rw [sim T le_rfl]
  dsimp only [n]
  rw [undo _ _ (valid x T le_rfl)]
  exact ok x

theorem union_iff (sample : A) : UnionCap test T p W ↔ Fits test T p W :=
  ⟨fun h => compact_names sample (phase_layers h), finite_union⟩

theorem phase_iff (sample : A) : PhaseCap test T p W ↔ UnionCap test T p W :=
  ⟨fun h => finite_union (compact_names sample h), phase_layers⟩

theorem peak_iff (sample : A) : PeakCap test T W ↔ Fits test T 0 W := by
  have h : PeakCap test T W ↔ PhaseCap test T 0 W := by
    simp only [PeakCap, PhaseCap, Nat.mod_zero]
  rw [h, phase_iff sample, union_iff sample]

namespace Rotation

theorem physical_optimum (hT : 0 < T) (p : ℕ) :
    UnionCap (experiment T) T p (width T p) ∧
    ∀ W, UnionCap (experiment T) T p W → width T p ≤ W := by
  have o := is_optimal hT p
  exact ⟨finite_union o.1, fun W h => o.2 W ((union_iff zero).mp h)⟩

theorem public_optimum (hT : 0 < T) :
    PeakCap (experiment T) T (width T 0) ∧
    ∀ W, PeakCap (experiment T) T W → width T 0 ≤ W := by
  have o := is_optimal hT 0
  exact ⟨(peak_iff zero).mpr o.1, fun W h => o.2 W ((peak_iff zero).mp h)⟩

theorem charged_lower {q : ℕ} (record : Angles.Record q θ)
    (h : UnionCap (experiment (2*q)) (2*q) 1 W) : (2*q)^5 < 2^96*W := by
  apply physical_lower record
  simpa [experiment, noise] using (union_iff zero).mp h

#print axioms physical_optimum
#print axioms public_optimum
#print axioms charged_lower
end Rotation

#print axioms finite_union
#print axioms phase_layers
#print axioms name_codes
#print axioms before_tag
#print axioms compact_names
#print axioms union_iff
#print axioms phase_iff
#print axioms peak_iff
end PhaseCost
