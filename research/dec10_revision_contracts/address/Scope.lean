import Std

namespace LocalRevision

/-- A known old record, a proposed replacement vector, and an authorized scope.
    Their values and query are fixed across possible scope worlds. -/
def updated {I V : Type} (old new : I → V) (s : I → Bool) (i : I) : V :=
  if s i then new i else old i

/-- Output equality does not need scope equality on idempotent coordinates. -/
theorem update_eq_iff {I V : Type} (old new : I → V) (s t : I → Bool) :
    updated old new s = updated old new t ↔
      ∀ i, old i ≠ new i → s i = t i := by
  constructor
  · intro h i hi
    have hv := congrFun h i
    cases hs : s i <;> cases ht : t i <;> simp_all [updated]
  · intro h
    funext i
    by_cases he : old i = new i
    · cases hs : s i <;> cases ht : t i <;> simp [updated,hs,ht,he]
    · simp [updated, h i he]

/-- A decoder for a fixed given evidence encoder exists precisely if the same
    evidence never combines distinct effective scopes. -/
theorem exact_decoder_iff {I V W M : Type} (old new : I → V) (scope : W → I → Bool)
    (enc : W → M) :
    (∃ dec : M → I → V, ∀ w, dec (enc w) = updated old new (scope w)) ↔
      ∀ w w', enc w = enc w' → ∀ i, old i ≠ new i → scope w i = scope w' i := by
  classical
  constructor
  · rintro ⟨dec,hdec⟩ w w' hw
    apply (update_eq_iff old new _ _).mp
    rw [←hdec w, ←hdec w', hw]
  · intro h
    let dec (m : M) := if hc : ∃ w, enc w = m then updated old new (scope (Classical.choose hc)) else old
    refine ⟨dec, ?_⟩
    intro w
    have existsW : ∃ z, enc z = enc w := ⟨w,rfl⟩
    simp only [dec, dif_pos existsW]
    exact (update_eq_iff old new _ _).mpr (h _ _ (Classical.choose_spec existsW))

def Safe {I : Type} (patch scope : I → Bool) := ∀ i, patch i = true → scope i = true

/-- Arbitrary guaranteed partial completion contracts are exactly covers by
    safe quota-reaching patches. Assumes an omniscient supplier of the hint.
    "quota" can, e.g., require at least t distinct edits. -/
theorem safe_partial_iff_cover {I W M : Type} (scope : W → I → Bool)
    (quota : (I → Bool) → Prop) :
    (∃ (enc : W → M) (dec : M → I → Bool),
      ∀ w, quota (dec (enc w)) ∧ Safe (dec (enc w)) (scope w)) ↔
    (∃ patches : M → I → Bool,
      ∀ w, ∃ m, quota (patches m) ∧ Safe (patches m) (scope w)) := by
  constructor
  · rintro ⟨enc,dec,h⟩
    exact ⟨dec, fun w => ⟨enc w, h w⟩⟩
  · rintro ⟨p,h⟩
    exact ⟨fun w => Classical.choose (h w), p, fun w => Classical.choose_spec (h w)⟩

/-- Every k-subset of the universe contains at least one marked address.
    The universe is represented by a list; take it duplicate-free for distinct
    physical addresses. Sublists then enumerate all distinct k-sets. -/
def HitsEvery {I : Type} (univ : List I) (marked : I → Bool) (k : Nat) : Prop :=
  ∀ (s : List I), s.Sublist univ → s.length = k → ∃ i ∈ s, marked i = true

theorem hits_iff_complement {I : Type} (u : List I) (p : I → Bool) (k : Nat) :
    HitsEvery u p k ↔ (u.filter (fun i => !(p i))).length < k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hlen : k ≤ (u.filter (fun i => !(p i))).length := by omega
    let v := u.filter (fun i => !(p i))
    have hs : (v.take k).Sublist u := (List.take_sublist k v).trans List.filter_sublist
    obtain ⟨i, hi, hp⟩ := h (v.take k) hs (List.length_take_of_le hlen)
    have hf := (List.take_sublist k v).subset hi
    have := (List.mem_filter.mp hf).2
    simp [hp] at this
  · intro h s hs hlen
    apply Classical.byContradiction
    intro hn
    have hf : s.filter (fun i => !(p i)) = s := by
      apply List.filter_eq_self.mpr
      intro i hi
      cases hh : p i with
      | true => exact False.elim (hn ⟨i,hi,hh⟩)
      | false => simp
    have hle := (hs.filter (fun i => !(p i))).length_le
    rw [hf,hlen] at hle
    omega

theorem marked_count_iff {I : Type} (u : List I) (p : I → Bool) (k : Nat) :
    HitsEvery u p k ↔ u.length < (u.filter p).length + k := by
  rw [hits_iff_complement]
  have hs := List.length_eq_countP_add_countP p (l := u)
  simp only [List.countP_eq_length_filter] at hs
  have hf : u.filter (fun i => decide (¬ p i = true)) = u.filter (fun i => !(p i)) := by
    congr 1; funext i; cases p i <;> decide
  rw [hf] at hs
  omega

#print axioms update_eq_iff
#print axioms exact_decoder_iff
#print axioms safe_partial_iff_cover
#print axioms hits_iff_complement
#print axioms marked_count_iff

end LocalRevision
