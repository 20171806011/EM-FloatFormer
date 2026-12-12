import Windows
namespace Sealed
open Finset
noncomputable section
variable {m : ℕ} {I : Type} [DecidableEq I]

def toggle (i : I) (g : I → Bool) : I → Bool :=
  fun j => if j=i then !(g j) else g j

theorem toggle_twice (i : I) : Function.Involutive (toggle i) := by
  intro g;ext j
  by_cases e : j=i <;> simp [toggle,e]

theorem double_twice (i j : I) :
    Function.Involutive (fun g => toggle i (toggle j g)) := by
  intro g;ext a
  simp only [toggle];split_ifs <;> simp

theorem toggle_list (z : Seed m) (a : Fin m) (l : List (Fin m)) (nd : l.Nodup) :
    parityList (toggle a z) l=
      if a∈l then !(parityList z l) else parityList z l := by
  induction l with
  | nil => simp [parityList]
  | cons i l ih =>
    obtain ⟨miss,no⟩ := List.nodup_cons.mp nd
    rw [parityList,ih no,parityList]
    by_cases e : i=a
    · subst i
      simp [toggle,miss]
    · by_cases h : a∈l <;> simp [toggle,e,Ne.symm e,h]

theorem toggle_parity (z : Seed m) (a : Fin m) (i : Window m) :
    parity (toggle a z) i = if a∈i.val then !(parity z i) else parity z i := by
  simpa [parity] using toggle_list z a i.val.toList (nodup_toList _)

/-- Isolate either of two distinct parity cells with an involutive seed change. -/
theorem isolate (i j : Window m) (ne : i≠j) :
    ∃ f : Seed m → Seed m, Function.Involutive f ∧
      (∀ z, parity (f z) i = !(parity z i)) ∧
      (∀ z, parity (f z) j = parity z j) := by
  by_cases h : i.val⊆j.val
  · have less : i.val⊂j.val :=
      Finset.ssubset_iff_subset_ne.mpr ⟨h,fun e => ne (Subtype.ext e)⟩
    obtain ⟨b,bj,bi⟩ := exists_of_ssubset less
    obtain ⟨a,ai⟩ := i.property
    have aj := h ai
    exact ⟨fun z => toggle a (toggle b z),double_twice a b,
      fun z => by simp [toggle_parity,ai,bi],
      fun z => by simp [toggle_parity,aj,bj]⟩
  · obtain ⟨a,ai,aj⟩ := not_subset.mp h
    exact ⟨toggle a,toggle_twice _,fun z => by simp [toggle_parity,ai],
      fun z => by simp [toggle_parity,aj]⟩

#print axioms toggle_twice
#print axioms double_twice
#print axioms toggle_list
#print axioms toggle_parity
#print axioms isolate
end
end Sealed
