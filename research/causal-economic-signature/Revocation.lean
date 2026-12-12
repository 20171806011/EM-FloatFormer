import Codebook
noncomputable section
namespace Recovery

variable {I H M : Type} [Fintype I] [DecidableEq I] [Nonempty I]


abbrev ProofRule (I : Type) := Finset I → I

def passes (b : ℕ) (i : I) (w : ProofRule I) :=
  ∀ R, R.card+b < Fintype.card I → w R≠i ∧ w R∉R

omit [Nonempty I] in
theorem room {S : Finset I} {b : ℕ} (z : S.card ≤ b)
    {R : Finset I} (v : R.card+b < Fintype.card I) :
    ∃ j, j∉S ∧ j∉R := by
  by_contra! bad
  have f : Finset.univ ⊆ R∪S := by
    intro j _
    by_cases h : j ∈ S
    · exact Finset.mem_union_right _ h
    exact Finset.mem_union_left _ (bad j h)
  have e := (Finset.card_le_card f).trans (Finset.card_union_le R S)
  rw [Finset.card_univ] at e
  omega

theorem rule_iff (S : Finset I) (b : ℕ) :
    (∃ w, ∀ i ∈ S, passes b i w) ↔ S.card ≤ b := by
  constructor
  · rintro ⟨w,p⟩
    by_contra! e
    have a : (Sᶜ).card+b < Fintype.card I := by
      rw [Finset.card_compl]
      have := S.card_le_univ
      omega
    obtain ⟨i,g⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have k : w Sᶜ ∈ S := by simpa using (p i g Sᶜ a).2
    exact (p _ k Sᶜ a).1 rfl
  intro z
  have h (R : Finset I) : ∃ j, R.card+b < Fintype.card I → j∉S ∧ j∉R := by
    by_cases v : R.card+b < Fintype.card I
    · obtain ⟨j,u⟩ := room z v
      exact ⟨j,fun _ => u⟩
    exact ⟨Classical.arbitrary I,fun a => False.elim (v a)⟩
  choose w p using h
  exact ⟨w,fun i g R v => ⟨fun e => (p R v).1 (e.symm ▸ g),(p R v).2⟩⟩

theorem rule_exists {b : ℕ} (u : 0 < b) (i : I) : ∃ w, passes b i w := by
  simpa using (rule_iff ({i} : Finset I) b).mpr (by rw [Finset.card_singleton]; exact u)

variable [Fintype H] [DecidableEq M]

def group (E : H → M) (m : M) := Finset.univ.filter (fun h => E h=m)
def omitted (f : H → I) (E : H → M) (m : M) := (group E m).image f

omit [Fintype I] [Nonempty I] in
theorem omitted_mem {f : H → I} {E : H → M} {m : M} {i : I} :
    i ∈ omitted f E m ↔ ∃ h, E h=m ∧ f h=i := by
  simp [omitted,group]

theorem fibre_rule (f : H → I) (E : H → M) (m : M) (b : ℕ) :
    (∃ w, ∀ h, E h=m → passes b (f h) w) ↔ (omitted f E m).card ≤ b := by
  rw [← rule_iff]
  constructor
  · rintro ⟨w,p⟩
    refine ⟨w,?_⟩
    intro i u
    obtain ⟨h,e,rfl⟩ := omitted_mem.mp u
    exact p h e
  rintro ⟨w,p⟩
  exact ⟨w,fun h e => p _ (omitted_mem.mpr ⟨h,e,rfl⟩)⟩

end Recovery

#print axioms Recovery.room
#print axioms Recovery.rule_iff
#print axioms Recovery.rule_exists
#print axioms Recovery.omitted_mem
#print axioms Recovery.fibre_rule
