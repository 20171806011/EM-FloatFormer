import Compiler

noncomputable section
namespace Hard

variable {X : Type} (p : Lab X)

/-- If only one further read fits, one best word works for *every* posterior.
    No block exchange of two short reads for a long one is assumed. -/
theorem one_slot (ignore : ∀ x, p.R 1 0 x ≤ p.R 0 0 x) (t e : ℕ) :
    ∃ n b, legal 1 t e n b ∧ value p 1 t e = p.R n b := by
  by_cases a : 3 ≤ t ∧ 4 ≤ e
  · refine ⟨1,1,by unfold legal; omega,?_⟩
    funext x
    have s : 2 ≤ t ∧ 3 ≤ e := by omega
    simp only [value,ite_eq_left a,ite_eq_left s,p.rS 0 0 le_rfl,p.rL 0 0 le_rfl]
    rw [min_eq_right (p.nested x),min_eq_right ((p.nested x).trans (ignore x))]
  by_cases z : 2 ≤ t ∧ 3 ≤ e
  · refine ⟨1,0,by unfold legal; omega,?_⟩
    funext x
    simp only [value,ite_eq_right a,ite_eq_left z,p.rS 0 0 le_rfl]
    rw [min_eq_left (ignore x),min_eq_right (ignore x)]
  refine ⟨0,0,by unfold legal; omega,?_⟩
  funext x
  simp only [value,ite_eq_right a,ite_eq_right z,min_self]

def obtainable (t e : ℕ) (x : X) (r : ℝ) :=
  ∃ n b, legal 2 t e n b ∧ r = p.R n b x

theorem choose {t e : ℕ} {x : X} {a b : ℝ}
    (ha : obtainable p t e x a) (hb : obtainable p t e x b) :
    obtainable p t e x (min a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]; exact ha
  rw [min_eq_right h]; exact hb

/-- Two slots always allow an optimal fixed word. The word can depend on
    the initial prior x, but it is fixed before the first read. -/
theorem two_slots (ignore : ∀ x, p.R 1 0 x ≤ p.R 0 0 x) (t e : ℕ) (x : X) :
    obtainable p t e x (value p 2 t e x) := by
  have stop : obtainable p t e x (p.R 0 0 x) := ⟨0,0,by unfold legal; omega,rfl⟩
  rw [value]
  apply choose _ stop
  apply choose
  · split
    next hs =>
      obtain ⟨n,b,w,z⟩ := one_slot p ignore (t-2) (e-3)
      rw [z,p.rS _ _ w.2.1]
      exact ⟨n+1,b,by unfold legal at w ⊢; omega,rfl⟩
    next _ => exact stop
  · split
    next hl =>
      obtain ⟨n,b,w,z⟩ := one_slot p ignore (t-3) (e-4)
      rw [z,p.rL _ _ w.2.1]
      exact ⟨n+1,b+1,by unfold legal at w ⊢; omega,rfl⟩
    next _ => exact stop

end Hard
#print axioms Hard.one_slot
#print axioms Hard.choose
#print axioms Hard.two_slots
