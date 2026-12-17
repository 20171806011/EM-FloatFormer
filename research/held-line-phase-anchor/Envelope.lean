import Std.Tactic

/- Finite-resolution coordinates in arbitrary integer ticks. These identities
   concern the stated independent per-bin error model, not a VNA's noise law. -/
namespace HeldGeometry
def Within (e x y : Int) : Prop := -e ≤ x-y ∧ x-y ≤ e

def Common {ι : Type} (a b : ι → Int) (e : Int) : Prop :=
  ∃ z : ι → Int, ∀ i, Within e (z i) (a i) ∧ Within e (z i) (b i)

theorem fixed_common_iff {ι : Type} (a b : ι → Int) {e : Int} :
    Common a b e ↔ ∀ i, -(2*e) ≤ a i - b i ∧ a i - b i ≤ 2*e := by
  constructor
  · rintro ⟨z,hz⟩ i
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hz i
    constructor <;> omega
  · intro h
    refine ⟨fun i => if a i ≤ b i then a i + e else b i + e, ?_⟩
    intro i
    specialize h i
    by_cases hab : a i ≤ b i
    · simp only [hab, if_true, Within]; omega
    · simp only [hab, if_false, Within]; omega

/- A free level shift can move the whole difference interval into [-2e,2e]
   exactly when the extrema are at most 4e apart. -/
theorem free_level_extrema (lo hi e : Int) :
    (∃ s : Int, -(2*e) ≤ lo+s ∧ hi+s ≤ 2*e) ↔ hi-lo ≤ 4*e := by
  constructor
  · rintro ⟨s,h1,h2⟩; omega
  · intro h; refine ⟨2*e-hi, ?_, ?_⟩ <;> omega

theorem incompatible_same_report (a b p e : Int) (h : 2*e < b-a) :
    ¬(Within e p a ∧ Within e p b) := by
  intro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  omega

#print axioms fixed_common_iff
#print axioms free_level_extrema
#print axioms incompatible_same_report
end HeldGeometry
