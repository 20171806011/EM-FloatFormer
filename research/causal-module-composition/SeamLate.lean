import SeamPrice

open Finset
open scoped Classical
noncomputable section
namespace Seam


variable {I X R P V M D : Type} [Fintype I] [Fintype X] [Fintype R] [Fintype P] [Fintype M]

/-- The physical row includes a later public label. During the write only old r is
available. The label cannot be selected or changed by the writer. -/
def announce (pub : R → P) (old : R → V) (F : Channel V M) : Channel R (P × M) where
  p r z := if pub r = z.1 then F.p (old r) z.2 else 0
  nn _ _ := by split; exact F.nn _ _; exact le_rfl
  rows r := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [F.rows]

omit [Fintype R] in
theorem announce_pos (pub : R → P) (old : R → V) (F : Channel V M) (r : R) (z : P × M) :
    0 < (announce pub old F).p r z ↔ pub r = z.1 ∧ 0 < F.p (old r) z.2 := by
  by_cases h : pub r = z.1 <;> simp [announce,h]

def Conflict (A : Plate (I × X) R D) (pub : R → P) (old : R → V) (a b : V) : Prop :=
  ∃ r t, old r = a ∧ old t = b ∧ pub r = pub t ∧ signature A r ≠ signature A t

def Avoids (E : V → V → Prop) (F : Channel V M) : Prop :=
  ∀ a b, E a b → ∀ m, 0 < F.p a m → 0 < F.p b m → False

omit [Fintype R] in
theorem late_purity (A : Plate (I × X) R D) (pub : R → P) (old : R → V) (F : Channel V M) :
    PureCells A (announce pub old F) ↔ Avoids (Conflict A pub old) F := by
  constructor
  · rintro h _ _ ⟨r,t,rfl,rfl,e,g⟩ m hr ht
    exact g (h r t (pub t,m) ((announce_pos _ _ _ _ _).mpr ⟨e,hr⟩)
      ((announce_pos _ _ _ _ _).mpr ⟨rfl,ht⟩))
  · intro h r t m hr ht
    obtain ⟨er,h₁⟩ := (announce_pos _ _ _ _ _).mp hr
    obtain ⟨et,h₂⟩ := (announce_pos _ _ _ _ _).mp ht
    exact Classical.byContradiction fun g => h _ _ ⟨r,t,rfl,rfl,er.trans et.symm,g⟩ _ h₁ h₂

theorem public_exact (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (h : Live A)
    (pub : R → P) (old : R → V) (F : Channel V M) (b : R) :
    EquivalentAtCut A (announce pub old F) ↔ Avoids (Conflict (marks A h) pub old) F := by
  rw [free_equivalent A ha h _ b,late_purity]

theorem public_lists (A : Kernel I (X × R) D) (ha : ∀ i, A.ok i) (h : Live A)
    (pub : R → P) (old : R → V) (b : R) (E : V → M → Prop) :
    (∃ F : Channel V M, Permitted E F ∧ EquivalentAtCut A (announce pub old F)) ↔
      ∃ f : V → M, (∀ v, E v (f v)) ∧
        ∀ v w, Conflict (marks A h) pub old v w → f v ≠ f w := by
  constructor
  · rintro ⟨F,hf,he⟩
    let f := fun v => Classical.choose (channel_some F v)
    have hf' (v) : 0 < F.p v (f v) := Classical.choose_spec (channel_some F v)
    refine ⟨f,fun v => hf v _ (hf' v),?_⟩
    intro v w hw eq
    exact (public_exact A ha h pub old F b).mp he v w hw (f w) (eq ▸ hf' v) (hf' w)
  · rintro ⟨f,hf,he⟩
    refine ⟨deterministic f,?_,(public_exact A ha h _ _ _ b).mpr ?_⟩
    · intro v m hm
      exact ((deterministic_pos f v m).mp hm) ▸ hf v
    · intro v w hw m hv hm
      exact he v w hw (((deterministic_pos _ _ _).mp hv).trans
        ((deterministic_pos _ _ _).mp hm).symm)

theorem reverse_keeps_public (A : Plate (I × X) R D) (pub : R → P) (old : R → V)
    (F : Channel V M) (b r t : R) (z : P × M) (h : 0 < (announce pub old F).p r z)
    (g : 0 < (reverseChannel A (announce pub old F) b).p z t) : pub t = z.1 := by
  have hn := mul_pos (cell_positive A h) g
  rw [backward_identity] at hn
  exact ((announce_pos _ _ _ _ _).mp ((mul_pos_iff_of_pos_left (A.live t)).mp hn)).1

end Seam

#print axioms Seam.announce_pos
#print axioms Seam.late_purity
#print axioms Seam.public_exact
#print axioms Seam.public_lists
#print axioms Seam.reverse_keeps_public
