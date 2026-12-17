import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra

namespace SealedAlignment
def Hit (l u d : ℤ) : Prop := l ≤ d ∧ d ≤ u

theorem overlap_iff (a b c e d : ℤ) (hab : a ≤ b) (hce : c ≤ e) :
    (∃ t : ℤ, Hit (a+d) (b+d) t ∧ Hit c e t) ↔ Hit (c-b) (e-a) d := by
  constructor
  · rintro ⟨t,⟨h₁,h₂⟩,h₃,h₄⟩
    constructor <;> omega
  · rintro ⟨h₁,h₂⟩
    exact ⟨max (a+d) c,⟨le_max_left _ _,max_le (by omega) (by omega)⟩,
      le_max_right _ _,max_le (by omega) hce⟩

theorem point_realizes (t l u d : ℤ) : Hit (t+l) (t+u) (t+d) ↔ Hit l u d := by
  unfold Hit
  omega

variable {I : Type}
def PosOK (lo hi : I → ℤ) (P : Finset I) (d : ℤ) : Prop :=
  ∀ i ∈ P, Hit (lo i) (hi i) d

theorem positive_extremes (lo hi : I → ℤ) (P : Finset I) (hP : P.Nonempty) :
    ∃ i ∈ P, ∃ j ∈ P, ∀ d, PosOK lo hi P d ↔ Hit (lo i) (hi i) d ∧ Hit (lo j) (hi j) d := by
  obtain ⟨i, hI, hmax⟩ := P.exists_max_image lo hP
  obtain ⟨j, hJ, hmin⟩ := P.exists_min_image hi hP
  refine ⟨i, hI, j, hJ, ?_⟩
  intro d
  constructor
  · intro h; exact ⟨h i hI,h j hJ⟩
  · rintro ⟨h₁,h₂⟩ k hk
    exact ⟨(hmax k hk).trans h₁.1,h₂.2.trans (hmin k hk)⟩

def Agrees (lo hi : I → ℤ) (P N : Finset I) (d : ℤ) : Prop :=
  PosOK lo hi P d ∧ ∀ i ∈ N, ¬ Hit (lo i) (hi i) d

theorem impossible_iff_covered (lo hi : I → ℤ) (P N : Finset I) (L U : ℤ) :
    (¬ ∃ d, Hit L U d ∧ Agrees lo hi P N d) ↔
      (∀ d, Hit L U d → PosOK lo hi P d → ∃ i ∈ N, Hit (lo i) (hi i) d) := by
  classical
  constructor
  · intro hn d hd hp
    by_contra! bad
    exact hn ⟨d,hd,hp,bad⟩
  · rintro h ⟨d,hd,hp,hn⟩
    obtain ⟨i,hi',hh⟩ := h d hd hp
    exact hn i hi' hh

theorem universal_iff_no_counter (lo hi : I → ℤ) (P N : Finset I) (L U : ℤ) :
    (∀ d, Hit L U d → Agrees lo hi P N d) ↔
      ¬ ∃ d, Hit L U d ∧ ¬ Agrees lo hi P N d := by
  classical
  constructor
  · rintro h ⟨d,hd,hn⟩; exact hn (h d hd)
  · intro h d hd; by_contra hn; exact h ⟨d,hd,hn⟩

theorem greedy_pivots_separated (p q far l u : ℤ) (hnext : far < q)
    (longest : Hit l u p → u ≤ far) : ¬ (Hit l u p ∧ Hit l u q) := by
  rintro ⟨hp,hq⟩
  have h := longest hp
  exact (not_lt_of_ge (hq.2.trans h)) hnext

theorem packing_lower_bound (lo hi : I → ℤ) (C : Finset I) (W : Finset ℤ)
    (cover : ∀ d ∈ W, ∃ i ∈ C, Hit (lo i) (hi i) d)
    (separate : ∀ i ∈ C, ∀ d ∈ W, ∀ e ∈ W,
       Hit (lo i) (hi i) d → Hit (lo i) (hi i) e → d=e) : W.card ≤ C.card := by
  classical
  choose f hf using fun d : W => cover d d.property
  let g : W → C := fun x => ⟨f x,(hf x).1⟩
  apply Finset.card_le_card_of_injective (f := g)
  intro x y he
  have hij : f x = f y := congrArg Subtype.val he
  apply Subtype.ext
  apply separate (f x) (hf x).1 x x.property y y.property (hf x).2
  rw [hij]
  exact (hf y).2

theorem full_singleton_misses_impossible (n : ℕ) :
    ¬ ∃ d : Fin n, ∀ i : Fin n, d ≠ i := by
  rintro ⟨d,h⟩; exact h d rfl

theorem proper_singleton_misses_possible (n : ℕ) (missing : Fin n) :
    ∃ d : Fin n, ∀ i : Fin n, i ≠ missing → d ≠ i := by
  exact ⟨missing, fun _ h => Ne.symm h⟩

end SealedAlignment

#print axioms SealedAlignment.overlap_iff
#print axioms SealedAlignment.point_realizes
#print axioms SealedAlignment.positive_extremes
#print axioms SealedAlignment.impossible_iff_covered
#print axioms SealedAlignment.universal_iff_no_counter
#print axioms SealedAlignment.greedy_pivots_separated
#print axioms SealedAlignment.packing_lower_bound
#print axioms SealedAlignment.full_singleton_misses_impossible
#print axioms SealedAlignment.proper_singleton_misses_possible

