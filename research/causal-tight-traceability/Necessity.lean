import Ledger
namespace Sealed.Rate.Face
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [Fintype U]
  {r : ℕ} {v : U → Bool} {b : U → I → Slot} {x : World I}

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {δ : R}

def works (D : Decoder I U) (δ : R) :=
  ∃ Ω : Type, ∃ _ : Fintype Ω, ∃ μ : Law Ω R, ∃ E : Draw I U Ω, marginal μ E D δ

theorem lower_to_tight (cap : census I U r)
    (low : ∀ x, r≤∑ u, count r v b x u) : tight r v b := by
  have eq : (∑ _x : World I, r) = ∑ x, ∑ u, count r v b x u := by
    rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,world_card,total,show
      Fintype.card U*(Fintype.card I+r)=r*(2*2^Fintype.card I) from cap]
    ring
  have g := (sum_eq_sum_iff_of_le (fun x _ => low x)).mp eq
  exact fun x => (g x (mem_univ x)).symm

theorem short_bound (hr : 0<r) (edge : δ*↑(Fintype.card I+r)=2) :
    0<δ ∧ δ*↑(Fintype.card I+r-1)<2 := by
  have pos : 0<(↑(Fintype.card I+r : ℕ) : R) := Nat.cast_pos.mpr (by omega)
  have g : 0<δ := by
    apply pos_of_mul_pos_left _ pos.le
    rw [edge];norm_num
  refine ⟨g,?_⟩
  have lt : (↑(Fintype.card I+r-1 : ℕ) : R)<↑(Fintype.card I+r : ℕ) :=
    Nat.cast_lt.mpr (by omega)
  exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left lt g) edge

theorem static_necessary [Nonempty I] (hr : 0<r) (edge : δ*↑(Fintype.card I+r)=2)
    (cap : census I U r) (ok : works (direct v b) δ) : tight r v b := by
  obtain ⟨T,fin,law,e,h⟩ := ok
  have c := short_bound (I:=I) hr edge
  apply lower_to_tight cap
  intro x
  rw [score]
  have eq : sign (direct v b) (Classical.choice ‹Nonempty I›)=v := by funext u;simp [sign,direct]
  have a := local_incidence h (Classical.choice ‹Nonempty I›) x r c.1.le c.2
  rw [eq] at a
  exact a

/-- The observation is used for the exact answer and may also change the address. -/
def adapting (v : U → Bool) (t : U → I → Bool → Slot) : Decoder I U where
  port := fun _ i => .fresh i
  report := fun u i o => (v u ^^ o.getD false,t u i (o.getD false))

def atBits (t : U → I → Bool → Slot) (B : I → Bool) := fun u i => t u i (B i)

omit [Fintype I] [Fintype U] in
theorem slice_works [Nonempty I] {t : U → I → Bool → Slot} (ok : works (adapting v t) δ)
    (B : I → Bool) : works (direct v (atBits t B)) δ := by
  obtain ⟨T,fin,law,e,h⟩ := ok
  have good (w : T) (y : World I) : v (message (e w) y)=y.1 :=
    by simpa [sign,adapting] using knows_sign (h.1 w) y (Classical.choice ‹Nonempty I›)
  refine ⟨T,fin,law,e,?_,?_⟩
  · intro w θ x p B i
    have g := h.1 w θ x p B i
    exact g
  · intro x _ i
    apply (prob_mono law _).trans (h.2 x B i)
    intro w miss hit
    unfold pass at *
    rw [authentic] at hit
    apply miss
    rw [authentic]
    exact ⟨by simp [output,direct,observe,show v (e w (logbook x.1 x.2))=x.1 from good w x],hit.2⟩

theorem slices_necessary [Nonempty I] {t : U → I → Bool → Slot}
    (hr : 0<r) (edge : δ*↑(Fintype.card I+r)=2)
    (cap : census I U r) (ok : works (adapting v t) δ) :
    ∀ B, tight r v (atBits t B) :=
  fun B => static_necessary hr edge cap (slice_works ok B)

#print axioms lower_to_tight
#print axioms short_bound
#print axioms static_necessary
#print axioms slice_works
#print axioms slices_necessary
end
end Sealed.Rate.Face
