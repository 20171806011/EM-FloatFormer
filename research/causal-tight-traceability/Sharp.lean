import Lottery
import Necessity
namespace Sealed.Rate.Face
open Finset
open scoped Classical
noncomputable section
variable {I U Ω R : Type} [Fintype I] [Fintype U]
  {r : ℕ} {v : U → Bool} {b : U → I → Slot} {x : World I}

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {δ : R}

theorem paid_upper [Nonempty I] (hr : 0<r) (edge : δ*↑(Fintype.card I+r)=2)
    (h : tight r v b) : works (direct v b) δ := by
  have enough : 0<budget I r := Nat.mul_pos hr (by omega)
  let _ : Nonempty (Fin (budget I r)) := ⟨⟨0,enough⟩⟩
  let law := uniform (Fin (budget I r)) R
  refine ⟨_,inferInstance,law,encode h,exact_roll h,?_⟩
  intro x B i
  let bad (w : Fin (budget I r)) := i∈missed (b (roll h x w).1) x
  have sub (w : Fin (budget I r)) (miss : ¬pass (encode h w) (direct v b) x B i) : bad w := by
    by_contra ok
    apply miss
    unfold pass
    rw [authentic]
    refine ⟨exact_roll h w _ _ trivial B i,?_⟩
    change x.2 i∈(b (message (encode h w) x) i).val
    rw [private_message]
    exact not_not.mp (mt (missed_mem _).mpr ok)
  refine le_trans (prob_mono law sub) ?_
  have pos : 0<(budget I r : R) := Nat.cast_pos.mpr enough
  rw [show law=uniform (Fin (budget I r)) R from rfl,uniform_prob,Fintype.card_fin,
    inv_mul_le_iff₀ pos]
  calc
    _ ≤ (↑(2*r : ℕ) : R) := Nat.cast_le.mpr (count_bad h x i)
    _ = (budget I r : R)*δ := by
      rw [budget,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,←edge]
      ring

theorem exact_face [Nonempty I] (hr : 0<r) (edge : δ*↑(Fintype.card I+r)=2) :
    tight r v b ↔ census I U r ∧ works (direct v b) δ :=
  ⟨fun h => ⟨tight_census h,paid_upper hr edge h⟩,
    fun h => static_necessary hr edge h.1 h.2⟩

omit [Fintype I] [Fintype U] in
theorem normalize {D : Decoder I U} (a : I) (h : works D δ) :
    works (direct (sign D a) (pick D)) δ := by
  obtain ⟨T,fin,law,e,ok⟩ := h
  have g (w : T) (x : World I) : sign D a (message (e w) x)=x.1 :=
    knows_sign (ok.1 w) x a
  refine ⟨T,fin,law,e,?_,?_⟩
  · intro w θ x _ B i
    change (sign D a (message (e w) (θ,x)) ^^ B i)=(θ ^^ B i)
    rw [g]
  · intro x _ i
    apply (prob_mono law _).trans (ok.2 x (fun _ => false) i)
    intro w miss hit
    apply miss
    unfold pass
    rw [authentic]
    refine ⟨?_,(zero_report (ok.1 w) x i).mp hit⟩
    simp [output,direct,observe,show sign D a (e w (logbook x.1 x.2))=x.1 from g w x]

theorem optimal_tables [Nonempty I] (hr : 0<r) (edge : δ*↑(Fintype.card I+r)=2)
    (cap : census I U r) :
    (∃ D : Decoder I U, works D δ) ↔
      ∃ val : U → Bool, ∃ book : U → I → Slot, tight r val book := by
  constructor
  · rintro ⟨D,h⟩
    let a := Classical.choice ‹Nonempty I›
    exact ⟨sign D a,pick D,static_necessary hr edge cap (normalize a h)⟩
  · rintro ⟨val,book,q⟩
    exact ⟨direct val book,paid_upper hr edge q⟩

theorem bound_attained [Nonempty I] (hr : 0<r) (edge : δ*↑(Fintype.card I+r)=2)
    (h : tight r v b) {W : ℕ} (ok : feasible I δ W) : Fintype.card U≤W := by
  have cap := tight_census h
  have g := short_bound (I:=I) hr edge
  apply Nat.le_of_mul_le_mul_right _ (show 0<Fintype.card I+r from by omega)
  exact le_trans (le_of_eq cap) (incidence ok r g.1.le g.2)

#print axioms paid_upper
#print axioms exact_face
#print axioms normalize
#print axioms optimal_tables
#print axioms bound_attained
end
end Sealed.Rate.Face
