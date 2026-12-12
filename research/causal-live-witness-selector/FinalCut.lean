import Conflict
namespace Select
open Finset
variable {I U : Type} [DecidableEq I]

/-- A much more permissive interface: the prefix may be read as a batch,
and after the cut the entire suffix may be read as a batch. -/
def finalCut [Fintype I] (r : ℕ) (encode : Bool → List I → U)
    (read : U → List I → Report I) :=
  ∀ θ a b, a.length=Fintype.card I-r → b.length=r-1 →
    active (after (θ,univ) (a++b)) →
      honest (after (θ,univ) (a++b)) (read (encode θ a) b)

theorem suffix_live (x : World I) (w : List I) (short : w.length<x.2.card) :
    active (after x w) := by
  apply sdiff_nonempty.mpr
  intro h
  exact not_lt_of_ge ((card_le_card h).trans w.toFinset_card_le) short

theorem force_address (x : World I) (i : I) (z : Report I)
    (ok : honest (after x (x.2.erase i).toList) z) : z.2=i := by
  obtain ⟨yes,no⟩ := mem_sdiff.mp ok.2
  rw [toList_toFinset] at no
  by_contra e
  exact no (mem_erase.mpr ⟨e,yes⟩)

theorem cut_recovers {r : ℕ} (hr : 0<r) (x y : World I)
    (xs : x.2.card=r) (ys : y.2.card=r) (resolve : List I → Report I)
    (a : ∀ w, w.length=r-1 → honest (after x w) (resolve w))
    (b : ∀ w, w.length=r-1 → honest (after y w) (resolve w)) : x=y := by
  have pin (i : I) (m : i∈x.2) : x.1=y.1 ∧ i∈y.2 := by
    let w := (x.2.erase i).toList
    have len : w.length=r-1 := by simp [w,card_erase_of_mem m,xs]
    have z := force_address x i _ (a w len)
    have ymem : (resolve w).2∈y.2 := (mem_sdiff.mp (b w len).2).1
    rw [z] at ymem
    exact ⟨(a w len).1.symm.trans (b w len).1,ymem⟩
  obtain ⟨i,m⟩ := card_pos.mp (show 0<x.2.card by omega)
  exact Prod.ext (pin i m).1 (eq_of_subset_of_card_le (fun j g => (pin j g).2) (by omega))

variable [Fintype I]

noncomputable def firstPart (S : Finset I) : List I := (univ \ S).toList

theorem first_reconstruct (θ : Bool) (S : Finset I) :
    after (θ,univ) (firstPart S)=(θ,S) := by
  simp only [after,firstPart,toList_toFinset,Finset.sdiff_sdiff_eq_self (subset_univ S)]

theorem cut_lower [Fintype U] {r : ℕ} (hr : 0<r) (_rBound : r≤Fintype.card I)
    {encode : Bool → List I → U} {read : U → List I → Report I}
    (ok : finalCut r encode read) : 2*(Fintype.card I).choose r≤Fintype.card U := by
  let V := Bool × {S : Finset I // S.card=r}
  let name (z : V) := encode z.1 (firstPart z.2.val)
  have hit (z : V) (w : List I) (len : w.length=r-1) :
      honest (after (z.1,z.2.val) w) (read (name z) w) := by
    have old : (firstPart z.2.val).length=Fintype.card I-r := by
      rw [firstPart,length_toList,card_sdiff_of_subset (subset_univ _),
        card_univ,z.2.property]
    have h := ok z.1 _ w old len
    rw [after_append,first_reconstruct] at h
    exact h (suffix_live _ w (by change w.length<z.2.val.card;rw [z.2.property];omega))
  have inj : Function.Injective name := by
    intro z t same
    have g := cut_recovers hr (z.1,z.2.val) (t.1,t.2.val) z.2.property t.2.property
      (read (name z)) (hit z) (by rw [same];exact hit t)
    simp only [Prod.mk.injEq] at g
    exact Prod.ext g.1 (Subtype.ext g.2)
  simpa only [V,Fintype.card_prod,Fintype.card_finset_len,Fintype.card_bool]
    using Fintype.card_le_of_injective name inj


theorem horizon [Fintype U] {r : ℕ} (hr : 0<r) (bound : r≤Fintype.card I)
    (init : Bool → U) (step : U → I → U) (read : U → Report I)
    (ok : ∀ θ (w : List I), w.length=Fintype.card I-1 →
      honest (after (θ,univ) w) (read (w.foldl step (init θ)))) :
    2*(Fintype.card I).choose r≤Fintype.card U := by
  apply cut_lower hr bound (encode:=fun θ a => a.foldl step (init θ))
    (read:=fun q w => read (w.foldl step q))
  intro θ a b lenA lenB _
  simpa only [List.foldl_append] using
    ok θ (a++b) (by rw [List.length_append];omega)

#print axioms suffix_live
#print axioms force_address
#print axioms cut_recovers
#print axioms first_reconstruct
#print axioms cut_lower
#print axioms horizon
end Select
