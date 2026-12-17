import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Q6Provenance
open Finset

variable {A : Type*}

def TwoChoices (S : Finset (Equiv.Perm A)) : Prop :=
  ∀ i p q r, p∈S → q∈S → r∈S → p i≠q i → r i=p i ∨ r i=q i

def FrozenOutside (F : Finset (Equiv.Perm A)) (V : Finset A) : Prop :=
  ∀ i, i∉V → ∀ p∈F, ∀ q∈F, p i=q i

theorem twoChoices_mono {S T : Finset (Equiv.Perm A)}
    (hf : TwoChoices S) (hst : T⊆S) : TwoChoices T := by
  intro i p q r hp hq hr hd
  exact hf i p q r (hst hp) (hst hq) (hst hr) hd

theorem other_row_forced (S : Finset (Equiv.Perm A)) (p q : Equiv.Perm A) (i : A)
    (H : TwoChoices S) (hp : p∈S) (hq : q∈S) (hi : p i≠q i) :
    ∃ j, j≠i ∧ q j≠p j ∧ ∀ r∈S, r i=p i → r j=p j := by
  let j := q.symm (p i)
  have hja : q j=p i := q.apply_symm_apply _
  have hji : j≠i := by
    intro e
    exact hi ((congrArg q e).symm.trans hja).symm
  have hjdiff : q j≠p j := by
    intro e
    exact hji (p.injective (e.symm.trans hja))
  refine ⟨j,hji,hjdiff,?_⟩
  intro r hr hrp
  rcases H j q p r hq hp hr hjdiff with h | h
  · exfalso
    exact hji (r.injective (h.trans (hja.trans hrp.symm)))
  · exact h

theorem freeze_two_rows [DecidableEq A] (F T : Finset (Equiv.Perm A)) (V : Finset A)
    (hsub : T⊆F) (H : FrozenOutside F V) (i j : A)
    (p : Equiv.Perm A) (hleft : ∀ r∈T, r i=p i) (hright : ∀ r∈T, r j=p j) :
    FrozenOutside T ((V.erase i).erase j) := by
  intro x hx a ha b hb
  by_cases hV : x∈V
  · by_cases hi : x=i
    · rw [hi, hleft a ha,hleft b hb]
    · by_cases hj : x=j
      · rw [hj, hright a ha,hright b hb]
      · exact False.elim (hx (mem_erase.mpr ⟨hj,mem_erase.mpr ⟨hi,hV⟩⟩))
  · exact H x hV a (hsub ha) b (hsub hb)

theorem two_choice_family_bound_partial (k : ℕ) :
    ∀ (V : Finset A) (F : Finset (Equiv.Perm A)), V.card=k →
      TwoChoices F → FrozenOutside F V → F.card≤2^(k/2) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V F hcard H J
    by_cases hv : ∃ (i : A) (p q : Equiv.Perm A), p∈F ∧ q∈F ∧ p i≠q i
    · obtain ⟨i,p,q,hp,hq,hpq⟩ := hv
      let L := F.filter (fun r=>r i=p i)
      let R := F.filter (fun r=>r i≠p i)
      have LS : L⊆F := filter_subset _ _
      have RS : R⊆F := filter_subset _ _
      have hI : i∈V := by
        by_contra h'
        exact hpq (J _ h' _ hp _ hq)
      obtain ⟨j,hji,hj,hL⟩ := other_row_forced F p q i H hp hq hpq
      obtain ⟨l,hli,hl,hR⟩ := other_row_forced F q p i H hq hp hpq.symm
      have hJ : j∈V := by
        by_contra h'
        exact hj (J _ h' _ hq _ hp)
      have hK : l∈V := by
        by_contra h'
        exact hl (J _ h' _ hp _ hq)
      have hfL : ∀ r∈L, r i=p i := fun r hr => (mem_filter.mp hr).2
      have hfR : ∀ r∈R, r i=q i := by
        intro r hr
        exact (H i p q r hp hq (RS hr) hpq).resolve_left (mem_filter.mp hr).2
      have LL := freeze_two_rows F L V LS J i j p hfL (fun r hr=>hL r (LS hr) (hfL r hr))
      have RR := freeze_two_rows F R V RS J i l q hfR (fun r hr=>hR r (RS hr) (hfR r hr))
      have cL : ((V.erase i).erase j).card=k-2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hji,hJ⟩),card_erase_of_mem hI,hcard]
        omega
      have cR : ((V.erase i).erase l).card=k-2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hli,hK⟩),card_erase_of_mem hI,hcard]
        omega
      have hpos : 2≤k := by
        have hz := Finset.card_pos.mpr (show (V.erase i).Nonempty from
          ⟨j,mem_erase.mpr ⟨hji,hJ⟩⟩)
        rw [card_erase_of_mem hI,hcard] at hz
        omega
      have hlt : k-2<k := by omega
      have lmax := ih (k-2) hlt _ L cL (twoChoices_mono H LS) LL
      have rmax := ih (k-2) hlt _ R cR (twoChoices_mono H RS) RR
      have ec : L.card + R.card = F.card :=
        card_filter_add_card_filter_not (s:=F) (fun r=>r i=p i)
      have e : (k-2)/2+1=k/2 := by omega
      calc
        F.card = L.card+R.card := ec.symm
        _ ≤ 2^((k-2)/2)+2^((k-2)/2) := Nat.add_le_add lmax rmax
        _ = 2^(k/2) := by rw [←e,pow_succ,Nat.mul_two]
    · have one : F.card≤1 := Finset.card_le_one.mpr (by
        intro p hp q hq
        apply Equiv.ext
        intro i
        by_contra h'
        exact hv ⟨i,p,q,hp,hq,h'⟩)
      exact le_trans one (Nat.one_le_pow _ _ (by decide))

theorem two_choice_family_bound [Fintype A] (F : Finset (Equiv.Perm A))
    (H : TwoChoices F) : F.card≤2^(Fintype.card A/2) := by
  refine two_choice_family_bound_partial _ Finset.univ F Finset.card_univ H ?_
  simp [FrozenOutside]

theorem binary_transcript_two_choices (F : Finset (Equiv.Perm A))
    (read : Equiv.Perm A→A→Bool) (dec : A→Bool→A)
    (H : ∀ p∈F, ∀ i, dec i (read p i)=p i) : TwoChoices F := by
  intro i p q r hp hq hr hpq
  have e : read p i≠read q i := by
    intro hv
    exact hpq ((H _ hp i).symm.trans ((congrArg (dec i) hv).trans (H _ hq i)))
  have t : read r i=read p i ∨ read r i=read q i := by
    cases hpv : read p i <;> cases hqv : read q i <;> cases hrv : read r i <;>
      simp_all
  rcases t with t|t
  · left
    exact (H _ hr i).symm.trans ((congrArg (dec i) t).trans (H _ hp i))
  · right
    exact (H _ hr i).symm.trans ((congrArg (dec i) t).trans (H _ hq i))

#print axioms twoChoices_mono
#print axioms other_row_forced
#print axioms freeze_two_rows
#print axioms two_choice_family_bound_partial
#print axioms two_choice_family_bound
#print axioms binary_transcript_two_choices

end Q6Provenance
