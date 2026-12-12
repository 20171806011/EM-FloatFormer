import Chains
import Reserve
import PairMachine
import PairUpper
import FinalCut
namespace Select
open Finset
variable {I U : Type} [DecidableEq I]

variable [Fintype I] [Fintype U]

/-- Assign each nonempty set and bit to its starting name and its size rank.
Even a history-dependent implementation must allow at most one per rank. -/
theorem count_chains {M : Machine I U} (ok : reusable M) :
    2*(2^Fintype.card I-1)≤Fintype.card U*Fintype.card I := by
  let A := Bool × {S : Finset I // S.Nonempty}
  let rank (p : A) : Fin (Fintype.card I) :=
    ⟨p.2.val.card-1,by
      have pos := card_pos.mpr p.2.property
      have bound := card_le_univ p.2.val
      omega⟩
  let f (p : A) := (M.start (p.1,p.2.val),rank p)
  have inj : Function.Injective f := by
    intro a b e
    have p := card_pos.mpr a.2.property
    have q := card_pos.mpr b.2.property
    have g : rank a=rank b := congrArg Prod.snd e
    have t : a.2.val.card-1=b.2.val.card-1 := congrArg Fin.val g
    have eq := same_layer (x:=(a.1,a.2.val)) (y:=(b.1,b.2.val)) (any_cut _ ok a.2.val.card)
      p (by omega) rfl (by change b.2.val.card=a.2.val.card;omega) (congrArg Prod.fst e)
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext eq.1 (Subtype.ext eq.2)
  have sub : (univ.filter fun S : Finset I => S.Nonempty)=univ.erase ∅ := by
    ext S
    simp [nonempty_iff_ne_empty]
  have q := Fintype.card_le_of_injective f inj
  simpa only [A,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_subtype,
    sub,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_finset] using q

theorem local_lower {M : Machine Port U} (ok : bounded M 1) : 30≤Fintype.card U := by
  have b := layer_lower ok (by decide : 0<2) (by decide)
  exact b

theorem two_steps {M : Machine Port U} (ok : bounded M 2) : 40≤Fintype.card U := by
  have b := layer_lower ok (by decide : 0<3) (by decide)
  exact b

theorem fixed_five {encode : Bool → List Port → U} {read : U → List Port → Report Port}
    (ok : finalCut 3 encode read) : 40≤Fintype.card U := by
  exact cut_lower (by decide : 0<3) (by decide) ok

theorem cannot_reuse {M : Machine Port U} (small : Fintype.card U≤32) :
    ¬bounded M 2 := fun h => by have bound := two_steps h;omega

theorem exact_bits :
    Fintype.card Five=32 ∧ paid localMachine dist5 1 ∧ bounded localMachine 1 ∧
    (∀ M : Machine Port Five, ¬bounded M 2) ∧
    Fintype.card (Store (5 : Port))=64 ∧
    paid (always (5 : Port)) (cost (5 : Port)) 1 ∧ reusable (always (5 : Port)) := by
  refine ⟨by decide,five_cost,five_once,fun _ => cannot_reuse (by decide),?_,
    update_cost _,forever _⟩
  rw [store_size]
  decide

omit [DecidableEq I] [Fintype I] in
theorem just_answer [Nonempty I] (E : World I → U) (read : U → Bool)
    (ok : ∀ x, active x → read (E x)=x.1) : 2≤Fintype.card U := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have s : Function.Surjective read := fun θ => ⟨_,ok (θ,{i}) (singleton_nonempty i)⟩
  simpa using Fintype.card_le_of_surjective _ s

#print axioms count_chains
#print axioms local_lower
#print axioms two_steps
#print axioms fixed_five
#print axioms cannot_reuse
#print axioms exact_bits
#print axioms just_answer
end Select
