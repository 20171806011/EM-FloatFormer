import Spokes
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J] [Fintype O]
variable {C : Book J} {b : ℕ}
open scoped Classical

/-- A failure whose words can all be named in one tick already refutes
any universal guarantee on this alphabet. No minimum alphabet assumed. -/
theorem named_test (pos : 0<b) (ok : FreeB C b O) :
    Local C b (Fintype.card O) := by
  intro S sub limit bad
  have many := bad_many bad
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool≤Fintype.card O by rw [Fintype.card_bool];omega)
  have room : Room O (S.card-1+1) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin];omega)
  obtain ⟨f,h⟩ := smaller_names (H:=S) room (by omega)
  obtain ⟨live,Q,r,fit,short⟩ := bad
  exact short.not_ge (cuts_local pos tag.injective h sub live ok Q r fit)

theorem last_only (pos : 0<b) (live : C.Nonempty) (long : LongCuts C b)
    (test : Local C b (Fintype.card O)) : FreeB C b O := by
  rintro X P T ⟨q,ok⟩
  apply achieves pos
  obtain ⟨w,m⟩ := live
  obtain ⟨y,_⟩ := P.full w m
  refine ⟨budget ok y,?_⟩
  intro x t a
  have fit := one_center ok x a
  have sub : cell P x t⊆C := filter_subset _ _
  have nonempty : (cell P x t).Nonempty := ⟨_,member P x t⟩
  by_cases endcase : T-t≤1
  · by_contra! fail
    exact test _ sub (last_size ok x a endcase) ⟨nonempty,_,_,fit,fail⟩
  exact long _ sub nonempty _ _ (by omega) fit

theorem shallow_iff (pos : 0<b) (live : C.Nonempty) (small : width C≤2*b) :
    FreeB C b O ↔ Local C b (Fintype.card O) := by
  refine ⟨named_test pos, last_only pos live ?_⟩
  intro S sub _ _ r time _
  have enough := Nat.mul_le_mul_left b time
  rw [Nat.mul_comm b 2] at enough
  exact (width_mono sub).trans (small.trans enough)

#print axioms named_test
#print axioms last_only
#print axioms shallow_iff
end Reveal
