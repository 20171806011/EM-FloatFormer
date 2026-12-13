import Abundant
namespace Reveal
open Finset
variable {J X O : Type} [Fintype J] [DecidableEq J]
variable {C : Book J} {b T t : ℕ} {P : Process C X O} {q : Policy X J}
open scoped Classical

theorem last_equal (ok : EndB P b T q) (a : t≤T) (last : T-t≤1)
    {x y z : X} (u : same P t x y) (v : same P t x z) (e : P.signal y t=P.signal z t) :
    P.goal y=P.goal z := by
  have s : same P T y z := by
    intro r time
    by_cases eq : r=t
    · rwa [eq]
    exact (u r (by omega)).symm.trans (v r (by omega))
  have same_end := ok.causal T y z s
  rw [ok.done,ok.done] at same_end
  funext i
  apply (belongs _ _ _).mp
  rw [same_end]
  exact (belongs _ _ _).mpr rfl

theorem last_bridge (two : Paired O) (ok : EndB P b T q) (x : X)
    (a : t≤T) (last : T-t≤1) : Bridge (cell P x t) := by
  have triple : Triple (cell P x t) := by
    intro u hu v hv w hw
    obtain ⟨i,hi,rfl⟩ := (mem_filter.mp hu).2
    obtain ⟨j,hj,rfl⟩ := (mem_filter.mp hv).2
    obtain ⟨k,hk,rfl⟩ := (mem_filter.mp hw).2
    rcases two (P.signal i t) (P.signal j t) (P.signal k t) with e|e|e
    · have ij := last_equal ok a last hi hj e
      exact Or.inr (Or.inl (fun l _ => congrFun ij.symm l))
    · have ik := last_equal ok a last hi hk e
      exact Or.inl (fun l _ => congrFun ik.symm l)
    · have jk := last_equal ok a last hj hk e
      exact Or.inl (fun l m => (congrFun jk.symm l).trans m.symm)
  exact diameter triple _ (Subset.refl _) ⟨_,member P x t⟩

def LongCuts (C : Book J) (b : ℕ) := ∀ S : Book J, S⊆C → S.Nonempty →
  ∀ (Q : Board J) (r : ℕ), 2≤r → Fits S Q (b*r) → width S≤b*r

theorem binary_safe (pos : 0<b) (two : Paired O) (live : C.Nonempty)
    (cuts : LongCuts C b) : FreeB C b O := by
  rintro X P T ⟨q,ok⟩
  apply achieves pos
  obtain ⟨w,m⟩ := live
  obtain ⟨y,_⟩ := P.full w m
  refine ⟨budget ok y,?_⟩
  intro x t a
  have same_board := one_center ok x a
  by_cases endcase : T-t≤1
  · exact from_span (last_bridge two ok x a endcase) same_board
  · exact cuts _ (filter_subset _ _) ⟨_,member P x t⟩ _ _ (by omega) same_board

theorem binary_small (pos : 0<b) (two : Paired O) (live : C.Nonempty)
    (small : width C≤2*b) : FreeB C b O := by
  apply binary_safe pos two live
  intro S sub _ _ r time _
  have low := Nat.mul_le_mul_left b time
  rw [Nat.mul_comm b 2] at low
  exact (width_mono sub).trans (small.trans low)

#print axioms last_equal
#print axioms last_bridge
#print axioms binary_safe
#print axioms binary_small
end Reveal
