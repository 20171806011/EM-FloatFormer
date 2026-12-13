import FirstBit
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {n b : ℕ} {C : Book J}

theorem binary_law {tag : Bool → O} (inj : Function.Injective tag)
    (two : Paired O) (big : 2≤b) :
    FreeB (fork n) b O ↔ ¬(b ∣ n+2 ∧ 2*b≤n+2) := by
  constructor
  · rintro h ⟨⟨r,eq⟩,large⟩
    have long : 2≤r := Nat.le_of_mul_le_mul_left
      (by rw [Nat.mul_comm b 2,←eq];exact large : b*2≤b*r) (by omega)
    exact binary_gap inj big (Subset.refl _) long eq h
  intro no
  apply binary_safe (by omega) two (fork_live _)
  intro S sub live Q r long cost
  by_contra bad
  have eq := bad_cut sub live cost bad
  have g := Nat.mul_le_mul_left b long
  rw [←eq,Nat.mul_comm b 2] at g
  exact no ⟨⟨r,eq⟩,g⟩

theorem first_binary {tag : Bool → O} (inj : Function.Injective tag)
    (two : Paired O) (big : 2≤b) :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (S : Book I), S.Nonempty →
      width S≤2*b → FreeB S b O) ∧
    (∀ H : Book (Rows (2*b-2)), fork (2*b-2)⊆H → ¬FreeB H b O) ∧
    width (fork (2*b-2))=2*b+1 := by
  refine ⟨fun _ _ _ _ live h => binary_small (by omega) two live h,?_ ,
    by rw [fork_width];omega⟩
  intro H sub
  exact binary_gap inj big sub (le_refl 2) (by rw [Nat.mul_two];omega)

theorem five_cube :
    ¬FreeB (univ : Book (Rows 2)) 2 Bool ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I] (S : Book I), S.Nonempty →
      width S≤4 → FreeB S 2 Bool) := by
  have g := first_binary (tag:=id) Function.injective_id paired_bool (b:=2) (by decide)
  exact ⟨g.2.1 _ (subset_univ _),g.1⟩

theorem binary_two_three_four :
    ¬FreeB (fork 6) 2 Bool ∧ FreeB (fork 6) 3 Bool ∧ ¬FreeB (fork 6) 4 Bool := by
  rw [binary_law (tag:=id) Function.injective_id paired_bool (by decide),
      binary_law (tag:=id) Function.injective_id paired_bool (by decide),
      binary_law (tag:=id) Function.injective_id paired_bool (by decide)]
  decide

theorem abundant_multiple {k : ℕ} (pos : 0<b) (mul : 0<k)
    (live : C.Nonempty) (h : ∀ X : Type, FreeB C b X) :
    ∀ X : Type, FreeB C (b*k) X := by
  have ok := (rounds pos).mpr ((unrestricted pos live).mp h)
  intro X
  apply cuts_safe (Nat.mul_pos pos mul) live
  intro S sub small Q r cost
  rw [Nat.mul_assoc] at cost ⊢
  exact ok S sub small Q _ cost

#print axioms binary_law
#print axioms first_binary
#print axioms five_cube
#print axioms binary_two_three_four
#print axioms abundant_multiple
end Reveal
