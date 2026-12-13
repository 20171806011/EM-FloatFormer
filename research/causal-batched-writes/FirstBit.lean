import Multiple
namespace Reveal
open Finset
variable {O : Type} {n b r : ℕ} {C : Book (Rows n)}

def copies (R : Finset (Fin n)) (w : Truth (Rows n)) : Board (Rows n) :=
  R.image (fun i => (some (some (some i)), w (some (some (some i)))))

def nextBoard (R : Finset (Fin n)) (w : Truth (Rows n)) := guess n ∪ copies R w

theorem copies_num (R : Finset (Fin n)) (w : Truth (Rows n)) :
    (copies R w).card=R.card := by
  unfold copies
  apply card_image_of_injective
  intro i j h
  simpa using (congrArg Prod.fst h : (some (some (some i)) : Rows n)=some (some (some j)))

theorem distinct_base (R : Finset (Fin n)) (w : Truth (Rows n)) :
    Disjoint (guess n) (copies R w) := by
  rw [disjoint_left]
  intro q h e
  obtain ⟨i,_,rfl⟩ := mem_image.mp e
  simp [guess] at h

theorem next_step (R : Finset (Fin n)) (w : Truth (Rows n)) :
    dist (guess n) (nextBoard R w)≤R.card := by
  have sub : guess n⊆nextBoard R w := subset_union_left
  have cost := accounting (guess n) (nextBoard R w)
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty,nextBoard,
    card_union_of_disjoint (distinct_base R w),copies_num] at cost
  unfold nextBoard
  omega

theorem next_cost (R : Finset (Fin n)) {w : Truth (Rows n)} (m : w∈fork n) :
    dist (nextBoard R w) (ideal w)+R.card≤n+2 := by
  have low : nextBoard R w \ ideal w ⊆ guess n \ ideal w := by
    intro q h
    obtain ⟨u,k⟩ := mem_sdiff.mp h
    rcases mem_union.mp u with g|g
    · exact mem_sdiff.mpr ⟨g,k⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp g
    exact False.elim (k ((belongs _ _ _).mpr rfl))
  have safe := (card_le_card low).trans (guess_harm m)
  have cost := accounting (nextBoard R w) (ideal w)
  have num : (nextBoard R w).card=3+R.card := by
    rw [nextBoard,card_union_of_disjoint (distinct_base R w),guess_size,copies_num]
  rw [size,rows_count,num] at cost
  omega

theorem reveals_copies {w : Truth (Rows n)} (m : w∈fork n) (i : Fin n) :
    w (some (some (some i)))=w (some (some none)) := by
  simp only [fork,trio,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl <;> rfl

theorem fork_plan {tag : Bool → O} (inj : Function.Injective tag)
    (room : b≤n) (eq : n+2=b*(r+1)) : Nonempty (Plan (fork n) O b r) := by
  obtain ⟨R,_,num⟩ := exists_subset_card_eq
    (show b≤(univ : Finset (Fin n)).card by rwa [card_univ,Fintype.card_fin])
  refine ⟨⟨guess n,nextBoard R,fun w => tag (w (some (some none))),
    fun w => tag (w none),?_,?_,?_,?_⟩⟩
  · exact fun w _ => (next_step R w).trans num.le
  · intro w m
    have g := next_cost R m
    rw [num,eq,Nat.mul_succ] at g
    omega
  · intro u m v k e
    unfold nextBoard copies
    congr 1
    apply image_congr
    intro j _
    exact Prod.ext rfl ((reveals_copies m j).trans ((inj e).trans (reveals_copies k j).symm))
  · intro u m v k e f
    have p := inj e
    have q := inj f
    simp only [fork,trio,mem_insert,mem_singleton] at m k
    rcases m with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl <;>
      simp [forkA,forkB,forkC] at p q ⊢

theorem binary_gap {tag : Bool → O} (inj : Function.Injective tag) (big : 2≤b)
    (sub : fork n⊆C) (long : 2≤r) (eq : n+2=b*r) : ¬FreeB C b O := by
  cases r with
  | zero => omega
  | succ t =>
    have nr := Nat.mul_le_mul_left b long
    rw [←eq,Nat.mul_two] at nr
    obtain ⟨p⟩ := fork_plan inj (by omega : b≤n) eq
    exact witness (by omega) inj p sub (fork_live _) (by rw [fork_width];omega)

#print axioms copies_num
#print axioms distinct_base
#print axioms next_step
#print axioms next_cost
#print axioms reveals_copies
#print axioms fork_plan
#print axioms binary_gap
end Reveal
